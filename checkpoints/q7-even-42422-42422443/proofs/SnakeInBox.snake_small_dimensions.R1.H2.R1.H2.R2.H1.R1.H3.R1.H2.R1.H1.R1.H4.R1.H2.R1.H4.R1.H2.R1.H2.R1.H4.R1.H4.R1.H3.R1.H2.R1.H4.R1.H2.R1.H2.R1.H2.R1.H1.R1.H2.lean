import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200743952) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 1004418175020449804) (lf 1335331) (lf 1335331)) (lf 104576584825608357357961242) (lf 139105067180221)) (node (node (lf 1006739467) (lf 6715425574329711493144) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 9002677715489687502856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8929278100447367282850) (lf 3375377)) (node (node (lf 86321931657363) (lf 12214255660) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 101166478721066) (lf 138001260109995) (lf 138001260109995)) (lf 138554371817700) (lf 3293511)) (node (node (lf 14698111115) (lf 1117010363385823276) (lf 14698111115) (lf 14698111115)) (node (lf 58829979639883) (lf 8707691956389057855526) (lf 58829979639883) (lf 58829979639883)) (lf 16577880247) (lf 3473789))) (node (node (node (lf 1597575) (lf 14630469648) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1826884) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 68725718605853) (lf 1056879)) (node (node (lf 1155085) (lf 8043744270026546003992) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 81373255860236) (lf 1499191) (lf 1499191)) (lf 7449927719) (lf 3522845)) (node (node (lf 1677910035) (lf 136351522422836) (lf 1677910035) (lf 1677910035)) (node (lf 68723570810925) (lf 11946098738) (lf 68723570810925) (lf 68723570810925)) (lf 7852679251) (lf 3211609)) (node (node (lf 86322065875085) (lf 981883680853704756) (lf 86322065875085) (lf 86322065875085)) (node (lf 61028197556295) (lf 8560136028093227171896) (lf 61028197556295) (lf 61028197556295)) (lf 113643749955258445950943288) (lf 89620398997528))) (node (node (node (lf 10000375941) (lf 6443089936) (lf 10000375941) (lf 10000375941)) (node (lf 1958059) (lf 1099000915765919782) (lf 1958059) (lf 1958059)) (lf 778331) (lf 1958111)) (node (node (lf 1171591) (lf 119857237147676) (lf 1171591) (lf 1171591)) (node (lf 1107986675685277846) (lf 6789149493632830849036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 13282196226605860044900) (lf 3457325)) (node (node (lf 31337759301641) (lf 138550948364346) (lf 31337759301641) (lf 31337759301641)) (node (lf 2105533) (lf 108864268189756) (lf 2105533) (lf 2105533)) (lf 68727597867061) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 9150548930943806783542) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8929206034056095482002) (lf 1098981670956761148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056315) (lf 1335374))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 122608163684412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3260675)) (node (node (lf 12013707411) (lf 9297996768450533867548) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 127553281785876) (lf 16711622837) (lf 16711622837)) (lf 15906726059) (lf 3391803)) (node (node (lf 720660063086346376) (lf 917600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 120959567364166) (lf 1630279) (lf 1630279)) (lf 16712114357) (lf 3482023)) (node (node (lf 1269903) (lf 1135024762163822678) (lf 1269903) (lf 1269903)) (lf 135804116164807) (lf 2072701) (lf 13087014956)))) (node (node (node (node (lf 548869) (lf 1116976278524854288) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 122605479165972) (lf 1368227) (lf 1368227)) (lf 121510733439131) (lf 141304224653501)) (node (node (lf 2885804043) (lf 8043591147639215128600) (lf 2885804043) (lf 2885804043)) (node (lf 103915996995733) (lf 103363220307976) (lf 103915996995733) (lf 103915996995733)) (lf 7047258181) (lf 3522833)) (node (node (lf 10537312403) (lf 14630469676) (lf 10537312403) (lf 10537312403)) (node (lf 1126003273486450858) (lf 111062083518506) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7584211023) (lf 3244363)) (node (node (lf 15944730714125) (lf 1135026961187029036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 91265371242534) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9150697582724241866934) (lf 3383707))) (node (node (node (lf 1335443) (lf 16912449552) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 14093639762) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1810651) (lf 974959)) (node (node (lf 9887652990688889487364) (lf 981868288093667352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93694038668630720082395158) (lf 93467883945996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16040927463) (lf 3490079)) (node (node (lf 10268893331) (lf 117659958689846) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 134152364916786) (lf 12685107357) (lf 12685107357)) (lf 7718199347) (lf 3440987)) (node (node (lf 121506572230797) (lf 8043744285419708792884) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728595) (lf 1062950674377506872) (lf 1728595) (lf 1728595)) (lf 136905775554745) (lf 13087506460))) (node (node (node (lf 1543577607) (lf 1135043453861691408) (lf 1543577607) (lf 1543577607)) (node (lf 130853293572238) (lf 1004418177033715754) (lf 130853293572238) (lf 130853293572238)) (lf 1827031) (lf 8658067569)) (node (node (lf 1224996691971784716) (lf 138548935098396) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 7305757406889440149516) (lf 31339772813337) (lf 31339772813337)) (lf 16712016101) (lf 3277107)) (node (node (lf 48929945329673) (lf 917582) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 120958896275516) (lf 565315) (lf 565315)) (lf 13724936101522781798452) (lf 3309923)) (node (node (lf 270351) (lf 9298140900131284402234) (lf 270351) (lf 270351)) (node (lf 16443482261) (lf 111056580591684) (lf 16443482261) (lf 16443482261)) (lf 8255332411) (lf 1335392))) (node (node (node (lf 7305658333200028598407) (lf 10201333784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286643) (lf 129749620613188) (lf 33538930286643) (lf 33538930286643)) (lf 1876163) (lf 3326211)) (node (node (lf 12013756563) (lf 963856088607408156) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 990873288056537108) (lf 1531963) (lf 1531963)) (lf 16846250155) (lf 3350935)) (node (node (lf 828750302635262088) (lf 16912449648) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12027664488512300269574) (lf 14093582418) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298276040563618513076) (lf 3277173)) (node (node (lf 1826959) (lf 138546787516512) (lf 1826959) (lf 1826959)) (lf 1108007568553951382) (lf 68727329366109) (lf 981883680853491747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856087935844368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 14966669354) (lf 56628540137479) (lf 56628540137479)) (lf 9224371956933029675210) (lf 139104127525053)) (node (node (lf 11476770955) (lf 7896026202248525037592) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 129751499767816) (lf 134702859493557) (lf 134702859493557)) (lf 15906709733) (lf 3326229)) (node (node (lf 99516071190661) (lf 16912449580) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548349) (lf 127554758180906) (lf 1548349) (lf 1548349)) (lf 70926084186217) (lf 3440975)) (node (node (lf 33537050976269) (lf 136347495825452) (lf 33537050976269) (lf 33537050976269)) (node (lf 1810635) (lf 7453331375972059414570) (lf 1810635) (lf 1810635)) (lf 70926621122649) (lf 3506559))) (node (node (node (lf 872488965) (lf 837768490630152208) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 14967079004) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 14832853149) (lf 2105591)) (node (node (lf 10537246859) (lf 1134990677303361560) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957911) (lf 9395798028) (lf 101717107957911) (lf 101717107957911)) (lf 16040911047) (lf 3260711)) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 111063023042616) (lf 16980091061) (lf 16980091061)) (lf 16443662515) (lf 3277149)) (node (node (lf 121506840682645) (lf 981883681256456244) (lf 121506840682645) (lf 121506840682645)) (node (lf 12470404365078690807826) (lf 8707854095871248138296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 136905641238713) (lf 1116982328255512604))) (node (node (node (lf 4764852231) (lf 8043483061248158040088) (lf 4764852231) (lf 4764852231)) (node (lf 63225878470707) (lf 122607492431922) (lf 63225878470707) (lf 63225878470707)) (lf 12987084341976450695200) (lf 8657969249)) (node (node (lf 1812111379) (lf 1134992876326191132) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423445291032) (lf 93468420816916) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7315742795) (lf 3424565)) (node (node (lf 84628054252200188107210760) (lf 14362083414) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 13288128580) (lf 1630403) (lf 1630403)) (lf 136905641320629) (lf 3309929)) (node (node (lf 516111) (lf 1117010363385823310) (lf 516111) (lf 516111)) (node (lf 134155184259220) (lf 1062958370959065158) (lf 134155184259220) (lf 134155184259220)) (lf 16980599003) (lf 16644333688))) (node (node (node (lf 1188959098322862084) (lf 810731499300421656) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325524299827) (lf 1099000918181838922) (lf 64325524299827) (lf 64325524299827)) (lf 1892547) (lf 3482023)) (node (node (lf 1220629) (lf 9298140883638609985564) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 101166210285606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727060930661) (lf 3227973)) (node (node (lf 6107389979) (lf 981883680853491756) (lf 6107389979) (lf 6107389979)) (node (lf 14430036103) (lf 15838576728) (lf 14430036103) (lf 14430036103)) (lf 7986896951) (lf 3424633)) (node (node (lf 2214830097) (lf 9127583752) (lf 2214830097) (lf 2214830097)) (lf 66526426882073) (lf 114852675792889672658419804) (lf 1135009371618508858)))) (node (node (node (node (lf 1335429) (lf 12214255632) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 12348809272) (lf 12282290311) (lf 12282290311)) (lf 9224371956382669815962) (lf 9445872513899808129212)) (node (node (lf 11476885643) (lf 963853888912998424) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675520925874) (lf 8707664918298619166728) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1892455) (lf 3391773)) (node (node (lf 12147990677) (lf 117659824472116) (lf 12147990677) (lf 12147990677)) (node (lf 33539064438813) (lf 103366038880306) (lf 33539064438813) (lf 33539064438813)) (lf 1657395039200723048) (lf 3162451)) (node (node (lf 85835946946058649289785356) (lf 837768493180338228) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1941725) (lf 1062947375842623538) (lf 1941725) (lf 1941725)) (lf 70926621024345) (lf 734172511369134104))) (node (node (node (lf 4630618117) (lf 98962489376784) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 15839518828) (lf 59927477723149) (lf 59927477723149)) (lf 16980353181) (lf 2056431)) (node (node (lf 1140973579) (lf 100066027552796) (lf 1140973579) (lf 1140973579)) (node (lf 100617327796375) (lf 120955675049996) (lf 100617327796375) (lf 100617327796375)) (lf 15503777959) (lf 3195179)) (node (node (lf 14429905047) (lf 119859250413626) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 127555697705016) (lf 516155) (lf 516155)) (lf 16846315699) (lf 3440993)) (node (node (lf 121508719730837) (lf 1135006070466150452) (lf 121508719730837) (lf 121508719730837)) (node (lf 16309215443) (lf 1062952873400762428) (lf 16309215443) (lf 16309215443)) (lf 1153058410315284664) (lf 1597484))) (node (node (node (lf 10134560903) (lf 9297861658262689251352) (lf 10134560903) (lf 10134560903)) (node (lf 133603213615283) (lf 1099000916571226162) (lf 133603213615283) (lf 133603213615283)) (lf 942181) (lf 3162371)) (node (node (lf 5570256915) (lf 810733702350274588) (lf 5570256915) (lf 5570256915)) (node (lf 12416639129) (lf 9932668948) (lf 12416639129) (lf 12416639129)) (lf 7181262891) (lf 3506487)) (node (node (lf 88520954912905) (lf 14630518874) (lf 88520954912905) (lf 88520954912905)) (node (lf 178125514752004) (lf 15570108484) (lf 178125514752004) (lf 178125514752004)) (lf 16980582645) (lf 3375473)) (node (node (lf 1319063) (lf 138546787385422) (lf 1319063) (lf 1319063)) (lf 65426915254343) (lf 16846250203) (lf 102265520603180))) (node (node (node (lf 10268778631) (lf 83569326522392) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 134155384815704) (lf 64325255864341) (lf 64325255864341)) (lf 1925283) (lf 3260681)) (node (node (lf 10182836931263069331474) (lf 1116978477548830748) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916399583387) (lf 120957419880486) (lf 103916399583387) (lf 103916399583387)) (lf 13429734148749317144620) (lf 3162439)) (node (node (lf 14698127515) (lf 102261024309292) (lf 14698127515) (lf 14698127515)) (node (lf 15637995657) (lf 129757942218856) (lf 15637995657) (lf 15637995657)) (lf 16712130791) (lf 3219847)) (node (node (lf 6509830161) (lf 122604674023432) (lf 6509830161) (lf 6509830161)) (lf 1549304248486510616) (lf 114852675792886373586534460) (lf 117658683703382))))) (node (node (node (node (node (lf 90117) (lf 810731499300257808) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9932890132) (lf 319523) (lf 319523)) (lf 104576584825608357357895706) (lf 141304224719085)) (node (node (lf 1812045835) (lf 6862999526919656341528) (lf 1812045835) (lf 1812045835)) (node (lf 11363716799950966136852) (lf 93467615510536) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1876069) (lf 3408145)) (node (node (lf 99516071190675) (lf 12482723884) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109979) (lf 103365502009386) (lf 138001260109979) (lf 138001260109979)) (lf 1957999) (lf 3342663)) (node (node (lf 14698373275) (lf 1135024762163740716) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519692063694914) (lf 846767993974652966) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577781975) (lf 3506557))) (node (node (node (lf 1204363) (lf 786448) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 13288333382) (lf 1400875) (lf 1400875)) (lf 68725987057693) (lf 1056863)) (node (node (lf 15944059559947) (lf 963853889584152600) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 666609715228344332) (lf 31339772796967) (lf 31339772796967)) (lf 7986798663) (lf 3359007)) (node (node (lf 3691192343) (lf 138550545711156) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 120958225186866) (lf 68723570810909) (lf 68723570810909)) (lf 7852679219) (lf 3277145)) (node (node (lf 103914386186389) (lf 98962489589812) (lf 103914386186389) (lf 103914386186389)) (node (lf 43435743043599) (lf 8707709980683172020280) (lf 43435743043599) (lf 43435743043599)) (lf 113643749955258445950812216) (lf 1116982327987077144))) (node (node (node (lf 81373256810629) (lf 1117010363385823248) (lf 81373256810629) (lf 81373256810629)) (node (lf 1368207) (lf 1004400584847409194) (lf 1368207) (lf 1368207)) (lf 778327) (lf 1153058960071049438)) (node (node (lf 9346855575561) (lf 10469769244) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 747674509863337996) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1621357445551800420) (lf 3162419)) (node (node (lf 48929945346057) (lf 14362001486) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515681) (lf 111063291478076) (lf 1515681) (lf 1515681)) (lf 13724936103172250681444) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 102261024473146) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16443482323) (lf 8707854098070271393852) (lf 16443482323) (lf 16443482323)) (lf 8389615707) (lf 1597518))) (node (node (node (lf 11208417415) (lf 10201186328) (lf 11208417415) (lf 11208417415)) (node (lf 8929061900174174208146) (lf 111057050353732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892581) (lf 3285391)) (node (node (lf 14161191059) (lf 85768350056476) (lf 14161191059) (lf 14161191059)) (node (lf 136901614280857) (lf 129752305074196) (lf 136901614280857) (lf 136901614280857)) (lf 16040943819) (lf 3440955)) (node (node (lf 828750302635278484) (lf 16643981408) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 56630687948871) (lf 129755660517446) (lf 56630687948871) (lf 56630687948871)) (lf 16980549861) (lf 3506545)) (node (node (lf 1826971) (lf 9298276023513268551766) (lf 1826971) (lf 1826971)) (lf 118211661586583) (lf 68727732084845) (lf 13087146028)))) (node (node (node (node (lf 90119) (lf 1134990677302771728) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 1004411578487455764) (lf 1400995) (lf 1400995)) (lf 138003542139035) (lf 139104664527069)) (node (node (lf 5033517067) (lf 810731502253277208) (lf 5033517067) (lf 5033517067)) (node (lf 134702859460787) (lf 9127362568) (lf 134702859460787) (lf 134702859460787)) (lf 7852630117) (lf 3178773)) (node (node (lf 12147925139) (lf 786476) (lf 12147925139) (lf 12147925139)) (node (lf 1126003273486450842) (lf 115460130095146) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1958123) (lf 3293515)) (node (node (lf 51129237069845) (lf 7516979244) (lf 51129237069845) (lf 51129237069845)) (node (lf 15772377291) (lf 891803991590617126) (lf 15772377291) (lf 15772377291)) (lf 2039929) (lf 3408255))) (node (node (node (lf 1597587) (lf 98959536521232) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 14966997074) (lf 12550758539) (lf 12550758539)) (lf 16980353243) (lf 909407)) (node (node (lf 9887652997286160605194) (lf 9150566928849641881624) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 93696104730989123407855638) (lf 97865930522636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 3522847)) (node (node (lf 10268893319) (lf 119858981978166) (lf 10268893319) (lf 10268893319)) (node (lf 16980091067) (lf 103366441533496) (lf 16980091067) (lf 16980091067)) (lf 16577896691) (lf 3490139)) (node (node (lf 121508719730843) (lf 963869282746941492) (lf 121508719730843) (lf 121508719730843)) (node (lf 63228026216531) (lf 8707773031077955321912) (lf 63228026216531) (lf 63228026216531)) (lf 136905775456441) (lf 89620667007004))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1004423674591936554) (lf 1466419) (lf 1466419)) (lf 12987084341976450695256) (lf 8658067553)) (node (node (lf 1224996691971784712) (lf 810733698323677212) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 990868890010025996) (lf 66524279136309) (lf 66524279136309)) (lf 136355080093924) (lf 3326259)) (node (node (lf 48932092846101) (lf 16643981390) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 127555966140476) (lf 581699) (lf 581699)) (lf 13724936103172250566708) (lf 3178857)) (node (node (lf 221207) (lf 1135009369001033786) (lf 221207) (lf 221207)) (node (lf 16376365266) (lf 127550328864836) (lf 16376365266) (lf 16376365266)) (lf 8255135803) (lf 1597536))) (node (node (node (lf 1122313) (lf 10201464856) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 1099000917913403462) (lf 31339638579221) (lf 31339638579221)) (lf 1876131) (lf 3350935)) (node (node (lf 14161240211) (lf 9150548916650155622428) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1062930883168370708) (lf 33539064487979) (lf 33539064487979)) (lf 15772246187) (lf 3547567)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 129756465823826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 3309941)) (node (node (lf 999887088542466190) (lf 1135043453861691488) (lf 999887088542466190) (lf 999887088542466190)) (lf 1108007568553853078) (lf 68727329366077) (lf 1135006070465789987)))) (node (node (node (node (lf 1106053) (lf 1116978477548142608) (lf 1106053) (lf 1106053)) (node (lf 1324087979878400006) (lf 11946156082) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 8191345281055680184474) (lf 9445872513900345131228)) (node (node (lf 13624254603) (lf 819738701508034584) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 134149546344456) (lf 134702591025301) (lf 134702591025301)) (lf 16443580645) (lf 3424537)) (node (node (lf 10268876933) (lf 100067638165556) (lf 10268876933) (lf 10268876933)) (node (lf 33539064504365) (lf 129753781469226) (lf 33539064504365) (lf 33539064504365)) (lf 13577380161132323242088) (lf 3457359)) (node (node (lf 51129237020685) (lf 1135043453861691436) (lf 51129237020685) (lf 51129237020685)) (node (lf 1941707) (lf 8707691962986127622194) (lf 1941707) (lf 1941707)) (lf 66528306077785) (lf 1335363))) (node (node (node (lf 1409359877) (lf 98961281417232) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 15570108511) (lf 33538124898317) (lf 33538124898317)) (lf 139103053766813) (lf 2105583)) (node (node (lf 10537246853) (lf 9298275989428408090648) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669491) (lf 108861046964236) (lf 135802102669491) (lf 135802102669491)) (lf 16040911015) (lf 3309863)) (node (node (lf 14429642899) (lf 138550679928886) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 115461069619256) (lf 16980091037) (lf 16980091037)) (lf 16577880275) (lf 3318163)) (node (node (lf 103914654638221) (lf 981883682330198068) (lf 103914654638221) (lf 103914654638221)) (node (lf 12470512451469747699730) (lf 9003002001051137835064) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 141303956185273) (lf 360483))) (node (node (node (lf 4764917767) (lf 702645111196188696) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 1004411580500721714) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 12987084341976450662432) (lf 17249050873)) (node (node (lf 3422724115) (lf 7896017197248293535772) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750364184) (lf 97866467393556) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7315742763) (lf 3359031)) (node (node (lf 84122774184073) (lf 14362214486) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 13556596804) (lf 1663171) (lf 1663171)) (lf 16980549875) (lf 3178861)) (node (node (lf 778255) (lf 119853210615886) (lf 778255) (lf 778255)) (node (lf 16376365204) (lf 1062977062656868440) (lf 16376365204) (lf 16376365204)) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 1188963496369373188) (lf 83568118562840) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64324987412501) (lf 122609640079442) (lf 64324987412501) (lf 64324987412501)) (lf 1892515) (lf 3383707)) (node (node (lf 29139004497941) (lf 85769423945756) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 103365233573926) (lf 103916399648939) (lf 103916399648939)) (lf 62129722662957) (lf 3260741)) (node (node (lf 10537361555) (lf 98962489376812) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575395639430) (lf 16375513176) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986667575) (lf 3449251)) (node (node (lf 6509830173) (lf 14966390792) (lf 6509830173) (lf 6509830173)) (lf 66526963769369) (lf 114852675792889672658419772) (lf 119859854393422)))) (node (node (node (node (lf 1597573) (lf 12482723856) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 14966784056) (lf 15503646887) (lf 15503646887)) (lf 1810525) (lf 9335178535360133824700)) (node (node (lf 13624369291) (lf 981868287690915864) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 8707691939896383438856) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7986815079) (lf 3440925)) (node (node (lf 12147925125) (lf 119858847760436) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860077) (lf 11945934898) (lf 68723570860077) (lf 68723570860077)) (lf 1657395039200706664) (lf 3195219)) (node (node (lf 85837127537679366701088780) (lf 837768494254080052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1810573) (lf 8707908135768241799218) (lf 1810573) (lf 1810573)) (lf 70926620893241) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 98963563118608) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265865949196) (lf 16376389748) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 16980353181) (lf 2056415)) (node (node (lf 1140973575) (lf 102265050841116) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 127552744914956) (lf 135801968418983) (lf 135801968418983)) (lf 9076870068535266164902) (lf 3244331)) (node (node (lf 7896026202252887867526) (lf 12483035194) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 129754720993336) (lf 516151) (lf 516151)) (lf 16309182643) (lf 3473761)) (node (node (lf 6936696433977169445004) (lf 1135006070466281524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430134419) (lf 990895278289256508) (lf 14430134419) (lf 14430134419)) (lf 1121531563521933496) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 10200907800) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 1004413779926663224) (lf 133603213598867) (lf 133603213598867)) (lf 876647) (lf 3187075)) (node (node (lf 5570453523) (lf 9297969746852769595420) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 111060607123476) (lf 16711622839) (lf 16711622839)) (lf 16040960235) (lf 3178809)) (node (node (lf 101715631349909) (lf 14630649946) (lf 101715631349909) (lf 101715631349909)) (node (lf 1459221259480481796) (lf 15838576708) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104933028021) (lf 3408241)) (node (node (lf 1319055) (lf 981902372954128470) (lf 1319055) (lf 1319055)) (lf 48934106488855) (lf 16846250171) (lf 13086867500))) (node (node (node (lf 10268778629) (lf 83570400264216) (lf 10268778629) (lf 10268778629)) (node (lf 64325524299797) (lf 76974940848136) (lf 64325524299797) (lf 64325524299797)) (lf 1990851) (lf 3326217)) (node (node (lf 10182836929063844724740) (lf 1134992876326748188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393259) (lf 129753513033766) (lf 138001394393259) (lf 138001394393259)) (lf 13429788191944845590572) (lf 3211591)) (node (node (lf 12550627475) (lf 6443089964) (lf 12550627475) (lf 12550627475)) (node (lf 1908873) (lf 134155988795496) (lf 1908873) (lf 1908873)) (lf 16712130775) (lf 3375485)) (node (node (lf 10805813401) (lf 9396019212) (lf 10805813401) (lf 10805813401)) (lf 1549304248956297240) (lf 139105067245805) (lf 1117010366271782998))))) (node (node (node (node (node (lf 155653) (lf 963853888912556048) (lf 155653) (lf 155653)) (node (lf 352291) (lf 14966489108) (lf 352291) (lf 352291)) (lf 104576584825607806998102042) (lf 141304224719069)) (node (node (lf 2885787659) (lf 810731501045317656) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740181) (lf 97865662087176) (lf 101716973740181) (lf 101716973740181)) (lf 7315726437) (lf 3457297)) (node (node (lf 10268876947) (lf 639020) (lf 10268876947) (lf 10268876947)) (node (lf 138001260044443) (lf 11409063978) (lf 138001260044443) (lf 138001260044443)) (lf 7584211051) (lf 3162443)) (node (node (lf 8043618171440365453450) (lf 119853210615852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 8117414160427787976742) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943) (lf 3539325))) (node (node (node (lf 1335435) (lf 917520) (lf 1335435) (lf 1335435)) (node (lf 10994736873683535806474) (lf 14966898758) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1567320846489067610) (lf 1007735)) (node (node (lf 15944059559941) (lf 9150548914451132366872) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 666609716570521612) (lf 65424633258023) (lf 65424633258023)) (lf 7986798631) (lf 3408159)) (node (node (lf 5838675991) (lf 102266795671606) (lf 5838675991) (lf 5838675991)) (node (lf 68723570745373) (lf 127555295051826) (lf 68723570745373) (lf 68723570745373)) (lf 7986896947) (lf 3359067)) (node (node (lf 121506572230805) (lf 98963563331636) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339945998) (lf 9002857885863061717048) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 113643749955258445145505848) (lf 1134996726496591896))) (node (node (node (lf 1105927) (lf 1117012562409111568) (lf 1105927) (lf 1105927)) (node (lf 1958055) (lf 122606955561002) (lf 1958055) (lf 1958055)) (lf 778319) (lf 2105473)) (node (node (lf 10035172900632860393480) (lf 10469900316) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986125593821334) (lf 8707610877302113878028) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1621361843598311524) (lf 3195187)) (node (node (lf 48930482233365) (lf 14630469710) (lf 48930482233365) (lf 48930482233365)) (node (lf 2105529) (lf 115461338054716) (lf 2105529) (lf 2105529)) (lf 13724936103172250681396) (lf 3195235)) (node (node (lf 8117414157133615890572) (lf 963872581281824826) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832787605) (lf 9003056046445689634876) (lf 14832787605) (lf 14832787605)) (lf 8389615675) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 14965997636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925349) (lf 3293443)) (node (node (lf 12013723795) (lf 1116978477548552220) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 134150351650836) (lf 16711622809) (lf 16711622809)) (lf 16040943787) (lf 3506491)) (node (node (lf 828746454143238280) (lf 16912449632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 47834057990151) (lf 13556711498) (lf 47834057990151) (lf 47834057990151)) (lf 16980549813) (lf 3539313)) (node (node (lf 1237135) (lf 1117012562409160794) (lf 1237135) (lf 1237135)) (lf 1108007568553951430) (lf 68727732019261) (lf 138549404860460)))) (node (node (node (node (lf 155655) (lf 10469212176) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 122605479329812) (lf 1466531) (lf 1466531)) (lf 138003407855819) (lf 139104664527037)) (node (node (lf 9597722763) (lf 810731503327019032) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9127526408) (lf 134702322573461) (lf 134702322573461)) (lf 7315693637) (lf 3277077)) (node (node (lf 86321931657349) (lf 917548) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126003273486385306) (lf 11409227818) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1958119) (lf 3342667)) (node (node (lf 18143888187405) (lf 136347495694380) (lf 18143888187405) (lf 18143888187405)) (node (lf 14698504331) (lf 1062940778773020710) (lf 14698504331) (lf 14698504331)) (lf 66528440393817) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 136347495268368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 778328) (lf 15772115115) (lf 15772115115)) (lf 14832853149) (lf 115457138689183988937637950)) (node (node (lf 9887652997285959254020) (lf 9298140881439586730008) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104730989123407757334) (lf 101164465455116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257863) (lf 3162407)) (node (node (lf 12282175639) (lf 12214599734) (lf 12282175639) (lf 12282175639)) (node (lf 139100906021021) (lf 12348588088) (lf 139100906021021) (lf 139100906021021)) (lf 16846332147) (lf 3539291)) (node (node (lf 88521223348365) (lf 963869283820683316) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033618214931) (lf 8707809059874974351416) (lf 50033618214931) (lf 50033618214931)) (lf 141303956283625) (lf 810737553593761820))) (node (node (node (lf 4764803079) (lf 6641530511643681980440) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 1062972119015325738) (lf 32439284441139) (lf 32439284441139)) (lf 12986944728738600517664) (lf 8658034801)) (node (node (lf 1224996691971768328) (lf 981870486713892892) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 891789697939456012) (lf 66524279136281) (lf 66524279136281)) (lf 1925227) (lf 3375413)) (node (node (lf 48932092846089) (lf 16912449614) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 129754989428796) (lf 614467) (lf 614467)) (lf 139104933028083) (lf 3211625)) (node (node (lf 221199) (lf 9298276008120105762874) (lf 221199) (lf 221199)) (node (lf 14765670548) (lf 134148203937860) (lf 14765670548) (lf 14765670548)) (lf 16980599027) (lf 1335408))) (node (node (node (lf 13745036271621) (lf 136349643374616) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325255864371) (lf 122609103208522) (lf 64325255864371) (lf 64325255864371)) (lf 1925351) (lf 3416479)) (node (node (lf 14161436819) (lf 9298122869240100470812) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 93469628776486) (lf 67623924949035) (lf 67623924949035)) (lf 1941613) (lf 3178821)) (node (node (lf 3959660571) (lf 98961281417260) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 14764703832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121147479) (lf 3252619)) (node (node (lf 1318945) (lf 1135043453861691504) (lf 1318945) (lf 1318945)) (lf 66526963769431) (lf 68727329235005) (lf 1135006073083625524)))) (node (node (node (node (lf 1138821) (lf 360464) (lf 1138821) (lf 1138821)) (node (lf 1324114368157466630) (lf 14966734898) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 9224371956933029675162) (lf 9445872513900345131196)) (node (node (lf 11476787339) (lf 9150404799263056248856) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 8707610875103090622472) (lf 134702859460757) (lf 134702859460757)) (lf 16443613413) (lf 3490073)) (node (node (lf 12147957909) (lf 102266661453876) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504349) (lf 134151828045866) (lf 33539064504349) (lf 33539064504349)) (lf 1657386792662171752) (lf 3490127)) (node (node (lf 51131384569877) (lf 7896026217641687826484) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663117) (lf 8117414167024857743410) (lf 1663117) (lf 1663117)) (lf 66528306077753) (lf 1335312))) (node (node (node (lf 4630585349) (lf 963869282075574288) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723179) (lf 15571083368) (lf 59927477723179) (lf 59927477723179)) (lf 2072797) (lf 2105567)) (node (node (lf 85771370446980) (lf 10469343260) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107859607) (lf 115458116829196) (lf 101717107859607) (lf 101717107859607)) (lf 16577781959) (lf 3326247)) (node (node (lf 12282159239) (lf 12482887738) (lf 12282159239) (lf 12282159239)) (node (lf 139100905971869) (lf 12348751928) (lf 139100905971869) (lf 139100905971869)) (lf 16577880243) (lf 3375457)) (node (node (lf 103914386137229) (lf 9298140896832749518900) (lf 103914386137229) (lf 103914386137229)) (node (lf 12470512453668770955282) (lf 8707908139066776682552) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153058410315284712) (lf 1335340))) (node (node (node (lf 4765048839) (lf 702645112269930520) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 1004418177570586674) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 843877) (lf 2105597)) (node (node (lf 5570207763) (lf 8043591149838238384156) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 101165002326036) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7449960491) (lf 3408183)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 720964) (lf 1728707) (lf 1728707)) (lf 16443662517) (lf 3244397)) (node (node (lf 86441664369572614215221262) (lf 7516979278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1761367) (lf 1099008059235991640) (lf 1761367) (lf 1761367)) (lf 16846315739) (lf 16912769148))) (node (node (node (lf 1188963496839159814) (lf 963853888912719896) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538930286613) (lf 1099000918718709842) (lf 33538930286613) (lf 33538930286613)) (lf 1990891) (lf 3178761)) (node (node (lf 29139004465157) (lf 1116978477548699676) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648923) (lf 11140628518) (lf 103916399648923) (lf 103916399648923)) (lf 68727060930605) (lf 3293509)) (node (node (lf 10537361547) (lf 98963563118636) (lf 10537361547) (lf 10537361547)) (node (lf 1908935) (lf 129757136912476) (lf 1908935) (lf 1908935)) (lf 113038991888536552793096246) (lf 3506553)) (node (node (lf 2214797329) (lf 74773166587912) (lf 2214797329) (lf 2214797329)) (lf 1549304248956297302) (lf 114852675792889672658288700) (lf 10939531342)))) (node (node (node (node (lf 1138823) (lf 638992) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 14966816828) (lf 15503515783) (lf 15503515783)) (lf 68725987057755) (lf 9445872510601273245884)) (node (node (lf 13624500363) (lf 83569326800920) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 1062924286098604040) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7047274567) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 12080382004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860061) (lf 111062620389426) (lf 68723570860061) (lf 68723570860061)) (lf 1990771) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 9297996781644673400884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1941645) (lf 846777890921480248) (lf 1941645) (lf 1941645)) (lf 66527500640313) (lf 963859940656201752))) (node (node (node (lf 9463472261) (lf 1135006070465789968) (lf 9463472261) (lf 9463472261)) (node (lf 1400999) (lf 846767993639108646) (lf 1400999) (lf 1400999)) (lf 1826911) (lf 2023663)) (node (node (lf 5301739535) (lf 10469621788) (lf 5301739535) (lf 5301739535)) (node (lf 828762948696850582) (lf 129751768203276) (lf 828762948696850582) (lf 828762948696850582)) (lf 1908841) (lf 3309867)) (node (node (lf 1253401) (lf 12483166266) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 134152767569976) (lf 1548473) (lf 1548473)) (lf 2007157) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 100062001217590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16309248211) (lf 1044938474623008828) (lf 16309248211) (lf 16309248211)) (lf 1153058410315186360) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 6863008549520194945170) (lf 122607895248952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 942183) (lf 3195139)) (node (node (lf 10134659219) (lf 837755299040804892) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 9932832788) (lf 136901614297241) (lf 136901614297241)) (lf 16846266603) (lf 3326265)) (node (node (lf 101715094446217) (lf 136354072559706) (lf 101715094446217) (lf 101715094446217)) (node (lf 1459221259480481796) (lf 16375513156) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712114405) (lf 3441009)) (node (node (lf 1826977) (lf 9150566962934502342742) (lf 1826977) (lf 1826977)) (lf 103367511432038939215151126) (lf 16846119099) (lf 119859854393388))) (node (node (node (lf 83572078723204) (lf 1116976278525018136) (lf 83572078723204) (lf 83572078723204)) (node (lf 11363464596172608782356) (lf 81372987424776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1990819) (lf 3244301)) (node (node (lf 10182836931262867980292) (lf 9298275991627431346204) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393243) (lf 134151559610406) (lf 138001394393243) (lf 138001394393243)) (lf 16980484331) (lf 3227975)) (node (node (lf 14698111123) (lf 136347495546924) (lf 14698111123) (lf 14698111123)) (node (lf 15570878600) (lf 134156257230956) (lf 15570878600) (lf 15570878600)) (lf 16712130743) (lf 3391869)) (node (node (lf 1319069) (lf 14966423564) (lf 1319069) (lf 1319069)) (lf 1794139) (lf 139105067245789) (lf 136350381572192))))) (node (node (node (node (node (lf 286725) (lf 83570400100368) (lf 286725) (lf 286725)) (node (lf 417827) (lf 81370236354580) (lf 417827) (lf 417827)) (lf 138003542139091) (lf 141304224719037)) (node (node (lf 5033271307) (lf 7896017195049270280216) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 101164197019656) (lf 134702591025331) (lf 134702591025331)) (lf 7852597349) (lf 3490065)) (node (node (lf 99516339626131) (lf 14362001452) (lf 99516339626131) (lf 99516339626131)) (node (lf 846779546229620890) (lf 108863060230186) (lf 846779546229620890) (lf 846779546229620890)) (lf 7584211047) (lf 3195211)) (node (node (lf 1286173) (lf 1117012562409111596) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 8707709970787567370278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577650871) (lf 3359103))) (node (node (node (lf 1597579) (lf 16643981328) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 14966931530) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1567320846287716380) (lf 1007727)) (node (node (lf 24740957921293) (lf 9298122867041077215256) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 91268860657676) (lf 65424633258007) (lf 65424633258007)) (lf 6912794663) (lf 3473695)) (node (node (lf 5838921751) (lf 12214452278) (lf 5838921751) (lf 5838921751)) (node (lf 12685107381) (lf 129754318340146) (lf 12685107381) (lf 12685107381)) (lf 8255332403) (lf 3391835)) (node (node (lf 103914386186381) (lf 1135006070466002996) (lf 103914386186381) (lf 103914386186381)) (node (lf 12322920488879339913230) (lf 101160975892536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905775554793) (lf 10940022812))) (node (node (node (lf 1006706695) (lf 136347495694352) (lf 1006706695) (lf 1006706695)) (node (lf 1958031) (lf 1004413778987139114) (lf 1958031) (lf 1958031)) (lf 1827035) (lf 8658067577)) (node (node (lf 1224988445433233416) (lf 136349911810076) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 7305739392490930634764) (lf 1515577) (lf 1515577)) (lf 16712016103) (lf 3227955)) (node (node (lf 31337759285257) (lf 786510) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750106329248) (lf 12617187388) (lf 140750106329248) (lf 140750106329248)) (lf 13724918087124272316468) (lf 3260771)) (node (node (lf 270363) (lf 9150548933142830039098) (lf 270363) (lf 270363)) (node (lf 16443400341) (lf 909835981346619460) (lf 16443400341) (lf 16443400341)) (lf 8255332443) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 127550328922180) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 3318163)) (node (node (lf 14161207443) (lf 1134992876326469660) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424628740248) (lf 8707691946493453205524) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16846250187) (lf 3522875)) (node (node (lf 828750302635278472) (lf 16643981424) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12027736550504854511682) (lf 134153975529546) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443547829) (lf 3178869)) (node (node (lf 1826967) (lf 9298276025712291807322) (lf 1826967) (lf 1826967)) (lf 999917328870719638) (lf 70926889558125) (lf 837768497676632116)))) (node (node (node (node (lf 155659) (lf 810733698323546128) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 14966636582) (lf 1368103) (lf 1368103)) (lf 138003407855771) (lf 139104664395965)) (node (node (lf 10403029131) (lf 9297969744653746339864) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447573) (lf 120955406614536) (lf 103916265447573) (lf 103916265447573)) (lf 7852564549) (lf 3293461)) (node (node (lf 10537345173) (lf 16643981356) (lf 10537345173) (lf 10537345173)) (node (lf 1126002723126591642) (lf 120957688315946) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129856946281) (lf 3359055)) (node (node (lf 51129505521685) (lf 138546787385388) (lf 51129505521685) (lf 51129505521685)) (node (lf 1053962173196812426) (lf 7453313361573549899818) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66528440295513) (lf 3473791))) (node (node (node (lf 1089541) (lf 819754091852234768) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1826904) (lf 15771984011) (lf 15771984011)) (lf 16980353243) (lf 2105595)) (node (node (lf 9887652997286160605188) (lf 83570400690200) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101717107957927) (lf 103363488743436) (lf 101717107957927) (lf 101717107957927)) (lf 15638257831) (lf 3211559)) (node (node (lf 14429659287) (lf 12214730806) (lf 14429659287) (lf 14429659287)) (node (lf 12685058205) (lf 108863999754296) (lf 12685058205) (lf 12685058205)) (lf 16443662547) (lf 3178845)) (node (node (lf 103914654638229) (lf 9298122882434240004148) (lf 103914654638229) (lf 103914654638229)) (node (lf 12470512453668972421186) (lf 8560280143281303289912) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 141303956283577) (lf 837759151358033948))) (node (node (node (lf 2617368583) (lf 7895909108658213191704) (lf 2617368583) (lf 2617368583)) (node (lf 63225610018867) (lf 97862910771250) (lf 63225610018867) (lf 63225610018867)) (lf 106390194929471084095537184) (lf 8658034785)) (node (node (lf 1204243) (lf 85768349777948) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 8707754992490189996044) (lf 66524279119897) (lf 66524279119897)) (lf 7449976939) (lf 3391797)) (node (node (lf 84628054252200188107210772) (lf 119861129461846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 680003) (lf 134153036005436) (lf 680003) (lf 680003)) (lf 16712114419) (lf 3260777)) (node (node (lf 188431) (lf 117654187327566) (lf 188431) (lf 188431)) (node (lf 16376283284) (lf 1099008059235991620) (lf 16376283284) (lf 16376283284)) (lf 16980599019) (lf 1597552))) (node (node (node (lf 9739988966106397196292) (lf 138548666662936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538661834773) (lf 1062960569982378058) (lf 33538661834773) (lf 33538661834773)) (lf 1990887) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 9150566931048665137180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 97867675353126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129722712109) (lf 3195205)) (node (node (lf 6107144219) (lf 963869282075574316) (lf 6107144219) (lf 6107144219)) (node (lf 15503909063) (lf 15570108504) (lf 15503909063) (lf 15503909063)) (lf 8121147447) (lf 3277175)) (node (node (lf 2214830105) (lf 1826879) (lf 2214830105) (lf 2214830105)) (lf 53332287348761) (lf 68726792364093) (lf 1135006070465912884)))) (node (node (node (node (lf 1204357) (lf 12080021520) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 12348547128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 9224371956933029609626) (lf 9445872513900345000124)) (node (node (lf 13624270987) (lf 7896044216647034552344) (lf 13624270987) (lf 13624270987)) (node (lf 846777897163571348) (lf 6789203534629336137736) (lf 846777897163571348) (lf 846777897163571348)) (lf 134156258181349) (lf 3375389)) (node (node (lf 10537312389) (lf 12080234548) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860085) (lf 101167015591986) (lf 68723570860085) (lf 68723570860085)) (lf 1657395039200723052) (lf 3539279)) (node (node (lf 51131384569869) (lf 8043618184630142189620) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906463885) (lf 97862441009202) (lf 15906463885) (lf 15906463885)) (lf 66528305946681) (lf 1597456))) (node (node (node (lf 1409392645) (lf 981883680853491728) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 15838576735) (lf 59926403964941) (lf 59926403964941)) (lf 1810589) (lf 2056439)) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 9395961868) (lf 135802102669479) (lf 135802102669479)) (lf 16577781927) (lf 3162411)) (node (node (lf 14429642887) (lf 117660227125306) (lf 14429642887) (lf 14429642887)) (node (lf 1135011022429913244) (lf 120958627840056) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16846315731) (lf 3408225)) (node (node (lf 121506572181645) (lf 98963563479092) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698602707) (lf 9003074058645175894072) (lf 14698602707) (lf 14698602707)) (lf 9445854497302812360888) (lf 548908))) (node (node (node (lf 9597689991) (lf 9150287705672744402968) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 122607492595762) (lf 102816619602099) (lf 102816619602099)) (lf 876645) (lf 2105593)) (node (node (lf 5570224147) (lf 810733701276532764) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 103364025614356) (lf 12416639157) (lf 12416639157)) (lf 8255266859) (lf 3424567)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (node (lf 178127595151426) (lf 14764703812) (lf 178127595151426) (lf 178127595151426)) (lf 139104933028069) (lf 3285391)) (node (node (lf 1319067) (lf 136347495694414) (lf 1319067) (lf 1319067)) (node (lf 48934106587207) (lf 9003074085033454960744) (lf 48934106587207) (lf 48934106587207)) (lf 16846315707) (lf 98966985670700))) (node (node (node (lf 1188963496839159812) (lf 981868287690637336) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 64325524332597) (lf 129757338239064) (lf 64325524332597) (lf 64325524332597)) (lf 1925315) (lf 3211529)) (node (node (lf 10182728842672787832836) (lf 1134992876326617116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 11140792358) (lf 138001394393267) (lf 138001394393267)) (lf 13429788193594314408036) (lf 3342661)) (node (node (lf 12550643867) (lf 1135006070465789996) (lf 12550643867) (lf 12550643867)) (node (lf 1630345) (lf 134155183489116) (lf 1630345) (lf 1630345)) (lf 16712130803) (lf 3187075)) (node (node (lf 6509830169) (lf 909801897895477256) (lf 6509830169) (lf 6509830169)) (lf 1549291054346977304) (lf 114852675792889672121417788) (lf 13087014990)))) (node (node (node (node (lf 1204359) (lf 14362001424) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 778308) (lf 127005875298439) (lf 127005875298439)) (lf 53332555816989) (lf 1056891)) (node (node (lf 7453250302387237781643) (lf 1116976278525296664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520925844) (lf 9003074032256896827400) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 7047274535) (lf 3490077)) (node (node (lf 1237015) (lf 12080513076) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 115460666966066) (lf 33538661785629) (lf 33538661785629)) (lf 7986913395) (lf 3424599)) (node (node (lf 85837127663781805736280076) (lf 963869282075787316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129757137682572) (lf 8117414170323392626744) (lf 129757137682572) (lf 129757137682572)) (lf 113643749955258445950943320) (lf 963877532842246168))) (node (node (node (lf 10000343173) (lf 963870381587218448) (lf 10000343173) (lf 10000343173)) (node (lf 1400975) (lf 122606687125542) (lf 1400975) (lf 1400975)) (lf 794719) (lf 2023647)) (node (node (lf 1171595) (lf 117658213859356) (lf 1171595) (lf 1171595)) (node (lf 1107986675685277862) (lf 134149814779916) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 66528037642341) (lf 3326251)) (node (node (lf 48929945346069) (lf 136351925076026) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548449) (lf 12617023548) (lf 1548449) (lf 1548449)) (lf 68727329415221) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 963870382258569270) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698569875) (lf 1062952873400926268) (lf 14698569875) (lf 14698569875)) (lf 1153058410180968632) (lf 12483584058))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273753084066) (lf 1099000916973879352) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 942187) (lf 3219847)) (node (node (lf 10403094675) (lf 9150422815860589019164) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 120956211920916) (lf 12416622745) (lf 12416622745)) (lf 15906726091) (lf 3359035)) (node (node (lf 101715631349897) (lf 138553095848026) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459221259480481796) (lf 13288276038) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136905641205941) (lf 3457393)) (node (node (lf 1269911) (lf 1117010363385905238) (lf 1269911) (lf 1269911)) (lf 103367511432038939215052822) (lf 9298289549712696230074) (lf 10939531308))) (node (node (node (lf 1138699) (lf 1134990677302935576) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966136882) (lf 8707529810309797806088) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1597603) (lf 3326221)) (node (node (lf 10182836931263069331460) (lf 12080021548) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 97867943788586) (lf 102816351084699) (lf 102816351084699)) (lf 16980484325) (lf 3260743)) (node (node (lf 12550627467) (lf 117654187327532) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 8707664934791293583398) (lf 1663051) (lf 1663051)) (lf 16577880279) (lf 3416479)) (node (node (lf 1319065) (lf 1004403881369075724) (lf 1319065) (lf 1319065)) (lf 51133398278219) (lf 139105067245757) (lf 1135043456478969976))))))
set_option maxRecDepth 524288 in
private def p22890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2410280850072196a37ac7330de9305e0eb81df02cd1a3e399868e982b1254306856898270d240c9868d0e02304637b86918dd21a42607c46d08de177a606c46508ce177a57ac4b915e9302e31c863704360b140f28248981318e410e8248980f107c4334c058caa1862601c77d0efe1d6a600c43f0ca211425ffc48b0bd613ea5fecb090ca6190a5fdc35108920dca5fcc5ab0b66190a5fbc08b04491b0e3bb86c282d32d6c2458b5c82cb05940ec816897eb03b41e042ab86760aaa2dfc5bf0ddd0d6e01a835a97e30d44030837297df1cdc5f2c77f0d312f860ff812f02cd2d5e328843f0a120e9c5a8c5190cdb19b43874b098b9e17342404af584122f923bac4930ab2132a3b3c4930b62132a3aac5d10866186239ec73f0e791d4e020800900591d3609681ff05b2059a397c5cb02e20bba38ec4470bba190a385c4c70b691c162ac8616838b14ec07682608387070c0eb81c48dbb118436e84fa8e0309cc06980fc8cef129c02a836c8b7f1de433b45bb8b7e18c42dd46fb8bd213ea37cc5c90dd90d5e1a483568dbb1d4c3bb87428db70d241af44f989a608dc27c46c983f6058a363c0b5034206b40f546c586b613ec360c6f10d6f1db43aa46af8d5e1ada35cc1ff02c5198e33187690a91196e11386b70cb61bb41af46b58b0e04e416046af8eee1bb234ac15902a607aa346c48f00760d7a341c58702720fa232fc5f501961df43bf86828c3b1d5c346459b8b4e16b432144f78d2a1cfc3ba44258ba210520cdc0910169037e06e815b0239037600481eb02aa047205bc4d109f500c62ed83088013037c06e81ea800f001c27b80350335001e018806d017a02dc27b8009000d074611a8b0e8013121401a8033005e00240018a2115b20e541cd8b5316ae13441c387050e0e196c32f874b0ea61d9c35786fb0b36109457a8b5104120d4403384b906e607440d081ad01621ae230dc61b0c5e1872003c03500662b64510802f000e2bd410487c3117a218c0d081ad01621ad235ec20d051a2f82003c03516b2001c1ba8b508d732fa40f546b597ce07aa335c66b0d69001e00480070002129c10a836b0d5b1acc339c7330e0119c631685190f0e19b63c487588ccf1ddc38245c98cb61be22cdc0070002127c10a44d789a6134458442a58eee1ada018c4f7006a00c40cdc39d16b500c601a803115ea13dc0cd8187017a02dc0178009000612141ca839b16a62d5c26883870e0a1c1c32d865f0e961d4c3b386fb084a2d441a8806709720dcc0e8c2a516ba074401a803315b228840178b3f016a0a54011808f023a04bc19f81ea854b12142f482a50b262d520e8c5ef09f608d40e844d5825e07aa261c66b0db91286331871c884b0024000849d06d5101626282d58cbe1d32152c4c508ba150a0cdc03100da02f405b84f7030e00d4019802f0012001c00182a5016a074426c801d00460094047819b070e1c14385865b0cce1b6c35e822906322fdc57a8a2115b22d6459f84af04420a8419f82d103d6099c096811c8507198c364423b8cbe1bea018c187006200d401784f703a302d40488b04806300c40c380bd09ee066e01a802f0012001c00182a509b208941c382ed0d79024e32485188063074c0e881cd039200c4019800700020a0c049849f042a1ab4357865b0cbe1cbc3a586b90e361d1411d845708be134c26a84d709b2130c262864d0a2e1d643ad875f0ce619b433887250f0e1a6439d862d0332066c2b6858f064a19bc2298405084908ee0e881cd039200c40198009000e000c114831903321a5c34e86730ce21b7c36082ef0476172424284608127061c05e8035005e0024003800300020b5410a86af0cbe1c1c27b80b501262d4c26c838685ab061c05e8035006200bc00480070006116c16a831904521af4333870b17dd0b56250845b08aa0a0c0c380bd03a207340e48035006200cc0178009000e000c0cc86970d321a74339866d0ce21b7c3ad86c104760b5427bc035094b00c455842ed8cce1c2a16ac0b501262d4c1c387050e16196c33387530d7a08a4177861f0b8a146427b428385062fc40368035000e000416a82150d5a1abc32d865f0db61b141758bf517ed0b5603681d303a207340e48035006200cc25084a50d8e0bac17681990d2e19cc3c3862d17ee166c16a4bf7965a0cf459f46c58d8a1ae400380050006095422f822897eb0a8c1684bf1806a2d5216ac00700020a8c16a8bf104252fce3bb86ac97e31ab43bb86da8d8f117422d8007000a000c12a82290d8e1aee3b686ba850707340e4803100660c7c0cc869d0ce21b0411d84d30506000400382130d5e197c3838031030e02f401a802f0012000c5f7c387054a2ac234dc49f098919be004800507650a9605a809316a50a0e018831f006607340e481990d3a19c4360823b09a61a6c33786d10d3219b43ad86970ce61e1c003800300020a94151824f049a0a0c114848b0d6e1ae432d865f0ea61d9c3578215093e12845f784f70a3219342a14bef83a607442f385e30c592fb60668beb8e761a163b0868497d304cc09b802c826b04d4098802c97cf04ac094802c97cb019c1104be3850a03841304be181c214c41304bdf83b2077c0e04bdd83b607840e04bdb97b22f6c5ee8b4e97b32f6413b826916512f761368b1897b72cac5eccb3d04e22c5a1acc34906b1) (ReplayFast.packedGroup 6 0x33f6609807c99f731c42274cf9825a058a67bc71f0e7133d62e782308e4f1c9c39b4cf3817a0322678c509017a1e3a664c16d199133be0b981750059332618e8cc899db05e40e04ceb83d60ae41244ce98d0a1a9a673c7590a2d33960bb8c3499c707ec087816299c307ec0878c1b0375337e0b98109037d33762bf864299b714d43214cd983fa30ca66bc73d08a533561db84150c6e0fa2669cc990191334631b8c04999f18f41244ccd8846192c2284ccb82da33262e282f089ab112426a4cc78aea1182662c10d020200b2661c10f02c9327e64f8516990f114c6438150998302cc08b81bc996317446584cbf97d6114a65ec135058532ee27a878e994b108c651c1f3014e3024652873b039a1a1406447858a12328a12dc5d702f6096c18746a18d421e1265cc1710b960bc265bc1db03ca058265ac12d058532166428450996705e420b4cb1876e10423c1c50907491ba63748782994b07cc6524caf83f6043c0de4cab8a1232a41d246218c9232ac604451b8306177420b45158a36188428a4cad83e61142655c7370e761d5c3af85f70c4e145a654c37f073d329e27f85630c2532966048bef033d328e05e83a499431a140654c9f9936114a64ec45119371cf43b14c998e1e1a0264bc4af187932563b285188d3b0334342869c992712843794c918b861002647cc030bed32360f28166990b17dc638c7570e6d31266048beb0195310e37a86a8987f19a439a4c1380ae01640f546658cca1aa25fbc49109952fb65f68c088f2307543a4478f8192145c3b2c6890ec91e3601e80b50f17007403e4789891e31c23c3c1fb19011dfe058802c8efb02f406547798272161c34183b9058a03b4131477781da14ec1314773841a30fa363c0410d8d1b161a486c48edb082464247618412312239fc20918851bee24586fa86bf0d241af435b86920d6a399c03b18251cae26c8bf68e0300ec380470b8af21c2a382c6530e09089e1028226845308141144225840a0892228c43f08a10d9e1a5836686db0d2c1b642ad86760ab210ac2030429084e1018212842f080c10b4387869a0e1a154c33b0551095610382548dd700ec1ac43b3869e0eca1b4c34b06d10dae1a5836a875f0d3c1d743b1869e0ec2201c44108050e9622283a48d471bac35146e78dd61b9a344c6eb0d11075639f81d48d3f1cfc34f47158e7e1c52374c73f0e551a1e39f868680231ba4008467f8dd219fa33dc6e90cf51b2e37486ca8ccb1ccc332475f8ec21d7a389c7610e251b463b986d08e3f1dcc38f47578efe1df2393c77f0e4d1b863bf86e08d9f1dfc36747458f121d12334c7890cd11c963c487248e1f1e2438746df8f121b7a369c7890da515d63ab85748ed31d5c3b447318eae1cc2391c7570e451c263b687088cfb1db433e47218ef21c82355c7770d5519663bb86588e331ddc38c462d8f1e18b23b7c78b0c591d263c8862c8e8f1e3431647458f0e18b22bac76f0ae911863a384608e871d1423046ab8e861182354c74908c1075635481d48d4f1a9c0ea46a38d560752334c6a303a9004633480108ccb199400846618cc2004232ec65d0021196632c80108d3307cc21f84510e6e1dfc34c816d033a1df42e285f50e6a1e2436f827305df0ce417742f186720bc2200c44108010f7622183dc87bf110c1ef43a7888a0e9a1c2c34d07090e261a6838887070d341c143b5869e0ed2227c43f089d112e21f844a889b10fc2264425888e109261ec2091879307e2248c1e988f082c6234c3785be30da604c1f9180103060608c0897eb14ec5fa468d86921a32397c3390e5d19de1a586768823111c208438f86a60e3a5f1c20d17c5088610482208463082c118425d841a0972130c20d04c10f061aa83c087d711241f543e988920fa2132c20d04c9097e106825e84c70834131437386a20dca1f2c44907c90f9e22483e68833111c20c4415888e1052209c4470825105e223841698d70d446354c6585ba3192618c20b18611a0e2248682838b08340e24c8b807e310408e4c89829e321e39c86938ee61a4a642caf50442320e257837c9903043c0b046a58d4a075263fc03b0db531f607e8c7b98221b6a63cc0d506b931de24984cb18eb11bc2b44c49825e31240b046d78ee61b5a639c05f03d531c62a38c6f8db61dae37a876a98db034c1ae406780b6019c1be4c6b80ce12e41b94c69841a174c2e6826498cf030405f802c98cb15f4631c12d058131860978c4a98bf05b40ce4c5d83e61d040ce86a18dd61a8262dc5d306113166116830888a710fc2294c57825a0af262ac7390ee31dcc3b84c53895e132a628c05b189f00fc03e4c4d8c6218dc309435d869200ec07d8c1106b9312e224858306de0faa624c44915ea30f42c183ea988f0d4c2758480988b01040cd46bf8dd21afa010c01b004201f2621c4b31879310600f807c987f0994016822b02fe0c3261ec05b044112ce25b84b30c85094e10382529877174c18546dd89a6081411a86dc987319541a34c3783fe0cc41a34c358ba60c32619c177038130c6275809d046130be32385410be930b624484c498571434285848098530f5c1fc4c27840a0214113465b846e196a612c37306f9308e4c388ef014e2112610c6370c5e16f260fc12f07d1307601c835e9837075c0ef8160983314bc1e6435f891a0d7a32dc48d09a6)) (q (ReplayFast.packedGroup 6 0x2746270823088b711245108a3b1456289c5088349091200e429086db040a136437686ab093e12744e8404588b601141e948ab817a07e465f80ca8cc30d3452280db0cc10116510863f08b618d42da8a31146a011445588e58b2628ba455cc231155011651a8045093e12744724045946a29e401c84890db61bb43338a7114ea17241a4863f0c6a16d422484471156167452f83cb1b3a11bc022835517ea0d8452c82070d5629ac5208db906f929ae1b084470cee0dac1f683f1070222a40ae837c808b2fcc4728a6b17f6011410a4c23893e1274526c44913a3283c6358a2491cb11245208c6b14d522ae01c84890692028422481e3088e29345388a790db61bb43338a7507960d545fa8a59040e1aac47289dd13ca0fbc4558caf18452396224838113ae274420f83ef11ca043c6e64d9d8892111c6db4a758892111c22f851d1b3a36dc53a4a4d8072122436d86f30ed229341e54ddf81c2098a526c4890892111c07183c10a3a11d42338a4b8a8617842f48501147129262708500948f326c28b445b88b62812522c3ff0769116e5188a35078e377c22d8a271442136424480390db61bb43338de0948714c4070828d04c5116e31d81e3148a291c5248a4b091200e41ff86db0dda1bbc333871905aa36741da8de308b6290c526853101c20a34131830d182a162c6164de389a237866ce8a2a9bbf0f1c0508a3503ba078c2238a21146228ac513848900721b6c1ff80870dda1bdc37987190cfe1cc41da8a150a620384146826305e6070450e8197015a109c19088d49bbb0d64665cc930769310600b8c408e8f08dc6be8d0706bd1cb63b8874686d70154253836a8e530fcc4e8466189421982373cc550b49149e11b8d7c8023148c348848f069209cc38080d30a92151c0f7816f0a4e0954129842108020c7409187290e5a1b5c37386a317ae00446654ddb80ba2fea331c6630de5376637983588df708dc37d48e191c21bda6ebc4471bab0274275838e9ba714c41314dd1803a02d26e7c7690a85373644e83ed113d372e19e81be9b931d5c2f94dc78892111c6d948ad865e06fa428c8511b8e22a421188ac9b8f107c21088b09b8b107c4a74dc3889225426e0c1f31b7611426dfcc1101ed1c8639086ee9b7b19446048dbb993614626b0c5cb1ac234aa3a8c7510dea0d5a6dcc05b007e057403e4db781c60f026dac3f1135536ce1aa8bf48bf3192c2fc4d578bba060c18645278a4e171412a485398aa168a428c8511aae214a6cdc4891b35360e2438d829b63015410a4d9d810e36726d7c2631b5b11d41184dab85e630c26d4c00d06d9369e2e884109b4b0bcc1314c2789a608dc61349c98ba61852470c69101f50ed606d8529076902260a48072809f27244e5841f11c100461018089009e00426d1c66b0ded36865f982149b3f110c1d946fb89a61bea6cec3ff0711366e2ce84c4870f199c1c34d9981aa03ea6cbc0350db616fc0384d958b921bb436d4d93806a1bdc377867b05aa01cc1668c2c9b231abc36d44f789ee053a6c7c04d00e536362ca89209b1711d42b440a9810a02a266bc6f506b51d0e3a184c48db3335c36c484381aa14841d94809908620241f788468cbb08ec32e4d89829a01ca6c3c49d06cd361604584d90711360e2c985469b0303b429d82649aff14c412f4d7d810a02b26bdc49d009a0db26bcc52901b60eca6bbc14b01f535d6291854685c70b8c08a81629ae70ce42e2874499b714e466d45f78b8a17da6b8c5530ac630aa690c4a108c1347e09781608be3347c2f84ccd883a170c32581f3199a0c8c69043a583f202f41d284529adf07dc0a786930e72114a20ac1830bba10526b6c6530ab216e2691c64b1a4535ae0b68d698b8a0bba6b3c58505893596325841d08a133ce0fc8cf29ac707e42294d618dc21dba6afc24b0a7a0a726aec86f09ea21aa638cc710bf1356e1f983ef13c5356628485168ea70244105875297af0b34091856f05592a961e18418931326245da859717ad26262c9859d176d23460ca8197154923364668989083e2342466c41d08462332643c1f7190d355e20e88589aab170c642415183ee05426a9c56d0b45354607580e703d5353e1db83e49a9b04640dd4d4b8c9e07dc1f98c869a9305dc1864c8182f20e2c20b477f83f61dfc6404d1b8ca213d42e1841d0bed049e0938d1a9a8f099c6948bda9a0b341436d4ce5865a3392178c6df05e135160bb8c3a99cf1d146734d43817a07c46a0cccd1a7f2fac0644cf18ca207e46784d3d820a044c0164ce999d2032269dc03d016934e61db83e88d3b1a740cc4c3f887e0fbc0928c3f08a534de24a85689a6b012c10b4d3389d208c2698c1f3199934be2e185f68d3f1a7c0ce43a5874a1c4e389873a857b0af42c082629a5b05cc08481bc9a5709343974d2981c20972693c13907d5349609783ea9a47113c690cc710be932163258c849a3f31c42284d199a320edc31b84149a3b0d541a984128eff10dc0ef812b025232bc660877e9a3715cc1554d19876e104c1f4838d17d1345e39a84509a2b0e340c084169a27007c08e4d118c9207c427a878f814e1e3a687cc9901953436350819e8d3f1a7c372462189ea1882685c04101691a6621186988e870b543a14d09876e1a0a683c67f0ded34162628d0385aa1bba680c03f182600b267fc15d007e) (q (ReplayFast.packedGroup 6 0x348a747c04102393a3626d85009d1710dc0e146a18412083415f444f8d42113a744c4a909953a1e6b5831d02da1a7a742c25906153a0e73e84809d031cd45eb4e7f822a248273ec35506a20f923f0c20d06aa14ec24047df8fbe1f842404e7b84e62c8273cc355077230aa73bc53b079d39d65f483ea9ae70ee460f4c2f885e105a350c7390e6e1dc43ab85a30c4a30ba226c1f7024611322fac5c302de17d4350819c8d2f35cc34b46a58dc21a9267dccfb0bed39ce21d86189ce310cc6594d6188823582644c64f08a51136644844c9cdf04e416245f999f617e2736c64f0a8231c62118d31064631c26b0c33b1ac1317662e84509cd70b6c2db4e6983ee07d44114e678c9e259a732c3ef12a9398e195833104c538f671e8db08a2707dc2894c878246321a730c1231c291b6632781f70db12f5e32884528897194422546d997ae0fcc36c4e5f801204ea2b3c56f059a1692289c6510a26114a24bc567092d2ece2f785eb176539762f187449cb704e41614e59865a1862062cbeb018936c62538db092ff25fc43e42f581d20bd272bc437195d34360b78d0d1a5d39567238416985b0bcc14d46998c961a623a8c7511859394e03182209b4b0a2c6d241a7811e069a728c1f71aa9393e1948d3a9c9b10bc3094e4b83060c3a724c5bf00ed214e2a0885308a5391e0c18179066d0bd617a82629c8707dc1f9856f0246193c7214e4588520edc1e54e4388a61ce434986d70ee238540a782730b45262e1f9898a9c8315bc09187909c7f193c0fb83f308a537460098dd090eb21e41f6887493030b3c47f497f87e60fc44bf487d90fa26341f78980834f069c05a4e35808238d271ec6b30ce619da71dc0e104c138e6480890f059a216a71bc00902392f562ca8bd49c6b06d408e8023016938ce6a883c08dcf1b9c22940af9216216c1f78906815702bc00180aa9c6316fc1ad4e2f98aa114a289c73b0ebe144a716c0e504c138ae29180d304a938a670e8da314d5389e069883e9c4b07cc6aa4661840e198261fc1f7187d1bee04286fa94eb122c53a4d55883a355234cc3170d31388e24683569c1f12a4707479f83e61e7a6f1c4951bc538862448c7e9b37127c6cd4e1f80721b6a05bc48d016d330621b8cc0994f10d46534ca5864a329270dc2371c3535ae18e8d6a990310c46404c598bb6316260ec34918391cae102872a986f195461b4e1d89120d6a70dc085044b134c1124e19891e1b6a693c5871a4d385e25484ab0c8538562b782aa874f114438983a69c27077c0ec81bc9c23138c1c74e0f89b612442404e0d80c207aa705cadd04de2c8210ac49f042931ce2598221025631ca65fccdb04c51e7e20f844e8f3b1e743cf84808ffb0fb465f47fb8ff60fbc3fe4e09887e110c4ef4e07849a0a02702c4f50c92145a701c0bd0a120e9a700c091046137e632985b49b8b07f41a34dc38ac216ea690c5091b7932fe3278d52907f148c129459984e62852028ca2f097a014402289fd0b3212f40288a05078e29345fd8a210912308c1ca834b142a28ac51c8a27040e0f5c29480db09a23482404c719076520161eb8d788b3312f4028804513fa01445028a0f0d7a0abc50d8a4d097a014450283c7141e1af41578395145e18fc31a85bd1456289c65f83ff06db0f24518405180a228ba029c28704c101464048e0100d62884526848900761b6c37987230dee1a4437685c900a20f5c0298a2b030e0f0c6e180231a7637e2029c0f7019e370c515405181e229346118449088e0db41fc83f7001a014c02885990b1e167407b81f31b8a079c22481dd08a21ce439d86d70d0a0ab40658805107e37b616c81629b87112422388118a5e0f02404ca0f1c021124223813d101214bc1e080171bd920265178a4d10120f5c51548099c0638045108a4d1b86122401d86db0dde0b5403581450dda1724611836d00a20fcc260865108a21cec34280cb01e20f3421b813d08922024408856101e620d2701c0f108360f32700ca4d1bff0d8425e837c9bfb14c42b44dfb982203f26fcc9fd032628c26fbc4951beb13846f14c15892a305430684750a0137ce01e8dec9be328c40ca8a1c9bdf28541378a1c9bdb016c03e4d178cd2345a6f5c023002e02d26f4c0010db5348669083b29bcf08f41864de59bae18ec31a81e3088e186418684df04c6008c1c74de38c1a14026f0c1b51a1535de06a8d769b9b0f041e74db597e619d26d4c5c91b51340e6818db51115340e1f683f3110d32fe22484470b3a0f5c4ee4bfb808a0e744fe4bf58b9219da5f6c1f917d90ed6130830e808b01141c983b48df708cc362c19701590ed65028a39008a375c51a8a11072228c451086fb147600e42698237010a121436286db0cb61bb437b82e90e3219fc52180ad142a10841da83c7145529e66818c2c94eb17a42a146fb86921bec3608c1c94b314842a34a4580460472520c0e10239239668186da88b71b6c68380ac808b011450283c5146a29045228a39090a296451384d114ea28ec510845b0d8a17ac4728a1c94eb0114538c3c9140929ae24f804b042929165208a39047208dc51a8485008a281452c8a4494bf0cec2b78744948b28d450e8a1111cb06e41e28a2b14420f2421a86db14760cf437988e50a42286c3b48a450a8d296601c8a20948b099c136833705e62852520c3990089) (ReplayFast.packedGroup 6 0x2d240e88b749aa70d4c1cf4d1d82f23472212cdd30eee03a4212479f85b615f416082bf03ce0914321419d82da07cc32783ed0f3e1ce439a87370ee21b7c5f2872f033a09ac1398d52820f05cc08381be915b07f44564cf985ba33e2616cc2d053d3d5600b8015035606127a9cf5315ca09c45694f5384de09ec5944ef982da3be27a8c8bb1192072c45c4c5d83e6107c62e4c85884607cc6424f4f81360e3a4bfc42912fd137626d84dd0c8505461f98123059a05426c5c98b10d511962328d8a9e9b03b434143bb8af60eea767c63d0c6616f22abcecf16b612145ac454d8a9a155c2404bd596de16545b94bd397aa2f4a79ec6571e79262e4b382cf123d21ee4c5887a9e9707ec08681629dbb230c46383f3109539967328edc9e9315ec2c382e6939319544e44f47836a3a3a570cae104de2c926a2c35106de35142404f4587e621aa7a1cb390b262cf2788c52f1e213c6e5b98b47052a2b7263ec03b18f937ee0698dfa880305bc2004f0783e6107c2284ef98b961002644c1f9191139ce0968e5284a7148c136825298f731ec07c4e6f8b0e39ba53cca791c3936260258d8899bb033c1ea83c0983315f477c4c018cae3c6a393c655066639ca200c1f3083e30043938400907f30642b446c5810e1b12108c6c30406148c06986ab0cb2084441f43bf889233720e4ccdb04c905f60be83bf0825033601f8f06818f031c0e480cc9e830cec09186a29a1f02f46878e0288071144393840296af02f45ab4e858bae3a1279fc5d318093c7e7738bf68eab0c8431041cb862e072a219c6571e3d0e5e0bc8d7308661d541cb81c09e7b0b6c2be85bc9b7719446dd8ef29cbf397c0f54f3b84722ab279cc46d08ca132a79bc47108d2132a79ac47308d6132a776c20b1dd93cce2be82c09daf3b5c5ad4f31806e06440564f2f89a613ea129c49f054613143a58bf30d86085c00682529a0f341c1ac4f2d9b3a0f2a795c4af0ecd3ca624885008bf3192c2fc46d3881e102c1e646cd90d62314079891e84ff0cf458c41cb859609342e2854103961b3413f41cb8da61b7c0e54e079c0e1b8a793c57b07c93c962ae854f09013c8e28686429e330a2c35a418183023c62790c3b708253c7e16d8dc49e3b060c2ee830a9e370b940ff83469e230d4c24a8f109e3305f40164e9587163a522eac5d50bb2120278bc48f1c3d3c56255857f0901000e222844100053c4e26e84df08213c4626f84809e1f1114220843f13a51d3e391874e87eb0fd436d40038dfa172438486ed070a000c36d43f58e420fd2786c7230dfd3c2e222844109a20e0a6c3c4450886361a784c441088603541d84f0781c600b26c9c04d06d134d6268838899ef127c02586ed1b262fcc69a43df97ae33dc1ef4d338afa190a19ac3350c350bee17d8d329e0b336c12f469f82da1a7c66445338a6e14cc3214f03895e0882780c52d0a56190a0cfc1f1064a029c0cf478f83e21e3a77fc109022e319a52eca5d03d53bf62bc857709013bee32b82e11de93be616e8cb49def15ec2da4ef5865e3712778c4c71de13bce3288d629de313245844eef8ca6184a2cfc64d1ac61ce439d87710ebe167c3148518998b15346fc40778af60faa03ac077000201d225ac4b50c850436086810118ce07ac0ba8cc49ddb08241244eeb838205d41c74ccf999e0b12408c3d310220f32774c1e1021e06fa773c46308da1402686c1f1064a029c6864ee589ba140275ec4390c353aee2b2861a81ff15646fc405180a228d207cc0ff000a03e26e0c6511b813a7e4b28421118539c62768ebc9cc30b347304e5b806a38626b9c5d11ce135162bf8d729a33161c72d4c818bb23202612c32d1a8925fe68e8d1890fb3ad461248759d6a3a7a3fdc565053d1fe675d8bd68f4704541e947a190fa25fc43a43e387c60f2a3cec79d0ff61e8a3cec79d0f420fc43fc479d87e60fb43ce4ee395522d3276bcab1046e2c12554ced7047208d45544ed79dae2aba770c09905fe03a40c24edf82ae07aa76ec96312a20fc44344bf597ea1bb276dcaa704662bb2637c48f007631bc2a54ed59daa2dc2523c90b10b60fcc487444b8ca2291c2254c9d8ca2327428b4e659cca21b41f688649ccb0fcc7324ed990d60fbc4a94b8f89a2134c5c74ed7846e08e45814ed39da629ea76acb0d046e2ada769c23715053b46582823315611f163cd87c507de1f22767c48d09122de2766c0350f113b2e29185489d93199c1c44ec7822a058275bc6330c7a3ada762cadd028e2cd2761cbe702cd39261ad80351c913b0601d87889d7f123c6cb4ebd891a05a275dc6511b75326e2258c9b0a293ae63288c9e9d6f156c2dc4eb586a20df2759c0ed079d3ac62e1816f08421002741c4951bf9381e3688e069c5f35cc74148538c9e214a70ac64f07da38bc3fe41cb9c2a072c1774eaf80aa085a756c11903853aae08c8e8a9d530c8c4e540c5818a1142373c64f0ada0fb43734e9984ae3a641854dcd88523732753c0e307953a963bb8a43079933ee2118cfa9d47374c750c777079d0aa609182a89cfb14c41304b8b809a012c5c543bb87760fa273ace7d1ce93a5e2988e969d3f3094258837c9d3b023c04681ea9d3709340934e9983be0b0274bc7e1079d3a562148410889f1504327844e89ef15b409284f70b493a4e1f688909d23077c2124d23883a)))) (q (q (ReplayFast.packedGroup 6 0x2df267dc1fb195e043c6a94be58ca214620cfcbe5033d33be0f381e900d133b60328e0c999f13242638480998f10846864cad8ca232b2662c7db037932f67038d2a99572d3c1398b1885531b8c36b82a8872f07f432a8333072d327e10c8cce992b10d430d4c71876e34e42158e90989305bc0f984028aff07e462444b587ca349c2bf826088e711cc25784ad00d200b2044c033011112c625884b48d5b1ab46d8401b80363d2a2a6c01b0a99033600d80cc98cf006c79245d580361752617c01b1e29060600d81809857006c77f4bfd803633ba5f4c01b1de12f9e00d8efc821b006c0864b09803632f23ffc01b1d851fc600d8e0e8fdb006c6b8477f80361dfa3f3c01b1a791d4e00d87528fcb006c61547db803634023b9c01b0ee51f6600d8bfc8faf006c5844135803604d23e3c01b17cd1b5600d8be8805b006c016448180361202367c3171a5509f636a86cf04f914de6818920880f14dc20383c08f83006c2cd84e91e491efe01c83588f3b07cc3ce479988ce1e621a8c31b06a11e7e32b879e8f63174472647af8ba230ba3d6c57719891eae00d801918cd004622080108f4f0cec72047a59b9a0f4a062c1f901891e763258cfa8f3311bc74b45f5884217d23cac64b18e1144e28485128e0b0b3c721414f87e638fc166814f0e710cd60ec8346840307f4676401980321f2207fc1ff1871006600c87b504021f043ca87cd1ef614240fc8ef30ca2327c39d84ed0d0a3de46554019804a082c00c83111ee20cd407f80b50f6a2aa43e087950f9a3dd43d343358faa1ed418d87be81ff0c4432a843b004e03fc19a839d17ba070c77682931e6d0806106820106223dc407f879d0f4a1eac69f83110f321eb438284351d751eb618e83250fb11eae10682e11eed1e963ce820101fe11ac23c84ed0a0230dc3d2855b1ed91e963cc87a50f821e5467887cc8f4b1e5405387b48f331e641f987b08f3b080407f83110f3a0e741cc8eac8f3b080407f83111ee20cd408c8efb0622083414b82df0f7e1c1418d87b48e0b1e941f987fe866b0824105843b004e1c9c19a8639052609240f088ac81ff0c447b8820904161e743d581fd087603fc3828f690c723ba41244705873a043c0e140ff8caa371421d81fd01fe0e745ee81c11dda3dcc31c870505cd1eae3d687ab0fb20c7c3d747ab86260c543d547ad8fae1f9c18c87ac81ff1954106820908e6082c21d8dc51ed2334430d86390ece09240f282c501fe0b9a3cec79d0fae1f9c18d87ec8f3b1e7418b83210fb11e763f283130fe10afe10682091cde11f4235847908e6315c15f879c840308043e647938ab216ea316c6510a12325467942018f2a19440fc84730f8202f428487b51ef6195410084ed073a0e646ac878f0ec61e9c34387150666009c3be8e0317ba01ac1b08eed06fa18e43b3861684031ed428480bd0f2619440fc843f041a0094100820b003232ac05080b5072a032467887db0e4e35cc34086850d0e13cc27787bf0b821f1c36f870f0ec60ce431681710e5e380c28c84a307b219a4292858f054e331a655c0bd03f2082c71880270f4e029c65180c908361a043878caa9ef71ed428480bd08d611e43ea850109ea38143108cf10ec6106c7bd4f7d95c609ac5934f7b81421c546554f79814233ca7bbc56105313dd60538cf09ee70834104820b03be07846674f71841a082c183830903c218e47764f6f886e04641e945f38c9213d42f94f6d841a0b84198829886a319241a84f6b8a160922227c3f3089d357e16b8ef4804318dc318832700420c2a0a7c56f02461a4c36b8771029e39842d180f11abd3da61998c049bf3006c2ac86371de237e26dfc03b1b7d3d9e31e86330b6936fe6df86da9ebb195c77a4ed39da62a4279bc6390c2d3ad61948dc48f5307fc32a832b068d199601a87a8875b18dc30b436386c60eb43324eaf8912388424e8c42833b0c5420f819c8fb70ca43ed4e31867a3b8a62fc31d18bd38be31783469b4707ec0dd8d5383be058a390c72106b13046328850918221d2269fc11505be0a5a68ec2df02c5304639e8f068fef1cd478347f38afa16e23f1cc1106b11f7e0f18642857f15f415f47db82ee0c1a3e7cf5f1de51f2e21b83ca8f870f241cf47b9891a0d6a3d4ce3100e51e5e31b862f0b7117de1ff8d8488ff129c757447b9b460d6223bc1f901910d4e0fc8d3f08a1006e00d8353086e1ea2238c2b7044111a6284835583f232721a9c01b0f2e106c3e587b9014e1f3c604873b0d0a33cc3e1435189ea17da010c1d7068d006e3cb8355003600841a8855907950d461aa87db021e0f32015c1f91aa90086015835305ca0084238835106aa0f2c3b3837c86a711ec2348355079a3d741e5402b9a3a11fc015846908ee11c41a98dc50c621f7c717810f10211f7e6e286570fb73cdc0108eb486a711a423b850106a60d541e681b5073d009e0fe83331871006e013801b016a1f6a3eec0a71a851f6e3ed8d5308d211dc28047db9aa63d9c27687a903e21f6c0538ab90f9e029c3ee8cf10f951f763fb841f0fe51f6e23d846908ee11c43ed87e30fba14247b4841f0fbd3da63f1847b08d211dc2388c9d0fbd3d9e1a983551b4d3d962848eb89ec702f42848d109ec304bc1f34f5f8e761a146794f5d823215a27adc31d0bed3d660ef81d9037d3d5e0ed824883a3) (q (ReplayFast.packedGroup 6 0x9dc50e82671a520bcc50880e104c211d4331832b13fa3ca4721473383ce077409e816706f22894398c2171e1a30a2396c36d0cde099c51a859d01e2011400b8a31078a0b1c31f81e7041e0b0c0ee8a2b13fa285402081b701c22904130813d02ce11bc5108ddb1b3628943a78c2886db005c1b6402f80ce088200bca21005e00ec00b8a3509121cc41ab470384e631b2017c017146a122436d802f00a21c0c399402f805e286c00b8a3509121b6c37782d50e591cc60178a1b0dde0b5400b8a35008a27f4381872d9b3628ba381c02f14361bcc3b48017146a014451d85951d3229d41ce8a388dff26c4211841d11a919ae50d8a0504ea2872330ca2b1b32281200bc375002e28922e3c4490e61005e396802f0836079c22481dd0c7e111c3358dc70582171c0b18811003e005c37f8a0914a2052c135866105463c0c51f46ff8cd6371c50a85c70e5a1bfc1358a048dff005c224841b088e171c40880cf0e5a07a450246618892220444986611d2622520f4c14b01f700ec47086ea802f112420d84470b8e204400f80cf002e00bc0ee81e702c619ac6e3872d14ca295c506826b00760d6437b869101f601f40f445c78cd60f1c6ce846f0c7e00bc31a85b90b8d19be1368a3a8cd728bc20d83cd07961cb401781e70c7e19ac1608a4314560f5c1bd802f03ce11240ee844702ce27cc0a688a31142107420f8a73114e213c6eb8ce48cd7106c1e683cb0e5a19ac50786bd192e28ac5108a1513e6201401a84a11bb119ae3358a2f042e28aa335c41b07960f3451785c90dda1bfc250802f0c7e079c10782c30d7a0d843358a5314a229541ab835908b219ba335c7030cd60a8c23f45c78b8e132a398c4ad06e51cb60178a1a8cc300bc31a863f0ac216e20f4c1e903ce07740f189f88b8f124c2e345ef807e04722e3c41b08ce3902017ca210836171c7208467145e28ec24783570de61da423a851d005e28d42c98a4a805f00bc20d8e4108ce28ec24783570de61da423a851d18a6162c2a18a750bc23ca451c45c7805e083c795805089a3064c63e404f99960d5a017c04f0b1600bc51a8c231442109e2448750809f00bc5138a05067a1f8c5078203146a013c163841b0892111c2688495144237c424483570de61cc42e38def1b6614c46fe85e11bca29cc21345c78cc2371c3b944d1883607740f181bf140a28d4611853d0aae18ec31a841b0c32112421e844713de288450e8df114720d241ab85ef09a21bb447b88ed11ce23c447e88fb0d5619443fe856d0a12171c3964a27867a1f8c017804f01e22fec31d8635083618642248447144e29844a7890912b625644ae83ed09ea29da530c4490842107448e88c31216043c1908e6514c1289e22483c7088e25944ab895f122225ac1f68a6d072a3a424b8c41d11811f8e0178a35009e099c1498287140a1dce20d8a21142a37c42448357007637ea37ac03b18f5198620d8a05144228ac6f880d50c8300ec3f180fc805f013c20d8449088e00bc40880cf140a288401d86eb0dee1a443208267052237c407e4641867a013c2d8841b005e124c41f83cd1b8e112422388110046190431d81e90c6a078c30c830b13a20922017c02f073a013c1e38a0f147228845158a2f091a0d5c37685c908f7373410bc3d70ced00be02783c706ea00bc5078a39144a28844fe8a2b145e30741eb8bf4805f006402783c70b62190431d81e90ece3ce42378499095a378c1248dd706f633bc0178113020a1f9c16c877300fe283c5128a21144e27f45158a1500aa00e4330402f83c6106c0ee81c1009e0a4c0f3863f05ce0a841628a41005e28945078a2100aa11ec10b44a788923992027c41b094e013c24886410c7607a431a833d0c2e292412446dd92e225cc20e89768b33111c22485991b6628aa253cedf009e28ec5078a39140a122c774820309a2129c5138ec3069a1aa437a83571441129e51d8a390bd23ba42458dd7142237341a584a70dba3b6a76fc0f108360f4a74cc5210a463a645154ec3894e37361ba8a2489a313442698a271bae28421afc52306bd2ffe2a4845f17fd013e5078733040628d46e68c23147628841a48ec3140a3ba402781b5143a17b41ce8a390dba28446eb8a2709a21aac3768356809f28d43998ec3140a3b6c51d8edf083618ec31a83110c2e013a774c51d0a423674515404f88360f2c50e863b03c6111c6e38d9d142a0c2c23a804f1c020bac5084edf8bda3b6e19e8a1c9d87288451d841b01e20f447108dc70dee28543488701067a37c2399c41b147628844fe804501e21ccc1e88e999b8e285252ec68d007623824fcca5d13f2051c5064cf799ee387274bc5090ca21e143368516997702f42848cba94a729541eb8a529d2327f45398dd7147208dc5084a73944e0ffc5154a6d878e29b41ff8a729c9b04644564e43846e28e26b7c1251add166650285991475390679683d29c1f012c0268a4c9c1b26c44dc4e0792ca15044b14dcd890e28ea6b9c4350ab231326b8cedb15e5354e1488f1880430b5c0108e99058218bc19a4d4189fa13fc5f34d3f802a007404c807d02be3b7a2afc03d19f915462af855109011ca6394889f07da2262394c3ef0e51198e0708f4686bf123c2f4866306bd12d625a813307cd34f624985b11bf926c646b8421136134ae0538d409a1b15ec2dc4d01846e) (ReplayFast.packedGroup 6 0x9cc71347518ba60cac30b474f8132079a39fc57d1cd519e60f38bfd0cf11cce2bd85bc8e5b0ddc1f547298e521cb40a6814915a91cb6543814b14f91ca67628a8c802f005c6764703802e33f22afc0170abd12c600b84b08d8f005c69f46a5802e331234ac0170f811a2e00b8f048cf3005c71b44dd802e137200dc017003519be00b8e5e8393005c0e44663802e3c8a330c017197d043600b810c8c87005c74e4533802e14ca31fc0171e0118ee00b8d328c6b005c34a461d802e31ca2e3c0171c2d166e00b8cda8b33005c3a944b3802e3542253c0170fb5112600b8cfe888f005c675443d802e304a1d9c0170d8d0e8e00b84b28743005c39f436d802e2fe21aec0170fb1083e00b859a81bf005c06f40dd802e0372004c017001107ae00b864283cf005c0f541dd802e14cc71940d797ce16e2068cb2105462bda062c017034238da044c01709ca1f02037c017041217ec30184fd09661202028c0d1031203f2022c4890db500ce2988da4802f28bc00b837b0065005e04480c500de0f5c00b8a3100a2281402283c51401014651080c500de0f5c06b8a3500a228ec2c984a681af005c51883c314550316396803280df112406b8e6501ae0314037803306f604f40198a3503ba2814022815d041e16740f3420f94b60e544ff41e780a239fa0eeca210912308c0288e2106ba36a437640d780a211241d98918818b014431a84490c7e267c06285610b3103162248051133e079c0ee80d706d901be00b8a31089210f422383a3074201bc062820f086a10dc2e386610c96198c30e8d310e6a1d0436f866f114a22842e1863b03ce112431f82c10496095c6b588968cdf07cc0f38449087a18fc22383f313ba05bc7a089c10582092c12b8d6b138d198e47583f3109d19864f183f3114d1876224843d088e192c69887350e82187445288a10b860b5c31dca5f112118760f98449087a111c1f989dd02de0b5c7a089c08b8f079c224843d0c7e111c4ef88a313b6278447485c30c8e05bc0f787a7137e171c16b82c08b8f07bc224844713b605bc00b843d0496095c4e283391d0e35ac09f86a4841f083c062c03300d6014400b8a31089224844d5864f106a10dc06288d3014e25ba037c3a300a2112430e863b0b8e26ac41a806f135918ee0198051002e28c431a8449087a18fc1d989ab110e10dc21a81f711a626bc0b78d310e823d044ca82db06f616f21d9c0330c6a18fc1d9461d8066014431a84490c7e111c4d483b38ac20eca2e3c1e703ba0b8a1b6c44906da273a2ccc2e10b710ece1bd85b486db1124394406f806601ac00b806e841f079c0ee80d7822a3472037c0bd0afd00ce00b8a31006628141e489f3145e01bc0288a3b1d32165c1d9403393e628bc00b8a3101e200cc1e18dc70b3228ea019c9f300de28bc0a6820f146a288401980f100a228ac33080d518f2035c345845906da2022253ce991d81083e0288017146228842448c7914560f0c6e38a3b03c62852037ca2f13e6286c037820f0b8e129c0f381dd1d8d171e02880171462079c22481dd1242340c0b083c9147503660b78c5c80df286c107805101b224842c98a350892340c0f381dd00de058223dc92107da2472037c01714620f14078847b00de288206cca1b01b2045450d8449041e399206cc20f0892079c06c4599942a2814510814903c5148623384ca88f7005c5188a2b078a2812107c58b041e16c40288a3b1d320ece7668a20841f18d431f85b50b8e052400b8a31078628d40288a211456171c2448c7883c7123c38140d780a2362433a86790b92187410b8d7706ea282a044c017073628c2028c66301ae022451781e300a216645158a35144212242e3803b0db61bb42e482170e5902264f98a2f03c628d406b8e0f002e28c41e48a05011219ec37b8e1d1441078e06b820f0cde099c00b8a310e66285206cc1dd02c2399206bca3b143a1d3c290820f0cde099c00b8a3104f6285450280e11442123c06b8a35008a27f40db8e8f145e05742c989f317f6396c51c86f30bd6373a06bca2104f628143378a15041e078c37685c901b2283c25782af187a035a0f1c48f0cde28541078267002e28c472d89f3007e057452081b71c3e27f206cca2f0e9e035c1bc82171449035e4f9874f144209ec502866f142a083c133863b03c628bc72d86ed0b9211ec50782af1bce34a2037c9f31cb61bcc39186f70cf61bb438c85c9006a04f423d89ef0a42005c21e8a4d06da013461483b306d20fdc037859101ae036405e81f91a2d1d3e5158599802e28c41d483c3078a1662399c4351a791cc60118230841f083c50d466f8cde09c413785c714751cb61bb8a248cdf198c50e466b8026344a331c20f067a286a1b6ca2b07ae2932107c36d0cc6005c5188a3b041e29341e28a2b058e18d4224863f145e16e41eb859712a90db6107801714620f0c16381e7089207742e380f102c628bc5158a4d02960db22e3c01714e228c21b6c3d710c9083e163863f03ce083c161836d0cd6005c51886630c1e0f0c1338a2f145628140a5826b142a14c4130801f0cde124c2e38dfd144a162c398466f86da0b1c31f81e7145e07740b18635089216f47324663947609e4502436d858e18fc1b68635145e16e4163863f03ce083c161836d002e28c41e2872d145628ec2cb890f0e660db43378a151476))) (q (ReplayFast.packedGroup 6 0x35ce27e8d729bf72bd472980769beb0dd46934df190c237be75a884a9bcf0e6c0d84de5814206c21f3c68315ea0f941f384b71ca5376e1e38f269bb313d459d4dd789ea14526e7c5591245373639b8eb90eae189c2f94c03864213d42f98c030a29371e2ec88669b6b0b2479e892c9b67262c27a8b709b53195c31d88ff1b4b216c16489009abb36941648d5c9b4b24bc27a89329b432d1c13b8b729b3b34fc1314cfd8cae371262ecc5d19f92026184830b04562022634c5db061127a623a89e895d331a430b41b196e22ba455b41a5807e06c40d2870297e32fc43d24ae984722d1a55ec5b50a66333a554caa915792b2e2368c3d1ed5277e24884c713bd095e7a9825695472ba4565819515452ba60cb819115d136665818aaf1c362d326cbcf39092223ec3048500943b17fc2e3417b82f6287263ac46318e936264908913059a2172512ca250fad33f648e886912c2259446189590c9207bc67e4d77892a13742fd85009adf0fbc3ca884a936f20e440183ef106926b64db888d07de26b2473c5fd0ba2239c1cf4d6b87320f4a6a8ce7d1a7f03a407281e69a7b0b244984c238efa1d946ac4981921e260442d44e78caa308a271c4e309cd1d9e3b386550bf6171a699c3ef1231347631d8a348f5b1eb43f2840a9a2f21944308e9b10bd344e07185ee99ff03847594cfd81e617d2677c6530b6d33b6329861699d71e2c73a4ce59cee1e925fcc03917f1312631b862f0b6914862378520880f101c1b6440b8ca6102a4f4c4670a012646462896912c21e7449e487b90f626423edcb1b15b209bc59f4773803a1dca037c4ff00dd1e661f78d6e8ea3107c624410d83f60432028c03700a11d1e01c87468baf11d43cc42598bae0962365c64d13d117662ec87da80a714c402943bb8caa1d42099c1330775004636580109823110460845178ca2145a34fc31d0d3d336e35a821b0fc11e2e00a878a9997355c6d94cc5853636041e746c7812a1b1a65fc095013218d2215c7b108560f1c2084cab85821a8409a441988320f144694b098d422c2263dc54d0b71096612c8308876b008c0bf83b498e724b44b2891d12c6072c49d4c6d9c162d1a62ec91d12ca0c8c46144b3879a12cc4084407880e0f4a2f8c64b0be10efe1df81ea8f3b0c743ce440b97ce102c2fd81ea984717440f547fd8c721862088c11511fd040e088810300590bd63fe82f518ad2c3e55c8233161d0f4620783d098272d1c55b823316192fee4ab886f07de25925fcc03b154128962c18a2486e71564777406580ca04bc1b94bf1801212cc1e74a83950608d45444b13851637f255ecee3157a08cc589409b813606041c74bd382922142576caed046a2bca5e6c7c7005a00240b14bcb887206125e2c4e903d5297e17f8a5e97832aec11b8b10977b04e42c38b9d973a079a5d3c92310de0b3c4b54ba196762ab411b8b00973b0c143ef4407880e0f3a5cbc4ab0b112e2631f859b05392dd63218de095d707940ed8162915f22bc4db4ab39862106254ec099046123ee47d8f1e8bb7176c2eb8cce94ff124447948fb91f62fda53ec93b0b8a2592375c4af00be1baa2d2c64d0b4927a6327864713d129de2478e7116f929d62708a491bea2f9c30485b88dd313d43744a7389ea3552538c63d0c6616e2536cf4d0d69042e085802c88172f9c2da42fd85fa102c7aa4a658c1a298624a88f389ba1402457c8af01e623ca52fc1e701ca23a22eec5dd1c95296e01e81a70abd295e51d863a94ab1254232850094a7195c3994a5189fe13f4507447988f211ac2804a4d90320b244004a01803a2802227c1f7089d27fe2b789fe949718dc17b82c4947f283c0f54a3b8c6e0bdc1604a39967a2c5c1398ad4946b0e8c1104a3183e607c44114a2f83d60e8c5078220856f0adc0f54a2b95ea354c63544b5838a12d21dfc3bf0b061202429c56f0596214a129cbcd174e2e5c5e582531711289e56e8e7b16e528961b784ba944336d40394a1d84b60c3c2ed8480943712c45f849dd93ba29fc0a58a9c942b26245e94a11886a0e7a507c5850b02120217cc01904560be43e381e6941b060420b4a0b803214342858c671ecd139e27381ea9413154414d4a058b5216bc0f54a01804604ea4ffc5091ac127f62cd8be293f3180430481ea93df27bc4f98bc50b2e2ef24f9c5950b3a2f022dbcbe70b6d27be5d28ba10b262e72129c595090e094a4f1c08f016911c625b847093bf271428049dd829a051c57549c78ca61852375c22117fa04d40f345bf83c2076c0df4071806a012c038407582921bac2df807480e301c46cb867508aa36824e2cbe706b927060af81570c8526fe0af89b182ae079a4d5c279169d2656070802c92df2af42428aba8d931f1c36448fb8c02171a478c5d5082123b613c8b7291d7319c06b40978136025c31a48e98b360982473c4e7071d2386182823091a7175420b48a58a360f02451c7770a3636ca450c181071a027a44bc2e5112b195c2dc4893955a2cdc0c98ad491232acc5b18237160d22065878ab9046e2dd2427c17f101305ec01647fd825a079a3f1c10302221eaa12bccab15ad008612b832700411f6e1db8e948fb30edc21484148dd305bc3248325084234bc3748c908f830bcc3bb47a7825e058a031c7ab0491017e031805f03cd1a6e243869a8ee7016402b83b28ea7) (q (ReplayFast.packedGroup 6 0x1a561f9896b09ea2ed454d814915ce0f1c1f38ba91702127c53c4089805604cc030886912c202240138671918607bc1be882306c2029c4a3827d9c0602f4669408992c214f419a8e6512ca31cc52a832109ea2e8c19487d918b900ae0998061066a399413e85c10ca200ac32a802701120fcc3cd885f109615bc18f89ef0656218433889890f62219c20f8d61086a143c5d7467180c23994308860109fa13fc1e58e79077d0226732886d118e0c7c07986511c8a03644ae402b811213b47228399079607145ec867107e621bc433802b100119c6436896b1ca2257213ec96310d224b4338802711860c7c07989ef065624ec126827d1cc119c64b18e0712ca31cc19087d913de0ca462e413380c20cd473281331bea0d722fcc963059e21a21aec35d10da0b2c42f435d859e34f219ac921123a0fcc42e413380c204cc732865506ba1dd42e38c4b0bfe0cd21aece6502661954155802706b917067a2896686bb10d4309861b07960f4c0718f47023a2e8400a82fa857f1ad453682631cc62722155c8fb17ee0d1c0ec8c4a82673c7c63b813301130aac1f9886b10de150404442ab92ce0a8e6ec896a826725847038965011313d45db406181123b3c6108061026636a459a413380c20224099891d123e21742dd86570b7a15e46e7865709ea0a8c188832519fa22da151c1f70f7614f42fc8423083a22dc48d8c810aba23aa099c0890b7615640998061011216ec29e86571e7a1ccc2de8d5d0ad60a8c155886b10de0c845268ef303f23732155c1f7059224bc494812506fa0d841ef42a39b6a21a2099cb3500c30224030891d10ba0fbc529891880c302240308a53015d018604485bb0ab201842dd85590a7a195c79e87330b7a35741558bfb10ca15ac434886b10be1924221833b1ade3ad443085c519ce14244314061811216ec2ae80890b7614f476786571e7a1ccc2de8bfb0af20184099886910d6217c43284f51ade3ad43458861049a2e4a099c0891d9e16ec32b87330b7a15e40308bfb1e7a04cc1f7895309ea2ce454d814915ce1af41e38b93175a2ea46bc8c931c3904ce0448ecf0cae1ccc2de857900c22fec6ec896080c329241be887d18d601841244089897a132426385c1011204cc48e87bb10ba247c0fb82a30b4e0afc1ae85030ff10afe25e84c90546247c49184f50b5a13242d388f316e10a8e3cb87bb0cae16e45f382a309fa10d477742a3923e217449184f50a26245a099c1330112170415185590b82022409982a30a7a195c25e87950b4e132432b88f3098e0afc35086710d2a3b545468b0d1d8a2dc411a8e35168d19c62d386a1099218e43cf42bf9aba2dc2151c657099212f43cb8a711b4216e431d82a3004e0cac3458a270cd63c0c06887bd0f690a8e6d08d5d16e2140426f82a310d221ac4378c9b0836107472a886685470b24496892f0a26249a099cb35011302242e084c70992195c338891d0f76217448f83ef029a24642bd88eb026616e46b6847509ba0afc4918dfb1226098427a8a9905462a52338c657099219c42ac85b90af61f143dacd7317cd19c632b80890b82132425e86710a7a169c47987b50f2b21a4435886f09ea300c3ca85c51be11ed60a687b507de1f3415f87c912a51f366ae8a908f9305343ae8bfa8f6b05344b089650ebb13d454846718cae1e5c53885b90c7615ec3e28bfb17ce0c84155886910d6375c3b1875b0e7a1d5c6988d1b1096320443342ab859224b41f789288113170426482ab0b4e16b4044891f0ab219c4491408985561564044886b055616b42d385c1099221bc338c8f31bb1022615585590ce20fbc155853d0b82132404487cd12d2254c2a78321057e24bc54381490f921f3426384c90bb6175449e8cbd12b5022615585a7099216b4479853d0b82131c04482bf0eba1f54499854f150e05243da87c98fca083a3dac7d5098e13242ed85d51282257c1898cbc8ebb13d454d814915ce0dd46ed40898b4e16b447987c517f6319c19084f501122e8c54d8ba1029238d45734671855615644b08869055616b42d385c1098e1324479896509ea2a6c0a48ae707922ec43e483c718ce2eb427188f117560ffc4ac42ab8b82132425e879714e2195c2dc863b0af61f145f382ab10ba21a443586711ae621ba338cdd70eba1d8c36b873d1a2e34c46f742ab8cae16e42bd82ab1a662472155c4c90cae16e42bd87c517ce35cc53887970cae18ec5438149028616e42bd856b0b8212f45fd867107de254c4948dd70eba1d8c36b873d055634c412688bf1d6a24da338c6570b7215ec5fd84c90f8a15dc2b5879714e218ec2e084c7097a258449689510c9213d419d84431bae1d7436b82ab1d36092c49d8bdb128e142433885c312b2391c2ee8a49188e106457345c191fe242c42d81f7152e369432b857d0b72385c2ac86570afa16e429e88ff0f6a132448885c1041e1e7e3cf85310fc917063da84c7099217042ed85d51206242418b8d229c2f0afc0574a97966a242c42d890d11fe1ed426384c9097a02bc2bd8d6d026624446fa89010cae16e4475853d1cfa205454b820f0a0636f420e8e16952f1ed426384c90bb617544818909062e093465e8149152d385e2ec89089c1f2c3411a8b469c172bd41be4dfd83ca3daa66dc3c70d050afe26482bf1a321ad4536868319b6374c28585db041d) (ReplayFast.packedGroup 6 0x111c2078c0c8dd31d7411e86e900ea304a3cacf6511791d7603a813316de2a345aa8e2915ed1c86412880110462074388ce691ec91ba61ce84248b3f21b443488011096218c64480a71ebd109603a84250dd200aa212c13300ea00ac388823d0d4210942cf82890ad91c4603a8b3500ea2a345aa8b6f19ee2bda099cf350a4200ac09984911b2e3c7c5fb87f118a612ac32a8c390b8e07646bb85d305860a7c14c80e1039104ce03a802b02661ba676a823d00e306c476a832f06620c9c61881b106222a345aa8ab715ee01c41cf80a7083623144618621119104ce01580750a423ce45468b5516e20d2401a848d0dd21a84586832f066208141ad86ed0b92199c1ba839b072a2d7c5b68b65009a17dc0458d8516d219641fe80cf10a20f0439483d51a4e04cc33b8af68dd32d542468a8d047a2bdc1ba8b5f0da336c466b86b28d43383c5b84695814e2ada344c8691002212c43787dd10c519c600e818500bd152e53887971df637442a545f98e420fe22fac6571eae0d1a2e0cabf1a022c522d6c2351601169e244848d176903ee06980fa8ab7124c2d385ad0ab623ca2cfca2b06f915fe24984ca8adb0e6c1e9454b8cae34722a2c20b14e91096033837d0eda12e435a887c85030a0459d43df83c209221d3c23316010e3e69f826486bb3b9c43e43358662325215fcba1054730c41cf42819e762caa099c3e71e060f1400e8dd1071e0e7a092c9eb07e22782044c54b08b2151203ac02b024a0a042e0865100ea02241518565086a0cd409942a3824a022403a82810b82194443784f5026704cc38787591ab2218a044c075050204942e0802b07e60a8c73285650ca202247b78e450e1e231c3fb895c85470a041f98075024a1704328896b09ea022438787591ab2252a03ac1250502399401582a310da0afc2cb80750aca10d47b78e451096219c20f8b7680eb21b42cb85c11cca3c7c437807510de3cd479c8493099630bc2568c4b07ca353c0ef83a907860f1c43388ad0dd2212a03ac4f50ca22a7c7b78e45179e212c43381f3194a0c9403a85f4857f0a8c09282811cca00ac1ae8565086a3dbc722884b057e219a1aec12505460a042e08f1f1bb221ba151c12505021704732802b07e60a8c0a6835d0aca10d47b78e45118e257420f8a8e86bb3c7c3ae896a85470a041f981250b82399401582a30aca10d47b78e45118e257415fc41f166d0a8e78f82a285030a044b0886900560afc2b28f6f0ce10afe1408961024a258c326896509ea0df44118361128e0aae6ac866d1c050a06434812512c6399401582810aca0afc2cb82cd029a052c54083310caa24b41558683078a186a15fc12510d2399401582810aca10d415f833589da0cc430d42bf850215947b788c307aa2cec5fb84af095a208c053839d158238f4563428192c2258c78f896509ea2cec2cb82cd029a27744968cdb153d067627a8649198d04960158dc3097a00ac092819d050221ac431862d014e3d74425428180560fbc140810b12a50a061f7802b024a042c4a185611ede18b405388be833b006426384c912c2251c28480bd0cae3bd44618d1112ca3adc198855b17d2271427e8614824b208c40083ef103e042e2bd85611129018608d810a805700ac030885a819310746b2857f0e6a07343928c9080c301840158981121e242c027c3f3166900ae030802b0502362c0278921123a21746c481f70192067429e8425123215b4092881707be37fc2cf419d804e22dc32a8d890f7606741888319068e24540eb85d3139230d41208a5103d5067601388b7123a2d1c32a8921086a2db45ea841f1236365c3d840c99b162e9c27a833509ea24845ea8f1f16e1013e03082810bf20d74015804f10da0e9c013884b063e03242128865057e09ac5a38b210656183c0ce8860884b19542c38d190d6a29b46e985d3048a07aa15fc2bf15b906760ce842510cd0afe42583c70aa60f2415f8a8d16d22db45aa8b21083e00d46ee42bf81c2290c7318415180e2eea064c02706ba0afc47680c8857f009c42581f30d6a1a0c15f8862819303245b943a7974e13d42a08b73066b29545b8404f80c20a042fc802b059e0cd401388c7063e03cc1d38b4715ba0cac307860d078e290c5b68b7116d22d54590841f09e6013a1d3c2cf004e231c07981f706ba2dcc06486b50d06252c15fc53b0a120afc2768eb8819309b432a8da115ba2c8419580c8866b17e40fb82cf174e36cc78f80890e1e3a02140c02b166903266ef866b0a4221d42cd402b80c2399419a802b06ba17e46938d090b820d84140886d10c620042ce8b568057018419a8e650056349c68483611cca1ad412580c90b821944140886310ce200428481f9017a0e9c20e841f10de009c42542818ca207dc1f9894b12ba209c28480bd074e107420f896b004e231a064c96310d225844a385090c9a208c7348e03017a1c4438b870f0da21a243ac877d0192356428c81490472164c140413386fa20041b08e0310c502261be882706c2380c4a5402b805604cc03083351cca02242e08695004e154c2b186a110960c7c3cd837d10020dbc6518481083e371a350c0610b8204cc19a8e6507e6231c18f80f30fa219441be836f01b212042ec895c8d2b018404485c1005604cc19a8e6514aa1a54436886f10be0c8427a81cb174621841948e6d1095))))) (q (q (q (ReplayFast.packedGroup 6 0x2bca3fccea707a501a6034802c8fef3d4446347f18c4e32723efc80d104e39b440b474f8e9e0c547544213842627aa3eec96b12c6108c46347d983ee053a3bac775077d168e32785a282ff05fc3f3479b85620acc3cd87df03cd1f565a58b470b262d3a3e6c6bd038a0f323e4c8b30846215a3e2ce0718b91f0e4378867083a21a23dec6cb0c9619444f647bb8c663cda33ccd3f0391087e00c81c317be2f7408b8d67043e19e21d6c63107591ed61918b4e8f3f171c5fb479d8a7235223cdc1e7060636723bac63914491ab631886ac8ebb05e420943df8032096418387e507bd1c7e5f1826102520582138ca9304e22a12362c75d0fb60d6437b867f0d8a2abc34b87748d8b1d743ed83590dee19fc362826f0e3e065459147759afa02b40438b908d8b2b6c3628aa08ebb2fe43ed471f84de1f6c555871f15fd1b163628ade8e9f23dc18b88dc8e630f3c0e282568e3f341c6be46e9968e2dcc1388b208dcf26e446b831d13311ab631b863d077d1a7e5a388d116d91a5e5a48ad703262aba344cf6711d2095a322c09911c10c0627483010e62072230ec1f91a5501a63e38068812b02543a74611816602c43e345f58c86342a2f2c0e10cc116b6496891d059221a22ccc1bf073606ea2c3cbb3176e17b45d84065860201922adca831521144e40c8829104e2004411864703ee144a2a5c823101a20a43ce881a8a27053c289436b8d5a0daa2a2cbc51c01144e38288168857231c16688b887bb22f4192894c876b076c61581bc837323fc0dc892286bb230c1928964802f04240d0801700590bee18c89cc84470c9418d88de842710844f241b9864a22da099c42312e104ae59d85ad1655044645388b107da22ca085c5530ac6120204ec01f0ce1019627485de805734fc1304009813a00ac0ff865502ce04ac03281110c021834308801917c200242a281650fce3454085409d805607fc0b3812b17c202740324111805607fc0b3812b00ca30e45f0809d80120d72032c02b1986002403285bb0ab200ac00480651d9e151460b874d1842195c0ff861d049205940888c0080cb0194015854500121d345f081ff02ce04ac04e410b879621d40ee40d998ea21f204ec76d10ea0922032c02b03fe059c08f8be10e9a01942a28165182e0274485890f1202241c1f6856f0c9e22d418880f1102a322406c873912121c7c1ee83a902160cac2e88ab2821707fc088409d8056042c0ff81670256047c5f0874d00ca00242a28165068207fc04e8963118e259c4988e09104e252c0f980a7194a0cec05e896b19d20cac0b6893e813b027409381b90f85049e5ea8b348223045408982f9066d0276105831101e2045408987e708f60be404e83370222049c4b0892d128e24ec4ac864d13fd049e1f68132822317442154065822200ac0b280f1182e07fc3a68be1068e30e40b386450c5e0c3409380090056019435041279216243c4868905116a24044888903087e14240f9856f08461a5c62f406582ca045423d8d4718ea01941be4111844600ac0b280f1182e07fc3a68be1068e30e4322862f0222242c487890d120a22d44808907122210fc28481f3067615bc1f684230d3e34c475c8dc112061ce439a830b0dae1d1412586bd0bca27cc0934111805607fc0b3812b17c21d3400c810b02ca06c408a87e708f6027411587c31a8d042e2a2810b02c9002608880090056151400c81ff0e9a059c0958f031ed6092453884a918cd06e6105809d0fcd04ce4a988bf0a26253a088c02b03fe059c004823d0cae082c1da81648217082c02080910f8e0eca03ac115021e042c3f34071921e240416588fe801301c4744802b03fe18cc1a386390012059c095874d1e6a14840b28115021e1f9c653810a80e30024015874d03fe059c0958f030a8a0922004c241005607fc0b28167025615142cc874d1e0614845f08b970266002425e807500e2242c48788151202241c0fc86e705960442038c07103620d040f582fb013a0e7c0dc821280eb07fc0998f350a42045408780750fce098423d821317b515160ed8c8c8a2b0dc4034447b88f62462289c65101b110965858ab5046e2daa207c37500d10ed626384c90256079447587e70a1608be1178248842708ac04e8a11066d04ce79c84910a02365c61c410b876a0cda03acc770eea195450e8c38805701d4015810b1216243440a8ef30e6a1c3c1be83611c062412085c075005612f4485885b03ee24345eb873b0ebe2f942848904805704cc03a802b021602ba099c075148d03462e3848080eb04cc0158dc301a200ac1098209026601d42ad8a7113be08f41ce84bd09da304c19784fd156e1a2419387211322029c46185131179084e0158075026603441ce855b14e21e5c24884bd09da084c1888545065e195c19883270b7218ec2bd8991156e33140788a8d0492286c5c5840f0a2a029c3b188c30e7a3bca207cb551d7e3c6a109c55b14e200642fa84e113bd0346068823d00ea3b5401580d1026615842a540d1805601d4038802b00ea04cc59a840f151a2d545b88af70096123401a835b0dda1bdc5f9867b00e61ca4109828901a1103e5aa8a8d16e21a8401a848d15ee0d6c02586f70cf601cc77d8c450e510f9e50782c282671d741228243005608f421281330dd20cc419f8341064e019c3b6835d07ce161c35a81eb11e6) (q (ReplayFast.packedGroup 6 0x101a3d6c6370c5e35da3bac7c70fce058a3b3c33d1d15198e243866284b3096424045398a721c7a38ec23915751b165e08b788cc7164c2a145cd919a21c22d7c41f12b5143e2878e5c8b532444211890a8843108421189588b130694645431386260c844a04585920622d2289c23f05f10bee38e82b31e39088e11182fb11f912d6484890b083a24421f0c8cf131e0c744bc41f59a4e12d20bfc3570de61bbc3b482d502fe2dec6ba8b2482ff131422e849f0a8e2bf2077c019005a03bc05a402f805e00640bf85ab0b6629fc5f485b30b6207d20bfc17f07c200bc2d485af092a006426e87ac87c300bc0bf85a90b5e29820bfc02f05ca00bc0bf8653189207d61cc833d0c2d05fe1cc83931dce27a40bf802f189207d432b8ef683eb1fe41e98861196617bc335887c82ff0b84017414f92060c84464402f867a0d0c1a2802f029e12543b385fb03ea0b6416f83e102ba0df4258817e87c317ec305849507c205fe2a9817e87c3006463084b1073a0e4c1be81c30f9a01e403d8a0d101212cc11f83e10d8a304c3ef869711650f8623d81c318261a7c46541f5805e053c2fd8345003207d417383e109fa042a1f0c5850cc507d60178565029d05fe00c84fd0901053e0178345067a0064064839909fe1eec1d6861709ce17343eb8c6110c100be1a2833d09da3b9c1ce8f1f13d20e640bf84951a6e292447982d705be0a4c7568589005e0f341ea83b707c2053c289889503ea35c442887dd1dba38f41f980a706ba2b220bfc39d067a03246b5815d19c23c7c19e80c906860b6416f8d6b02ba0df44f4839907260e7427680190eea146c3fc83cb02261eac1e080dd06e205fa3bac7750f6a24dc3fb87df12e91ed63da88fe8ecf1d9c78f47df863e0c4c45d43ef935e0fbc4dc47c586920d2c5e347118e2224823cac43f088611144e7477590521f7c41147218a9a2f9c331471190720fb441a46eb997e1f9a338cd57060e07840ee462d83b607943f181628bab2f9c2de84c711d509de59b8b4904ee2dda077cbfd01dd113e3248cba82f70b3c2274029805205ea2c1c58311a1167e1948cd8845f02fc117436386562722106c20d13290d3e1a78362802300ec008450784121baa108c273042110662ea8418818b075c062450586963aba234c2c714290f7628285070d55032600c839907a611a408d87f90ce209040648345079614cc7b7819b047a138416b84ed07ba13fc1d683bb09ce12041e0836f07aa1dd425e859f029e225476e881f0632065c49a893b127a18b440d46cb92ba107c4b1414f916a053c487459f8e2207d6390859f10ae07d4053879487bb0e641e98469023619c40648f6f03360b5c27687c512e2144c3658b4906ba0f740fc87bd08a202f439d86850ebe11dc6ac80a711891f1647d89708ce30e643fc83d308d2046c3d58f6f01920b5c1a187c5075a1eec1dd84e7049219c4628876c8f8b0e74064839908d23dbc16b87c510be253c365ce650a261f7472286cb10a20fcc73488c3128e25844b280a71975217e7b789708f8b304c4b8446987321fe41e583d301920d0c1a282e708d209042998393073a1f1448c8865114a27423e2ccd9038205d44e8446981920b9c1cc87f9068a006423484ff1262185c60587d688d30e6406483d3073a1fe400c834307960b9c42f85ef10f619ac2768ee71e3e21f472287c508d21ed648888b50f6a243a43dc4ed18261c423e2c94f042621441f987c51c1921c64c789850842233a42fc11718562f7c66c89290eee327a064c00910be0a7c01f807d00ba1dcc02c8c51053231043c5806b073213b400c83cb1ede0ea443889d100420eec78f83930a3623bc064887b166e2cac3e1821307e60d7243dc51311ee10ac4bb87bd12d2331c4ad40c99c7221ec7a180c891df2cd447d8e3890e31eac124863d058639d4665894290bf0024620878b073200641e983cb105a245401f80271b8a1dcc02e89e90c62080442f4865847e09045de89d0905b21941e940c9931a264c416898703f20322415c51b0ba234544e84469905611a44384213842623d447e841d11dd11a643d892712da11a44b94977814e3294678894c829f2404485885b1462053a4b8c9010a26242c45a890f10b607c40a7c64f029d23ee47d87210b3e07d44b8879512eb029c557479591861e5446249718d960f741ae8f65029e2644010892e8e23243442d890b0e2224124a7cb0f169110ae215884a9287099403187bb13d1240e191831f12210c5618a8902926f248c40b891f123a329445b49318f760eec32a866092532ff40e0492792ee232c2118972923300545224915822e042401649139bd63a3a3dac5410f69084e1098423083e279a3bac4fd0f7619543ba48fb90da252c4b3871112c51e760708e3b0f3a09721d3c3a7165523de4b1892d059a21a2180c30103d5097e45b88ff06322452074c26104be03a461a487190e225d44b9871112d923b62ca869a91c3238447689ab15ad23b613b827515c923865958b3d04f62b5246fc07b11bb01e401648d79a7e0972468c36f07c922ce46188c707da22fa453ccff19c906be0d781a3087922565b08e3d15f121d6075802c90cf127c21348659a260f2a430c3cb0ff20f0242fce75078103e634880f890af2b0c71e8acc802f06b400b453984ba14e4186430b8bb60c2a40fcb411c7a) (ReplayFast.packedGroup 6 0x10162478e190f121bbc22e84048df31be46c346e3876e1d72370ce450f2918ee22284431b25174e2ce8ba08b6705dc19481be8977017c51a43ff89ea3272180ccd10976137217dca3f11d10b8e550823715a10b765988b3307fe2cda159c31f056303cc56b42859c020a8a074c0e918b5037e60080df056207fc32b812d18ca0b7431c828519f10ac632b8c19048a18ea142ca570bc9037e09681ff05c5019607082850566037c2d98241047a0c041b685e500ca0ac452540658b660a141b685e50ba60a1407082b313fa179417d806481bf0a141a180df047e026206fc52117c500561188a9d002a008c05f80de8d5f02545e6401b825a006a22fc57b1a7109ee13d85eb08bd179e0708041050a037a2f1c48d1b221caa13acabf169e08e45be426984d209d456945bd918a029c486412784a6049a207c37b081d133e2448d0485d723946cd42ad8b8e16f2113cae3046a2b42108c8d116b507be3dc86af044d062601d83490a46034c3b58c1d14ba31f42f385e30dda1bcc0f781890d861da43a988711aea048c664856f0dc61b9437086d703aa1dbc1568081099e0842113c23505d6022c113468d84721a32475cdd5073d239e3de84508d1b17ac2458bfe88bf1dac22f868c91bb0fc40f1476b891615243b58c1c91af248c27a88fe91a32c1411a8b3e8f6b15643da48cf886a1a22466c36f06f91f1670284f50c92323a29aca7b0a6a2a4230fc32f1d5518661a280088b43187c2d044dd89021f5c26e86188d770a2c6e94025804a1aea17ac1ff05e903160f080c4856718f4159468986563cfa1a6c34d0f8908be285822e86cb099c344421f9d5a087a1a7c365069d1cc61338730802f010400b48cb8bf6239a415c42f10550c2e00c830a917f006463441cf839e352a450c54d17ed225e55d8b1104662d2a241c32f09051d96065876517c921d62ae84c90b75215e24a8500909300dc7988191001e03da423c29b185a360232ec36d00110136026865d1af521160e188b4905b21bc49982cd12d518ce01f807d0ee600fc3c58c4118a20f24319859f105a08c2319cdc50c66018a416c02719fa3ab423245878b0e2e945cf85e91745116e01c845a902718cc31e8a7e8c2307ec30881628fff0b941d0454f83f600640df81c31836023c0b9803d11b90e862a781fb19f200640b181651d9e16ec610807b0f8e195c2de83a10af208bc633454f803207ec3ff85b102c6059403d87c7098e33e472984c90a9e1aea3ffc7ff1026131c26481fb19f2325c416801903f601e403d8bcd112e15dc35d482d803201ec03c8bfd03f626c2409c2e515d51ffe17281648c2300643088da2894f006425387fe8fe705dc3ce83068fcb0cf4004402b8b3600aa205cecf08151e6e110846f071d1bae77d891e8d7712043f2822e856718c415988e8820f0ccc21c865503fa04642b28d5f020e215a34fc65705b61fca34ecc211d9e347233ec6ad07c907a613580d303d10c76163800882bf023431a40ef80b6082401e8df31b72055c0af80ad01de21d40f34101820237aa056c9c10f15021604286bb0cfa1adc61380ad063a3cba283c15b02aa17d2235c05f1e05119e00c88a08893090c28340d18c0a17f431f80d0887b07840b9847284ef174c72c417f97f21b6a060c0c1122901d60178074823b304c224407589fe125424885bb087a0e7423584ed07320e4c03a8009023a2484416807900f607fc0bf834704ee18bc506821282ff248418883370a36084c55c817f116a204c47c88fd0eaa23d20bfc17f108e2124712884482ff07c40538987131a35544c9411d892a12442dd800908d6099c3d180c918821e2c193833f07a6314414484a7030a391408e417d83e2029c34e411d8b7605fa03ac00902fa125424885bb08ce11ac21e839900ea0324620878b067e0f4c01f811d094e0f2c1db8483864e061203ac12f00120ddc03c872d1a4e18c431b81ff02c60d1c375807482fb120c1c98399073a12542358467001201ec03c83d30ff21bac43087ab02f905fe732817e8907124424a85bb1cca049a129cf430b3a165c5bd417f89062cd41298bd502fd10f60178495073a0e64004859f08d60f4c0fe810d003a015c02d843d13a2068c12486331b89043601f807d02a60432015c79b005511260e1869f116906ee0ef81fd067a11242af81ba8893077c0fe8448839f1cec0e78ca0917710dc0e048b382320b9a452c8a50ca2399a452c9610c9a258a450cbe9138d089e2698226912b194c6a084fd18f505f6450817d00591ff631987fc88432254461896512a20edc2104895912a108c20f8957076e257a44ac8bf11920edc099487b97d6031a438c2731c55219621a83ba90bf10ec0e1485795d20a723ecc64f0fb1207e480890f10b61f64485481b970e38a45dc43bf8c12180427e83be855f0abc015409985620262404ce6f0272026604c81e68f5f1ebc77388d280cb166c03281ea8fef375418347df8c6618e430a462585e6235a2d0c6250b411b2e36588c68b4b31542d246c1810e34d218ac4d30d1905a653b816884bf097c3ef8315116914d611c8a8885ff00643eb8cec856f091415b409981320bfc6d68d9c85eb0b6462b8cb50c6214d417a834684b30bfc46b403180620962346c48b09f61b0434647e384f236323eecae11695053e0a781b88f6b37e44e344078b62))) (q (ReplayFast.packedGroup 6 0xeb632a836319ea18520e1c7030fc906260c48655066610441d687bb1eb216fc3708248831319541998cd10ffa070c2df81890491040605886c903f6068408084a685d7122417540319dce2924018449d98ae16046ef447d89ca13a41b6447584da2aaa160c63714760b0414485e488db05540ad81e6885f181c2528a8a8207025c08143f58ca635040f543a7956200dc56c4317893a133a17fc57d1611083e014820b050100a655683a7174200a4596834905fe2ab45808b3707262cc426c820f16660f1c59e848f1e2e1bb43338d8507fa0c5c1fa846f08fa27a444a8bf687eb0f1c58082051b6e0fd458b85230d5612645fb83411a190fd6144837503e90c5e59a8b3116023c5c37686671b0a0ff43798769091e00e459c8127062e36dc1ea83f5083a150c044852304ce2c5c004837703e90c5e28e866313d1083e2fb86670dda1efa014cba105fe0c5c3d684951bc618341c984db041e224c5968ad5162e034c3208267079a18343d68e5500510c5e17f83d28053378c23a8c1508da183424a8341067e23cc2bd83c1005234b419b42ff87322e82177c01103c5083e1458b130f9a083c79e40438166010a13bc5c5049a0c5c177420981e2106c0c98844813b2b5c595826b163101265a5871d16f1011e023804906d1017e02f80ff0caa006424884fd086a02742638be90e420bfa04ec2770191017e27f801f003213f407f865500be1fb461c81db0416092202fc0190b6e032200fc2090caa091400f837b00b613f427f8717145e18040178cef01fe032200fc05f09fa007a02fc4b91905007e122823d0412195427f871709021f5c2cd8a2f003a007c04e833d0686185c62d842f00bd027632a82450a661c5c01384350776185c19f809d0726369a38bc63f00dd10be2178bca8c5717ec31547098cba3ce2383c0970fcd1bf60968e2c8df307fc2a28aeb1aa11b8e03c807b109d1b8611f809513a209045ce41d383a61c5a35ec37b00111ab613382e68d4f04bc66a46a3981e171a33ec6530f610b8e1718ae285ef07ac17b86608007099c00188e088a71ef422944b18b8e12c41be46699bd6066c03143b583c20ed231dc1f90ec918ae30181ea8c470bcc51c45b383fa16ca305c0c906c5181e01c803514f5181629182731d8106f666881bd075917f62fe860503d5157620880c888170fb4779415f807e38d46f081a702bd0f9e46288bd101a230c1dfc1f91ec90bee4108909128a256c4af8f631181082e12084e1041601d42808393073220ac32a82fb0c1a0efa17dc4e100ea140432a8009048208f4105837b187203fc20581d703b231043c583e7019208c43d68c3b05f61af43fd43bf877e143a2a2c1ff025a37b2295c96b12660b2c491452990f63222287c3cb0a662182250c0cf107d11660ac86ae883310646db44578482198411f8d3e88ab0a040958445812234ea221caed15f51106145860f06563a9220ac333082910fe15d84b70442007c0e44415887214c40fe8655068e1a241438cdf04c5104e5f58ef2882317ec30181bd03d60fde00c87ec837b182c306839d003214ac2fd81bd038629442ac810f092a13f43568b97005e18cc1be4227844e2b5a1d8c15502a6002213bc5fb0c061e7a0c4c2770a8900060008188875f0004287438580021e421c1c00119cd0dbe0008f4086d30004674436780021a9a0eac00103a908ee000866883a70004351414980021d2206dc0010e89033e30385ff03d501861068caa8057017c11040178bb21ab2001c02b04ad00065168a1f000600ec0008443087e05241fb87230de61b6c2468061073a28da000c9f106ee0004511400b83fe347a001c003143d001600c801680073c3c3118a030006000451983751445000e000800306ee288a001c9f10912110c21f80350db61bb437987190e460fdc0a6862b0882110c5148a190762036c0678a1314861be40294001800a28a4000862b078e280a000c00300021b8451940018002000e1b7870704760eba000c061072a074c00085c90dda002c37e8709088a110400184570705002e7118a6e800301841ca84450882110c31d836906ce002c00084550db61bb4333838506f627da1b7c061073a0e545348f0b14c500161b7871b047600141d7cd870dc6299a1b7c0051e12036c503862b07921cac5274005888a1104221841107620ebc002836e88231114221871b094208ec379836706d211546f4436f801a11646ca8368837b125430184fd09621202030c1bd00c227ec222843f11c6029c42041bd888a10fc4bd406186de110421f844513a605e4030839103790dbe220843f088a274c0bc879508623c82030cf0f00c218ac1e483c70822104c31b81df1a721e52030c529072618ac1e387950d061114220843f137a274c3fa84150bb2270c1b780610cf90dbe31584930ab9018621f84450a5218ac1e387950882274c20a89c3071a17643fa8683137a0dc41b7806118ce042c3a9455d8c56111421f84970aba158c3a9c9a313ae072c4ec46f98c561104221843f07921be2395c62b14861af42208443087e1be61e384150d06276a0dec1fd03791b8e31d837b13e914a61e4862a81b714a406d8d9e8dc31be4710462b888a110421f86e113a5188e1db879483a713b431584450882074c311843f07260e644e989d50f2a21044bd878f0dc6238a331c5e10cc5) (q (ReplayFast.packedGroup 6 0x16cc49781cb127905f608783a0815f2434058896912c220940be8199118a10dc0f7819f02d625240fe80af00d600240ea80051b95075621b839f0b3e30c4718419f904a25840588969121a0664462819f12923bec48f843703f20064057806b0efe002443582db125e0cec091836903aa0284372859f04ee24f2057c1fd12c202c44b4864b104a07e400c877d11561a1439d8d6512b632040bc80af198225fc76c419f904a02f44a441998846067a0bec90d016225a4412896103f213b40be819912b635540f7c96906421baa0ccc17d01623204280802f10e905f64b080b112d2209446285bd1a862522058c01902fa156432980b10e1600bc44a417d833221ac61b819910d6119c46288a501822584412891f03fe10d41b381ef127a05b4234890d067a00240358949115605f41f680f10f4e254a234c93d123e0d9c07f81ad05b2301430d892f1afe174412685af172907be19581ef01fd119e08784390666153a1b3c31f1219066621a819913160cc40d68eba833310d40cc8367005e0cc475d436792c2013e02780c08333006409e8367104a16f448688c512c203041f9891f063e2cd44b08019027a0d9c46280c10d9a0fcc452882503f207bc49e816d03322fbc6b14367886a07f432a8107004e0ccc173802f03de337c3fe84a5180a19842b185cf0fae0a1460540cb81961a141b343a58a1219441d2444989d21912201c1b11c021a82066c07b00f200643e380cd02c5096e004807b0892002403c807b01be006464b825b14e211a212dc4c70012037c00c825b0c5a2b2c2a8425b88061324263800901be325c00c825b004608bc0128e7d0a9a14b40ff8c0103860cda12dc403098e002406f8c9700f201ec00c802d08ce333c2a6825b066e3002233c4671ed5112600480df0cae01e422480191d9e11a603182490046119e0ed87748893325c34e4403821e1ffa1c0c0190d5e09220d7c03f00fa06bc335437398fe1bdc33f81911e62003c63e434f83021a9a189c469061716ec060426d886e09ae2d980050b3d0806035852883df10d40178688836f10dc2d941b5947209b413541ad805e017a067c0190fda033a0d0c2cf018105be19e816783fa05e41008005037d04d60b3816300f21c1a084c5db0cb902c621a8df906e502be32b82e508e9028e2148435121222d448589110c96170c3a888b51222205448580a31a862412051c41b121607cc32584510e6a1c94758873b0ebe1c3c40a80af120e1ecc05280a3121a24147018d59070213c41a740af9216106c0f9864b08a21cd43928eb107521cec3af870f02de170c20187b30f6e24141c088150d062404486833b1c0630446ac8d21094615c42b784f10e8501962ac8653087616d46a08c4c800b06b40d0810f0abe01941be80b1000901960588019008204242d5806506ea39d2032c0af021216c403281b5036e068408c83cb026a1ba41ca88a2826b16c400c802f0992131c233839511a61b745b640af803202c408480410b5601941ba8e75021e02ba084c0b1003206840d6804103de04d40f3810900821eaa0f7c10f116501960588041073a0e540d681a1021e157c0da8019036e07bc032823f09b2079a032c47d1c0206d40d08065061507be00c855b042200d41ac84490de61da41ba84db0b1616c42d582e10866133c26484c702d2119c73a87f311a6218428e83130a8e2ca40f78b4e8627110c2ad86d106262d020f7cb7d162a07bc5b344db89b630ac0f344db821e136609a88b2899f10cc032879c857b0af465a449d893a0b0a234c98908d22cd20d9c1b30202296c00444018c9e10047838c550b4112e67a787f684130284104443f8c6210fa09bc1370a290ab62bc82ac8377077c0dd44a780321ed21d3cbf9074d10562ac867c86cb104420a425983c20962062c04101890d2e39f8364809b0d2c0264085846a02121d7c511075d10f652f867881a3124c06841bb82ea10f2086c0190219055e0ab81ba88eb21d42ea425983ae096217bc62311c10aee47482bb05ed09b6136827915a509ae5728b2904d628e2236ced1154622d21edc38f05390eae7188ba0861f0cf45568475157d070e00c86e300f6144c18741bd889e218a060c9630182259a0cfc61d1a6207340cf8736818306f44b580c1118e0c9448741bd921e06f44b380c1118e070c20d86cb0a360dfc4a588270633029c3c2821d993233ca0e1c1bd12ce0304463882719460c4418f8921186e159430541bd927e209c4a589670182231c48780a70caa10d40de86cb0ba2329c0b6833903e61f4405e8cf119e60da427686810d0a3014309870f0e761fb47018ef3019e0f6c00b8954837b0304463890f0632259c651882683131b8c60b40c192ce070c4b58333087606f401386550ca207f448787d1075605d40bb818910be087455484ff0822185c06087d6843b090411885cf03d5062621d81bd0fa202cc0d08bfd0312091410e81eb0fae13fc2b18ebc87571f440e081bf016602c461580f1058e1f440f3846d0daa21b43cc89548387243c27a882703f2070c1d58e57121e05dc25343ab83f20eac48744a7927e05e418d8d5512b9070e41381f9121e070c1d5c0a1089e252a0e1c82703f2243c0e183ff0a12252a0e1c1fd083610744ae8179040233040e14325864a07cc21184f507fe189c642434f87560d3a252c55d1d79) (ReplayFast.packedGroup 6 0xf32196c3491886307217dc3af0e6a32b2162c78d0011073e0e78e3e841312145a640e3984a0cb41b2861a810f205448283bf12150136043804c801b1a5c56b802f167e003410483d301c6215a006cb2b028e2d2c2448dbf001a1992104cad7155e2d2403582c504120bce017800884132aa410442c589c213ac1cf42b1807e1dcc03e810f02a605642fa429992fa0fcc43942738b4e31fa137c2f308ad09a601f845884670d1416f82d911d1084e14981ee834700fc060807d1d9e195c34e815902a6096c11f838082b705e422f897f03b2330208bc0a106a5038e00c85fb0c06171c450409d907a20e420e8836811302741348ad504de2c5a016c02d164a02241bd8a84811300b4592849101121404772881300d61c22044c02d164a026c59485e1003200b4592802f162e2c6c24784fd073a2aac78b86f30ed202242cb8b20811312440178543011214745ed815b090100b658d839d091200bc01684ff09fa178458b8aab01c6182430686011652165478b86f30dde1da416a85430a3a045c0cbc0190901045e1d188ed15dd038e555802f005a10d459184ff09fa2c5c58c819701c6104445a82330589038e00c84bd16520a645ed8cef1b1900b658d802d07322c8a016c273165212f40178b1705620e4c20d8273165200bc58b8487073a2aac01c86db0dde0b544768aef0dee19fc376866708f2165425e8b1d05f62c7c071835d15fe361437d83fd163216ec10980670346045c01683b5013d0d76017820a85f709cc1ce8b1d1652121c55580390db61bb4333802f0bee0b161058afe85632b4c14d85bb0fc509ce24a802f162e0e641c9839d16362c8c58e8aab091200e44f486db14921bb43798aff0cce1c8c6c285f707fa2c7c1e38ad303262c842ce814b07f233746df42478fe217c210fc90b09ea2592092c3fd1d3e04cc20f88c8822304446ad812483770fbc44740ad815a34ea0cac33d0025056e25584a913f23b9a0a6c28f03dd04c667e8c010f190006139800082131e143898c0881d7043c31940e79efa2cea06bc29f05360c9c6c040158ca60ac2009c6bd0b56005404d865700320f3c009847d04822af2009c0d7002a026c1e983cf05b60b84398802f180200641a1846b06ea03ac00981e7048e101c21b8deb0261004e00c83cf01d60f4c0738a010276004c21b80b5026103ae1dc80771bfa333a06bc09b002a0b6c1708731005e0f4c1e781c501ae03ac2048109086e06140478131955223fa084c47d1539035e00c88bf0bb609041b640158d7a035c1cd80d701360f143e582e101ae0dec017801901462aa423e80150482042206bcc0101ae0b8404d87f901ba00bc2d58657073e138c09881fd02ce3baa098c65701ae16ac60082e101361fe406e802f073e138c1e5801912322af466783bd1c2103760028e8e81af132432b834703ae026c00c8d0d0f2e29c42dc80d70796143c2e3857707161062068ced31daa05345d040af8e9e1b9a04dc37b0012010e02182df0b62124c74485b118ee026c2d880191e72034204dc5b1026231dc0218493099631842558e891e72314c00c802f06f602bc0aa8105022603740f0840f08e6026c047839e81bb044c082815b08ce1eac06e40af996e07fc057413185be010a057c4e70965010e057829304ce04c419e802f0086379c5a3839b16e22d5455b8add091a0dca021c5b10926132c0dd8345015e12b42558f391d120a4c1438131067a010c01782c7097a087c78e8d4f050a1a845a38b6d116a0f843de8194843f0f341a186a3043e0f542108b6c852317345b6421f879a12cc11f8670837715940574131815e0b5c2d8857f067a02bc79c8f2b02620a4c1438043005e0b1c24984bd06860f7c78e84b90aca14f40dd839b047e0f3425983a907aa108476e80c1009e22945a482fb103e10041ae41bb873e0f0c2c18e64826316c479c80af0b62399400c84930aaa120425684ab0aca353c1a286a2815f16c463b833d0032010c2d8802f092610d42a986550ffa3344602868909ba139c75284ad095e0b9c1628d2703b2079409884b312323a3c4654043815e010c2d8843918ed02be19e85b10926132c0fe80430b6212bc17380af19be374c6b3821f000a3d62021c2930b62124c1bd804305220e6c26581bb11590a4614882931d1507ce2848b510f0506560f981950846264c43f84f713050d9e16b83da8553093415486ce856329c42dc879707ea313213bc56f059a168a100c689065600bc61c41ef800a141c48941d586460ac20e5c25f168d06e60588b48833f0b3c59a4165807a3494675414f817a142431d40b18372053c2c240af83fa16cc0028c32809f258441280b112d2013c0cc890c809f067c46280af0182258419781cb10d6013c16b87d9125d013e0b28961039621ac057804e8397059446281fd033e046405780c112c20b7c3d3895307da2cd20b2c19f118a0cbc0e581fd023202bc0608961104a0b1c0ea886b0f4e254c1f6820102c907560cf88c5065e072c08c890d015e0304058896912c220941f982cd125e008449e831b15ae051c29441cb833e23140508eaa833f231405780c1123e067c16782cb10d624bc0878544833f24340588969123e0c8405780c10a82258441281f9033e21ac1f9817b083a256c4298e15125e34244a9419f816225a448f88c5015e030408784370a8a)))) (q (q (ReplayFast.packedGroup 6 0x7d417f81108327003459d40b7801a2cec596848d001a0d5c376866700f2064c05b815902a600fc200813507920f1c03f8b3105ba34d20c9c15902a6043c22a8b7503262e8205bc273165a12341ab86f10d6e01e405b8411166109ce596848d06ae1bcc3b48b3d166a17ac595827306f616ec12989211aea0a2458b4273967a17a459b8b2d091a0d5c3798723027a2cd42a0830b06f22cbc61483c5166509a6326814f0b3a22aa02fc1fd06660e5c1c8805f0b9e0e5477540c984d226ea011c023019237aa134c83d13721f3c4d3418f831e029c1344271886e0f32134c85909ea21520c7c80b09ea201a0c5c88d109a222c4418ef91111011e1ad86f70cf603cc0c7818b1c92011c03942638a120daa112c0b9044908e659f8b5d0bd62d6a11acdab1601088e1388a88840b2e241b341b3882e0922080cb41160e08d45b14091851e037202cc0c11222191c40f403980722ab202bc009007a02443c58057036634ea02bc00901220e6c15f805700b231043c58d3b076607f46e2855f0c6205e43968810812304041cd839500120ddc35e8d3b001a2cb4004807f00460244047808d0c6a2b5413986ed0cce2cec59c8b2f16622c045c78d35040a14141fe82dd03fe147426a83c08443016c2088c50832708fc1344037832600dc293421d84ce0cda08bc5c50cbd0426084837f022e0e7a10dc3611a1d082e6dd8bd70c5216920d2c21d1c05062609682bc820302cc080411d8b261a6a012c62f0049046e00285e681c7043c30840c9821e0f6a057c10f0a0d022e31e843e810f003475e4075801a129a037c10f0349017e0068f68805f0034393402d805a2c9a014c00d01c500062458000804b18e4160401f847209ea006c02500be01d442b85d9092a2924017801f010e099c1cc839d005201bc1508d270d6a354c1bb828d005e0e9c006846d06b21ca437b84c305a101be012801f00de022c02f8ee7187a0bca037c115025e01ba045c025005e022c68c805f00ea215c2ec8029003e370c043805f0856013c47b882d064a38e203ac01f00be0e641ae80750ff20f4c3d18e8d0236018c62882f28053021c02f802f073a0d7401485cd005e0e6459b4087873a187c00f4025804a007a018c41308ed00360068a88804b0bcc08e805f1dce009404384ed015e0464105809b092a158414a83c9051a2924018839d01921e8410d889703121674111420b823a021c10540af80be021c08e8ee7004a31040574025805e045457581ff001215140378bf1187a01ec1b684950049082e1cc8860823b27a402fc01f005e017a043c02f010e007c02fc33100bd021e00f8429023a0cbc193833f005e13b403a8a491dca140468a84df1e260fd40f080091a760334565837b1e7a013c73280870a961a541f3411d805e10a41c980091dce0e741ae807506f63a3477283f507be34540eb81e1019a370c1248c511cca04720f6c341035b091415d4189805e082c01440e5922e205c1df891c803f007c045c02f0d79007e17980e5011600bc2dd801f17b6049c49040e58732022c01783d3035e01e409381a2811700bc04d808b1bc637dc1a08c150f5a299426f8f3d0af60bcc565825b03c206bc6208221015f0e64408408b805e002403587ad0136125429e801f005e13b40d68a4910ae295418484df1802195c3998cfd068e07b40eb822107320e7406480e50112022c0dd89ad015e1bfc12340e5805e06b452a8c0119fa322a064cc130521007e00f80c904c2097473e886513d100ae61e8c170055032607080e5005e01bc620800880df00bc35c401f803e27a4298853b086a0f2a00fc01f005e0024620826300de0cac0d6406f80de026c79e8d3680df007c017800900de346434f80c9035e229a037c01f005e0024620837b048a3cf40c4826300de3a0c0648341057501be21a806f077506264f486550b35007e017874d025a07fc0b1807b01c21eac0f382f50312007c4f482628847107431044199c0e247215fc03d00f906ae19e82bf1cae06ac67d42bf886e13b419481fd06661e2c62081af0d760ee47098e4708320afc1998019058e013c3e188d709ea0b245d38f331265106619482a311010c063fe8300882f0adc51a40198032237a0adc01902b509a600c826882cb00640b241898032062200ac019002904d600c8134869f00641a74065803201920d9c019036501a600c80688203006408041038032040a018c0190061104600c8706881f0064371430180320c0200bc019002d102600c8a088037006400d440780321372200c0190ee90fd600c87ae87df006448a410b8032042a1f0c01917990f7e00c88f087b7006436443b980321a921dac0191a89060600c8180874300645fe438180321dfa1b9c01912fd0db600c87c685d710b40b34133805e0cf45544125824a257c099895884432a9420b421b84362d2c5a68b3f15e600bc24f8b2b0b3a109a10dcb4b1b722cac2ce805b1b72068a045cb4b15122b5c1b6837316562d3459f859d029600ec1758af315ae2cfc01d84890db61bdc26186ed054a1254595852f003208f458182210542086c788848116861334045822905d215141698c4104ce098c04442218486091402d8221159612dc315885686db0db41b9c02f16990db656b8a8916962d141b6859d02962cfc244803b0db61bcc3918c2906ee2d021b6cba30732) (q (ReplayFast.packedGroup 6 0x205c09e8017007601d4490803709de13cc48e800d00a23bcc39d86851bca14a40188cf3000e02e405d81b10cca01cc02a83870ce901561ca8bc880a300ec21a8054807302f43288108806f00e401b891d0ca201443b18d59134d014641e8051134d00e601c841b01ca015600b8075124224741f9800d19a2186c23d885d180a158c69285cf076900ee01b89228073247401c805506a900e601b8017123a003441e8075124200e41f98711100604bc21a8c9519a2307c39683c7001500e648e844b0a1220ca01bc4f5123a0c942f080371066203c01d8509027a07dc1ff8eb9013a26dc1f9815b124100de2f08017006e00e400cc1fb021e16640ef817302ea00643c3403b923a0c942f080171066203c401850903f6043c70285990eb605dc0bc8757106202741a84039806e13d400b891d0072188420d8057124233f41358167007500e627a891d002e0c6c01c892100af247442e83f301c900e60fc803907fe01562848916807333f420d841d02ce09ac4cb4037916e24746528922802f24741888037030e013c1928017107a0cdc651841b083e26d428d89a706fe0c6200bc04f006e0c4448e8017102e328c20f891a802f00dc00b80a7102d005e40b891d002e1cec3428cf3122d005e48e80370622013c651800d082a17441a0841b0c262484205833d001200e44cf80cf0ac6005a01cc06b124209a4000403786820cf4188891d007220ec419880f0ca214240138329107a20c470283390b8a1d8c3ac875b0f8a036c39e86df0eae106c04e856b0be605e402a8bd7038e07dc6b48803006e092c6318573105d015629e856b0b1a16e44904039807222dc48b804f00aa028405e891d0ca205e419e8027068200342188caf073e0dfc1d28e9703e612f427a891d111e06ec1f9873312410156027833d004e24740fc844f124500e648e81f9067a0c4401c88b7004e00ec4cd89a5136626ec2e28171017a192c6b2841d1aaa1cd41a9823705e100ee48e803b134e108c4d0403b8a1201443b1803b1c0a26d2028c91d0ca207e4006873d0d0e1c542288cf30f0a106c0508ca8807702f4284891d0ca207e437287631c0a356428c87eb0fde267427984ef067205c42e58cb90e5e052411b8525093603240d2836908c2163c1ec82a70ae900e618883290656236446a8a7311b500de40186a7106900ce0008008803f10bc44886c5062e3b5a008ca6b00962882007c00f06ee099c0da81f5114d003e1bb81270b76248414d83cf114e349c06b400180722b540358b2d0076003459d848d0db61bdc348867f000204f402b8011155a0dec59c8377165e003c29e8aeb00f201ec37682a50de20d2400f8b01047a2bc40ff854506820904101805507c20be431f807f071e19640698b1680232ab4595820f1091003e1bd803915aa2cb4000813d0076003459d848d0db61bcc3918b3504a60fe401c800f11c2099c56a8b2d000204f459e81e3162e003459d8b3506ee015c5978aad07ae2ccc0768050801f2cf4000813d165a00e456a803b001a2cec24686db0dde0b5437987230ed2285c59a86f506f62ce41298d8318de0fec22e851f0bd20bec26040018002015c556400198821e2c596803915aa003459d8b35014200040088037001e061c079819111262cac307818f10fd003e0358b2d00722b540068b3b0076123436d86f10dda0a9437b867f166a1e2c6208001002214f404d8b39003e2c0413380a10dde0b543488bf3142e003c140823d006606ac5788b170406127c06980f700fa13bc1bb832d165e093c23f403780d62cb401c8ad5001a2cec01d848d0db61bc437682a50dee19fc59a878b18820004008853d01362ce400f8b0104ce028437782d5142e00dc007828109ea08f40d58af110aa127c03ec4c107e622ba007c03b091a1b6c37b867f0d2201ac22d80ab001e020c04080f7028a04fc06540378bc22b540c380f3031e216a00fc6b7091a00ec269865b09f200dc3a38237010a02a427d8511031a089408b401181422b5401d8b3b091a1b6c3798723167a00445808ba10cb61d1c18a869901e615041fd4011836a099c17b8dae8003003401c8b3b00fa2cb462080eb166a2b54246803b0db61bb438c86f30ed22cf406a8b33003e2cac15286f7142e00441db800105de2c5c0288e1b160208f468c884680032cd456a848d00761b6c3768667054a1b0459880b70536000444440b795aa2cf400f8b2b1c3608d2028c7c1016e3a8a000cad5027e051459e803b091a1b6c37b869100a21bcc3b486ed0d860a9450b834905362c5c3f489b3106e181429188710e02000476583dd014e16442c685c5044a0e12008cb33167a285c56a87a50bae0ef414d8b171352004444340eb966a2b5459e83d50f4a14742eb8ec111ba2c5a06acc7914b20fc4421407d801a2cb4620803915aa00ec59d848d0db61bb438c8b3500fa0f0c59980d518fa06445958033162e20141bb8b2e80670a2c6e98033016f0ba432d8b0080fb028456a803b1676123436d86f70cfe2cdc449803709a22c0400780d308b62c5c019828080732cd4596800d007e02dc0c9848d18a201f402e8af1165e0d5c37686f30de217243b486b7042e03ac59983c7167a1dcc01c8aad0d1a2cac0d78289078a2c5c1af8b3681d700fc03e805d0f16314459a8267191616240d780eb010e2f6c2c383cb038a) (ReplayFast.packedGroup 6 0x1c13082e719160222045c10f036d02161b0837c80cf001c00f8c57025a062424e84411bd6019a041cbbf065e0cf40cf80068103065435e407f83f207dc400407d893a34a2026c5091c0619b4049403183f200c4026820a80cf00342e082e304f22e8202dc823014e113c4a3405986d62b3a02bc04f19462002016c00d003e206a015c00d0ba61b12010c00d0041008e00f880905cd00862b28334803f08f4006801f0042008c76a859d0b2e00b2011c02306820cf4015805b048a030401b8d1c805b170404d86c480571f94011c23d001a2aa400fc0570136019c02c839d003e003c0058341067e0cf411e80090d3a0914121803d1be6000431f83e1034e008c09e8545005601fc25d86bb15962bd42318499096e17fc2ef834d073612841fe8267005a155c03e8b5515ba03ec590407d89ae0204711807d0dda3b2456d408196362c145ac8b53040e16741c4870d05da1afc26186a904520944169407d98fe07a43768ec9163900b65ad8ae3005a07a45b8405980b2090c02b8343068a091431f807d01de026c705805700b2084c1a18243068a086415a82b70c86079c04080b3074102060058deb0da6061203ec287055d016611e8057001e01f42988059013600342ab800b042204ac113855b028e0d6c37b84c30102099c07c81871bd6099415082d08103002c00787771ba609c46f5407d852e022400340598016003c02b805b1be604c407f81ff0486058c2a2879b1ce60a5c63a4057847a003c00582450486010c19e8341067e015404581eb1a7e06b40e482b9088e190c02b83d10905015e17e81a680ab0a6c0da8006808701cc1a283430085007e1c98395003d010e0018205000d007e11e8021058e002411e8021003e0b8c1bd86c50722155c76b817f0de61c8c1d3888104862aa41a0833f048a016c1638ed50d3a16740a585f907f60f54635889107ae109429981dd17e210341c5838d00860e8c08580cd0f91007e1108057000e0e4c11e839500aa1b1401082c71dae10bc00f8c6b07aa034476a859d0bf1007e76b86c51da6387437b867b085e224400f82cf1b1d015e1c9823d072a015436280211552099c14a85c10b2a015c02d8103189d015e3628ed7085e101202ac23d07260e5401082c70d79010e1a0833d067e3ad4197810d000e36740d580e680830684003402195520c441d5400f801e07bc01080c5122607f42af80088043043c0ff83b10be9003e007814d02320454162400f823200340078293066a0b8416b80af008202d404689e3015a066c6e883430bea19bc1ea816900423c0c02c821108860dd41ab8bf5020100861cd83e306f9003e15880088017002c0bb808f1a76002419e800b02ee023c69d800903ae077c2fa8183001e0c14770802105c2001c1208a0504ad0086005818302ee003c7708055011e34ec00481d703be17d460d8dd103c20084133825705ce0d14120804318ea2ef443e4021800e002c0bb808f1a7600240c1800f1dc2075c0ef85f5053a010c1828dd1001a0d14120822d096218fc041887c801f002c0f0817703ae077c2fa8dd1011e34ec02a800f0c720c0c1248c1b030600343b68021000e31b41cd8057044e156c5e981d080af17340dc400f8016023c0eb800f03c205dc6e88d3b001206cc285850d0c7a0c240ef85f5001a0e6c029887d07aa0fa421087e1092e06e2029c09b0ad9003e0058177011e34ec30c400b80160024007805303fa038c2af4053801e002c00482c5088a07fc717830c801f002c004805706520c9c3c68e4f1bd611140ff808d03ce18d426a800f0df2177403e400f800e06d400785210df9002e19e8081001602b40f28dd100ae0154029823f061a18dc0428043050e31d443e839b07aa0fa4058842116910216005808103b607942fa856c80a708fc183400b810237ac0058053188a024408d830680a7002c04080ad1ba2015c02a800d0ada010c19e834303ce014c010813901b1014e02180ad1ba237ac173805302763a1462c8083919a125c0cb400b810202b46f582df03fe0b64057800700160cf412b8539048208ca005c2df00ae01540218c75015e0204056800b1ba221f2040c39b04d5015e040826d01020b840f7800705ca0b6c32b8deb01060d0c19e8241032a08fc03a843d06963c7429e808500ae0acc05881251192230c4068621009d015e02780571095021645a808510f221dc666887e810b0754488408385c2001c16d8657067a065418380530695020632b8eb500120b14222825a80fb0e6c408405790a2015a039c8e1053e001a02bc801063e328c458819d1151015600688ce80a307f40bc842d02de00242af8c410f160ee201dc179085a33540ec8cc106e500de610809b0f2d005e36c856f0676302439b87570e721dc436b86930e6a19441f982cd1cc2054422682770ace148c069806d097e29ac35986b10d1e1da414180fd0a9209541d78f5a800f23fc0278817122e005c01d8075123a001c01b85371de61cec342800d074a33cc1bf80a1142100de01b806b002e00ec0068435192a154c2b18cd10136233432a8406806f001c00b803b00ea248448e800d006e340c1f98435192a200c66881f918e201543e6805107d60f940ef81d9078e0ea42cc8c3b03150146028880280ab200c69380518436221201bc817002e00ec03a8921123a00346f28528800f))) (q (ReplayFast.packedGroup 6 0x230c0fe804f002a087c0028649001a00840148efb00a2020400389591e7a0c84697892d0ef61b7c367893b02ee0ca400581b703822d2c037802d0a6900a60108017003a230c0fe890b001a0054014893b02ee0ca400581b71a9a07041e4841904e900a600b890b009e005410f80050c920d443c0875f1ab2251a010c0171216013c00a821f003a230c0028649001a00ac20d8031127629f419c831b0042030404189470a1235641c1875b0b1a3722010c017003a230c20d80311276013c00a821f000a0034015858b1df6195c0288081000e256479e8a0b125a16b4345824d05522e6c4338b98802f013c0028649003a00ac7348021002e22d427a83e7117a3b7461182ab010201ac0424017809e001400b800d002a00ac0178efb01820fcc71f87390e761dc43af8039003e13d428b8029171a18a413185ed17a2168c1bb831c8073106c25a81791c9900be00b8015005e014425a402f800e001400b841d08360034015804f003e13d419080290182195c0408f3d00a2282c495803112721a2c1268b9b1732219c5bf402987e6020a010c005002e107400e880d00a2208200bc005003a00ac734804f002e203440a84f5004200a40038efb01820fcc7b2881c8053013c27a8e69001a0c845e1842d1aaa2082010c017003a2034002802b06220cbc19e8007001205ec000804701823cf45264017800a00740158e69001a013c00b88b5086e008200bc04f18121cec3af87370eae1d5431084f506a2375c0038311048e12f429e831305c20b5c06083f3002e06c40058924800b00740158e69001a00540278965119219440fe802f0052244400f8005128205dc00581b7038203c40378009058e1e645548957045608fc09b83ee800b00e4414804f18121cec34287410e6a0014679894c800b0ce441480050efa2532002c911105201ac061800906de08ec1a289330286357c002403982d607340fe804f105219441a980a1117500a6017801d002a23240fe841b0062250419c802902d606fc00781c08063002c2cf402f802a0074464802b065e001c19e800906f6000402082c91e7a24ca014c015003a23244b2802b1cd200340148031005e0302018c015009e2594328801d119200ac7348013086633f449982c7024600c40358157190e2fec1bb8076806320a4027837d06c2253405e81d31c0500be003882907e60b3c38281cf126624440358005001100a602788290ca21f4c77d80c107e638fc39a873b0e1e1a144a680bd0efa380c3c28c3f047601b40a081210061007600a801d1052008c488401d803a061c00680150046242c05185a9009e008601c8904803b013c4118325102900160fe80070d4206c411f8099000a31b200ac021001a005400e8027066610ec043802f0052242c03a83650b9e007c1738e6f0085007600a8823118600744854015801a233c006802b009e0054199843b005e01d42e780c107e6017c142839f0d42241405087cf1029005621a8015018200ac02083f300760fcc0e5403b867a2cd200ac0750ab20cf400a402b900200ac01e800d10b6007c01d8107004e0ccc21d802f00520b9c2e7877900873994201403b8076001c197886f10b621a403f8801009e3aac05081bc8077013c42d886f09ea00f4434807f10021d543e1803b1cca3d94431403d90d22004027803d1df6001c42d808100ca21bc3aa80510f8500f6400802b9096216c011c03d001e014c011837d06c2007405381f1009e00ac0d28199129900f6011801d014e007c00681f100120b1c19e81b1154e14d4025803d12de0124027802b093e08540cc86b317e62534339874b04fa04742628e150ced00f600f800d067a2a9c02581b10102026c0b48ab1009e00ac06083f30cc9008e053801f001a07c4027803d06ee008c27a844f00b22b12011c023003a259201ec04f004601ac00e80a703e2061c005803d1a76278c04680431396276419c816d017a0da408f81e703fe1e32021c0a7018e1a1c3b1801f030e381428186688057016c4b2402380d6007405381f1018e0664342873b00461ef422988e71e0e061c20d80c112be0fb41f9842112ae21bc7b0837100f60d3a011c01d003e061c2c5865701023cf4011807900f607fc60082e504b600dc76782ad047e144c1f08679066e068c1178408804701ac05380c70d0a1cec0cc801d030e0ddc0278bed1de604945fd83b71e4d007601180a7001a061c32a8363005601543ef86150086003c55483ad047e112400e8635189d010e0398043047e02b45544055801a0d8c198833d00ae3a8402a40578662001c19e833f0caa003c01f830f04de34a40338a40808f0204020402b8fca008c0068c948047008c19e8047001a008c30785590d120a8c04d8ed500560302023c0230fca061c00f803d07ee19a2011c09b014e00340c3802300ae30dc0038047015a03fa023c31f1696082409e801f00122a240578ad701ea004451e8b830736011c5c24057830e008c02b878d0012084c159808880af008c0c3878d009e008c04d83950736156429e80a703e200241be82c706c209f444e889f1c2a22642b28007063e015c20f8cb11135008e0538023155e0c7c047cc37000d02262b280068047003455481b1011200241a18559047e39942b280228113195400681b1155215640c38377048202246938e64811318fc62085590aca) (q (ReplayFast.packedGroup 5 0x302009c00d16fa2cec04d8034801f2054006800f067a000c04d8c9500262442007c0150026003400380090002005c00c80790a8a003c488841114210056009800d0102000c3c989108027003448680070042004c00a8343000612f404d8521047205a41a4802505b200ac00e822304ae043c45a8323169a2d3c13f835b0a7e15042f482070dda0f746de898c805700341bd8002804b0034010800700260054001809b007212f448686ad0f42349c1b0804d053225ea00ac0070012000400b801903fe01e403d8545025a0d1c00d800f0c6222d41618061064608f404b8b3f155e029401540138042003400380131802000c00a402180420cf419f85e1000e00240008017003201e42a2812d003600b401281c30439008619e833f0bc2001c01d80df02fa00dc10e800904b6070c11f802080770cf40408007002b3cf40048da50001001e003801480732dc45a385eb16e5005601c8009000a0dec004808f000201ac00a800d009e030401d859d16f2087c27a8829029e253201dc8a5009e00345b8821f09ea20a4455894c80731af44858015001201ac4868815018200041348904806b16745bc400b89ea002a016c267005900c6133849c805f099c295402984ce0bd2010c2670c490076133871e8033099c038401784ce2602008c26704b9002e1908b4c8007000c0038267067a002c00c8c410022037400b4011867a006462082eb0686099c3b382bf0abe01740d488111e920592005c003000e099c005815d1915002e0028003015a001c00182d9067a1cc4133800b000e000c16c833d0e620e9c00882e5068a1f743ed80450dda0a94010826708ca0074363823f0462103c4df401d955222d44818d9880230d0c00182e505b20d1419e801d000d000e00183810009000e01a800300620f2419e802f000e099c008836304bd004600382670161000e002834506860cf4014800704ce04f465b82d91836000c6a88011016230ec12f400382c204a460d8cb7000e099c12b8003048214e201ac2e5000900c60028029000e04f41a1833d04ce0044058820104bd004659f8a89006a0042017c7d5018100ae5a68b030bc62d0a014ce0b0e9a0012003c02b000d00465a58a8900222bca005c00502ba0b1c00685310a8a00a46bf80e9036e002c05883ab01461f32016c34102b2054c03c815f007e03840f6807d041a09bc09a87ab081e027a015c2df000900a611f8259137d00862b18553086a0ddc180401d82ba01e403d8267048a11c461e87610486118c23789bf000615a40c085fd0965005e0068c410f16314401f85ef0b120bac1cf88eb1c22018a00acdc3000d001600b890b003a) (ReplayFast.packedGroup 3 0xf001a0004001809b067a001c00282d90686007c39880af02ba055409981050226025411f837500d100060088033001e000400f8007059e0b2c40088190012151462b802900f601e405f820c8003003c011800b003e001c008858b00120004165800500f2004c01387a911721514096803080270014017801b1191004600280c1001201ec0ff8007010230040be825b0f26144c10e400b809e1784007800d000e13d4002800900f2002c5b88011002a15040094011801a001c0878ce30116006c073812900210056004807b03fe001c10e851304b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22890 : (runProg 6 (evenMask 217) (s22890,get4 s22890 0) p22890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h96 h100 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s22890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4734 u20 20) u72 72) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z6080,Z811,Z811⟩,Z2318,Z3212⟩,⟨⟨(R u1 Z195 1),Z4966,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z6747,Z1311,Z1311⟩,(R u113 Z2540 113),Z3392⟩,⟨⟨Z486,(R (R (R Z5195 u20 20) u84 84) u86 86),Z486,Z486⟩,⟨Z1491,(R (R Z7190 u18 18) u82 82),Z1491,Z1491⟩,(R (R Z2801 u86 86) u120 120),Z3649⟩,⟨⟨(R u79 Z659 79),(R Z5406 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1885,Z7341,Z1885,Z1885⟩,(R u127 Z3057 127),Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4779 u20 20) u72 72) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z6196 u18 18) u82 82) u98 98),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2358,(R u63 Z3234 63)⟩,⟨⟨Z247,Z5042,Z247,Z247⟩,⟨Z1341,(R (R Z6884 u18 18) u82 82),Z1341,Z1341⟩,(R u49 Z2607 49),Z3458⟩,⟨⟨(R u15 Z513 15),(R (R Z5233 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1518,(R (R (R Z7222 u18 18) u82 82) u108 108),Z1518,Z1518⟩,(R u49 Z2920 49),Z3726⟩,⟨⟨Z702,(R Z5561 u103 103),Z702,Z702⟩,⟨Z1989,Z7640,Z1989,Z1989⟩,Z3093,(R Z4106 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),Z6292,(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3260 127)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5068 u20 20) u84 84),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1390 u95 95),Z6920,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2668 u36 36),Z3531⟩,⟨⟨Z573,(R (R Z5257 u20 20) u84 84),Z573,Z573⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z7239 u18 18) u82 82),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,Z2978,Z3764⟩,⟨⟨Z721,Z5641,Z721,Z721⟩,⟨Z2135,(R Z7726 u108 108),Z2135,Z2135⟩,Z3124,(R (R (R Z4222 u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4925 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1285,(R Z6516 u108 108),Z1285,Z1285⟩,(R u49 Z2524 49),Z3323⟩,⟨⟨(R u65 Z440 65),Z5137,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1433 96),(R (R Z7050 u18 18) u82 82),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u113 Z2733 113),Z3591⟩,⟨⟨(R Z613 u108 108),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1765,(R (R Z7261 u18 18) u82 82),Z1765,Z1765⟩,(R u106 Z3007 106),Z3830⟩,⟨⟨(R u79 Z748 79),(R Z5859 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2229,Z3177,(R (R Z4300 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z6132 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2328,Z3218⟩,⟨⟨(R u1 Z206 1),Z4974,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1320,(R (R Z6753 u18 18) u82 82),Z1320,Z1320⟩,(R u49 Z2544 49),Z3399⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1495 u95 95),(R (R Z7194 u18 18) u82 82),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u63 Z2814 63),Z3665⟩,⟨⟨Z676,(R Z5411 u86 86),Z676,Z676⟩,⟨(R Z1896 u38 38),(R (R Z7357 u98 98) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3068,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4783 u20 20) u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u23 23),(R (R Z6211 u18 18) u82 82),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u106 (R u102 Z2379 102) 106),(R u63 Z3241 63)⟩,⟨⟨(R Z270 u38 38),(R Z5047 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1362,(R (R Z6902 u18 18) u82 82),Z1362,Z1362⟩,(R u113 Z2621 113),Z3465⟩,⟨⟨(R u79 Z539 79),(R (R Z5241 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1529 96),(R (R Z7226 u18 18) u82 82),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2932 49),Z3737⟩,⟨⟨Z706,Z5572,Z706,Z706⟩,⟨Z2083,(R Z7650 u98 98),Z2083,Z2083⟩,Z3101,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4903 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6328,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3266 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5072 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,Z6983,Z1397,Z1397⟩,(R u100 Z2687 100),Z3559⟩,⟨⟨Z580,(R (R (R (R Z5289 u20 20) u84 84) u103 103) u120 120),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7244 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2990 u42 42),Z3773⟩,⟨⟨(R u15 Z728 15),Z5701,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z2181 106),(R (R Z7743 u98 98) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u63 Z3137 63),(R (R (R Z4238 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4933 u20 20) u84 84) u112 112),Z139,Z139⟩,⟨Z1289,(R Z6563 u98 98),Z1289,Z1289⟩,(R u113 Z2528 113),Z3327⟩,⟨⟨(R u65 Z449 65),(R Z5179 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z7133 u98 98),Z1447,Z1447⟩,(R u113 Z2744 113),Z3613⟩,⟨⟨(R Z617 u108 108),(R (R (R Z5311 u20 20) u84 84) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1787 u36 36),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3013,Z3847⟩,⟨⟨(R u79 Z755 79),(R (R Z5870 u112 112) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2238 u108 108),Z3194,Z4401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4762 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,(R (R Z6176 u18 18) u82 82),Z937,Z937⟩,Z2342,Z3223⟩,⟨⟨(R u65 Z226 65),Z4985,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R (R Z6762 u18 18) u82 82),Z1327,Z1327⟩,(R u113 Z2568 113),Z3420⟩,⟨⟨Z499,(R (R (R Z5207 u20 20) u84 84) u86 86),Z499,Z499⟩,⟨Z1500,(R (R Z7199 u18 18) u82 82),Z1500,Z1500⟩,Z2870,Z3683⟩,⟨⟨Z688,(R (R Z5415 u86 86) u120 120),Z688,Z688⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7436,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3083,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4814 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),(R (R Z6220 u18 18) u82 82),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u102 Z2383 102),(R u127 Z3249 127)⟩,⟨⟨(R u102 Z282 102),(R Z5053 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1370,(R (R (R Z6907 u18 18) u82 82) u98 98),Z1370,Z1370⟩,(R u113 Z2632 113),Z3503⟩,⟨⟨(R u79 Z550 79),(R (R Z5245 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1539 96),(R (R Z7230 u18 18) u82 82),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u113 Z2947 113),Z3746⟩,⟨⟨Z710,(R Z5577 u112 112),Z710,Z710⟩,⟨(R Z2105 u42 42),Z7683,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3112,Z4182⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4916,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1248,(R Z6412 u98 98),Z1248,Z1248⟩,(R Z2478 u40 40),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z411 1),(R Z5087 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z7038 u18 18) u82 82),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,(R u49 Z2706 49),Z3566⟩,⟨⟨Z590,(R (R (R Z5299 u20 20) u84 84) u112 112),Z590,Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7248 u18 18) u82 82) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2995,Z3799⟩,⟨⟨(R u15 Z738 15),(R Z5826 u103 103),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7789 u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3153 127),(R (R Z4246 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4938 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1295,Z6628,Z1295,Z1295⟩,(R u113 Z2532 113),Z3335⟩,⟨⟨Z459,Z5186,Z459,Z459⟩,⟨Z1471,(R (R Z7176 u18 18) u82 82),Z1471,Z1471⟩,Z2764,Z3635⟩,⟨⟨(R u15 Z634 15),(R Z5335 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1800 100),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z3031 63),Z3860⟩,⟨⟨(R u15 Z760 15),(R (R Z5963 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2252,Z3198,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4771 u20 20) u72 72) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z960 87),(R (R Z6187 u18 18) u82 82),(R u87 Z960 87),(R u87 Z960 87)⟩,Z2347,Z3227⟩,⟨⟨(R u65 Z237 65),(R Z5030 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1336 u82 82),Z6816,(R Z1336 u82 82),(R Z1336 u82 82)⟩,Z2594,Z3452⟩,⟨⟨(R u106 Z504 106),(R (R Z5229 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1508,(R (R Z7216 u18 18) u82 82),Z1508,Z1508⟩,(R (R Z2884 u24 24) u40 40),Z3697⟩,⟨⟨Z692,(R Z5528 u112 112),Z692,Z692⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7595 u98 98),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3088,Z4050⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4822 u72 72) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z6228 u18 18) u82 82),Z1096,Z1096⟩,(R u106 Z2393 106),(R u127 Z3254 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z5060 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1381,(R (R Z6913 u18 18) u82 82),Z1381,Z1381⟩,(R u113 Z2636 113),Z3519⟩,⟨⟨(R u79 Z557 79),(R (R Z5253 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7235 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2956 113),Z3760⟩,⟨⟨Z716,(R Z5583 u112 112),Z716,Z716⟩,⟨(R u106 Z2112 106),(R Z7695 u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z3120 u108 108),(R (R (R Z4192 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4920,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1268,Z6448,Z1268,Z1268⟩,(R u49 Z2511 49),Z3317⟩,⟨⟨(R u1 Z424 1),(R Z5112 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1426 96),(R (R (R Z7043 u18 18) u82 82) u98 98),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u49 Z2719 49),Z3578⟩,⟨⟨Z602,(R (R (R Z5303 u20 20) u84 84) u112 112),Z602,Z602⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z7254 u18 18) u82 82) u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u106 Z3003 106),Z3826⟩,⟨⟨(R u79 Z743 79),(R (R Z5834 u103 103) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2197,(R u127 Z3164 127),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4948 u86 86) u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1304,(R Z6688 u108 108),Z1304,Z1304⟩,(R u113 Z2536 113),Z3355⟩,⟨⟨(R Z482 u42 42),(R Z5190 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1481,(R (R Z7184 u18 18) u82 82),Z1481,Z1481⟩,(R Z2776 u38 38),Z3642⟩,⟨⟨(R u79 Z648 79),(R (R Z5359 u86 86) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1854 100),(R (R Z7290 u18 18) u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z3049 127),Z3868⟩,⟨⟨(R u15 Z767 15),(R Z6012 u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2266 u36 36) u42 42),Z3203,(R Z4678 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4737 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z6103 u18 18) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2319,Z3214⟩,⟨⟨(R u1 Z199 1),Z4967,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1314 u18 18),(R (R Z6749 u18 18) u82 82),(R Z1314 u18 18),(R Z1314 u18 18)⟩,Z2541,Z3393⟩,⟨⟨Z488,(R (R (R Z5196 u20 20) u84 84) u86 86),Z488,Z488⟩,⟨Z1492,(R (R Z7191 u18 18) u82 82),Z1492,Z1492⟩,Z2806,Z3651⟩,⟨⟨(R u79 Z660 79),(R Z5407 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1892 u38 38),(R Z7343 u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3061 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4780 u20 20) u72 72) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z6199 u18 18) u82 82),Z1023,Z1023⟩,Z2364,(R u63 Z3235 63)⟩,⟨⟨Z249,(R Z5043 u112 112),Z249,Z249⟩,⟨Z1343,(R Z6891 u98 98),Z1343,Z1343⟩,(R u49 Z2608 49),Z3460⟩,⟨⟨(R u15 Z518 15),(R (R Z5234 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1519,(R (R Z7223 u18 18) u82 82),Z1519,Z1519⟩,(R u49 Z2921 49),Z3729⟩,⟨⟨Z703,(R (R Z5562 u103 103) u112 112),Z703,Z703⟩,⟨Z1990,Z7641,Z1990,Z1990⟩,Z3094,Z4114⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4892 u72 72),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z6300,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z354,(R (R (R Z5069 u20 20) u84 84) u112 112),Z354,Z354⟩,⟨(R Z1392 u95 95),(R Z6927 u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2670 u20 20) u36 36),Z3553⟩,⟨⟨Z574,(R (R (R Z5286 u20 20) u84 84) u103 103),Z574,Z574⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z7240 u18 18) u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R Z2986 u42 42),Z3765⟩,⟨⟨Z722,(R (R Z5683 u103 103) u112 112),Z722,Z722⟩,⟨(R u106 Z2168 106),Z7728,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3127 63),(R (R (R Z4224 u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4929 u20 20) u84 84) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1286,(R Z6539 u98 98),Z1286,Z1286⟩,(R u113 Z2525 113),Z3324⟩,⟨⟨(R u65 Z441 65),(R (R Z5168 u103 103) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1436,(R (R Z7051 u18 18) u82 82),Z1436,Z1436⟩,(R u113 Z2738 113),Z3593⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5308 u20 20) u84 84) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1782,(R (R Z7263 u18 18) u82 82),Z1782,Z1782⟩,(R u106 Z3008 106),Z3831⟩,⟨⟨(R u79 Z750 79),Z5862,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2230,Z3182,(R (R Z4304 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4750 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2331,Z3220⟩,⟨⟨(R u1 Z213 1),(R Z4975 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1321,(R (R (R Z6754 u18 18) u82 82) u98 98),Z1321,Z1321⟩,(R u49 Z2546 49),Z3412⟩,⟨⟨(R u106 Z495 106),(R (R (R (R Z5204 u20 20) u84 84) u86 86) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1496 u95 95),(R (R Z7196 u18 18) u82 82),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u127 (R u87 Z2847 87) 127),Z3668⟩,⟨⟨Z678,(R (R (R Z5412 u86 86) u112 112) u120 120),Z678,Z678⟩,⟨(R u102 Z1905 102),(R Z7365 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3071,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4785 u72 72) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1063 87),(R (R Z6212 u18 18) u82 82),(R u87 Z1063 87),(R u87 Z1063 87)⟩,(R u106 Z2380 106),(R u63 Z3244 63)⟩,⟨⟨(R Z271 u38 38),Z5049,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1364,(R (R Z6904 u18 18) u82 82),Z1364,Z1364⟩,(R u113 Z2622 113),Z3467⟩,⟨⟨(R u79 Z543 79),(R (R Z5242 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1530 96),(R (R Z7227 u18 18) u82 82),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u113 Z2940 113),Z3739⟩,⟨⟨Z707,(R Z5573 u112 112),Z707,Z707⟩,⟨Z2095,Z7665,Z2095,Z2095⟩,Z3106,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4904 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z6336,Z1235,Z1235⟩,(R Z2475 u40 40),(R u63 Z3267 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5074 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z6997 u98 98),Z1398,Z1398⟩,(R (R Z2695 u84 84) u120 120),Z3561⟩,⟨⟨Z581,(R (R (R Z5290 u20 20) u84 84) u103 103),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7245 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2991 u42 42),Z3793⟩,⟨⟨(R u15 Z731 15),(R Z5704 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z7760 u98 98) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u63 Z3140 63),(R (R (R Z4240 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4934 u20 20) u84 84) u120 120),Z141,Z141⟩,⟨Z1291,Z6600,Z1291,Z1291⟩,(R u113 Z2529 113),Z3328⟩,⟨⟨(R u65 Z450 65),Z5181,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z7165 u108 108),Z1452,Z1452⟩,(R u113 Z2745 113),Z3620⟩,⟨⟨Z618,(R (R Z5312 u20 20) u84 84),Z618,Z618⟩,⟨(R Z1788 u36 36),(R (R Z7281 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,Z3848⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5871 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R Z2240 u108 108),Z3195,Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4766 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z6183 u18 18) u82 82),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z2343,Z3224⟩,⟨⟨(R u65 Z227 65),(R Z4987 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z6763 u18 18) u82 82),Z1330,Z1330⟩,(R u113 Z2569 113),Z3434⟩,⟨⟨(R u106 Z500 106),(R (R Z5222 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1505,(R (R Z7200 u18 18) u82 82),Z1505,Z1505⟩,(R Z2880 u40 40),Z3684⟩,⟨⟨Z689,(R Z5417 u86 86),Z689,Z689⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7576,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3085,(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4818 u72 72) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,(R (R Z6223 u18 18) u82 82),Z1084,Z1084⟩,Z2384,(R u127 Z3250 127)⟩,⟨⟨(R u102 Z291 102),Z5056,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1371,(R (R Z6908 u18 18) u82 82),Z1371,Z1371⟩,(R u113 Z2633 113),Z3505⟩,⟨⟨(R u79 Z551 79),(R (R Z5246 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1542 96),(R (R Z7232 u18 18) u82 82),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2952 113),Z3756⟩,⟨⟨Z711,(R Z5578 u120 120),Z711,Z711⟩,⟨(R Z2107 u42 42),Z7684,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3115,(R (R (R Z4189 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4917 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1259,Z6416,Z1259,Z1259⟩,(R Z2479 u40 40),(R u127 Z3291 127)⟩,⟨⟨(R u1 Z414 1),Z5109,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1417 u32 32),(R (R Z7040 u18 18) u82 82),(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R u49 Z2707 49),Z3572⟩,⟨⟨Z593,(R (R (R Z5300 u20 20) u84 84) u120 120),Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7249 u18 18) u82 82) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u106 Z2997 106),Z3810⟩,⟨⟨(R u15 Z739 15),(R (R Z5828 u103 103) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z7846 u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u127 Z3154 127),(R (R Z4249 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4944 u86 86) u103 103),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1298,(R Z6656 u108 108),Z1298,Z1298⟩,(R u113 Z2533 113),Z3341⟩,⟨⟨Z471,(R (R Z5187 u112 112) u120 120),Z471,Z471⟩,⟨Z1478,(R (R Z7177 u18 18) u82 82),Z1478,Z1478⟩,Z2766,Z3637⟩,⟨⟨(R u79 Z645 79),(R (R Z5336 u86 86) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u103 103),(R (R (R Z7286 u18 18) u82 82) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u63 Z3037 63),Z3861⟩,⟨⟨(R u15 Z762 15),(R (R Z5964 u18 18) u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2261,Z3199,(R Z4632 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4772 u20 20) u72 72) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z961 87),(R (R Z6188 u18 18) u82 82),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2348,Z3228⟩,⟨⟨(R u65 Z238 65),(R Z5031 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1338 u82 82),Z6827,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u49 Z2596 49),Z3454⟩,⟨⟨(R u106 Z505 106),(R (R Z5230 u20 20) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1509,(R (R (R Z7217 u18 18) u82 82) u98 98),Z1509,Z1509⟩,(R (R Z2885 u24 24) u40 40),Z3699⟩,⟨⟨Z693,(R Z5529 u120 120),Z693,Z693⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7630,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3090,(R (R Z4054 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4823 u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z6232 u18 18) u82 82),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,(R u102 Z2394 102),(R u127 Z3255 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z5061 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1382,(R (R Z6914 u18 18) u82 82),Z1382,Z1382⟩,Z2645,Z3521⟩,⟨⟨Z562,(R (R (R Z5254 u20 20) u84 84) u112 112),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7236 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2958 113),Z3761⟩,⟨⟨Z718,(R Z5585 u120 120),Z718,Z718⟩,⟨(R u106 Z2113 106),(R Z7723 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R Z3121 u108 108),(R (R Z4198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1280,Z6464,Z1280,Z1280⟩,(R u49 Z2514 49),Z3318⟩,⟨⟨(R u1 Z426 1),Z5114,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1427 96),(R (R Z7045 u18 18) u82 82),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2727 113),Z3581⟩,⟨⟨Z603,(R (R (R Z5304 u20 20) u84 84) u120 120),Z603,Z603⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7255 u18 18) u82 82) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3004,Z3827⟩,⟨⟨(R u79 Z744 79),(R Z5853 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2198,(R u127 Z3165 127),(R (R Z4284 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4949 u86 86) u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1307,(R (R Z6714 u18 18) u82 82),Z1307,Z1307⟩,(R u113 Z2537 113),Z3359⟩,⟨⟨(R Z483 u42 42),(R Z5191 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1482,(R (R Z7186 u18 18) u82 82),Z1482,Z1482⟩,(R Z2778 u38 38),Z3644⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5393 u86 86) u103 103) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7291 u18 18) u82 82),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u127 Z3050 127),Z3873⟩,⟨⟨(R u79 Z785 79),(R (R Z6035 u18 18) u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,(R (R Z2268 u36 36) u42 42),Z3208,Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z6104 u18 18) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2321,Z3215⟩,⟨⟨(R u1 Z200 1),(R Z4971 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,(R (R Z6751 u18 18) u82 82),Z1317,Z1317⟩,(R u49 Z2542 49),Z3395⟩,⟨⟨(R u106 Z489 106),(R (R (R (R Z5200 u20 20) u84 84) u86 86) u103 103),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1493,(R (R (R Z7192 u18 18) u82 82) u98 98),Z1493,Z1493⟩,(R u63 Z2808 63),Z3661⟩,⟨⟨Z669,(R (R Z5408 u86 86) u112 112),Z669,Z669⟩,⟨(R Z1893 u38 38),Z7349,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3062 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4781 u20 20) u72 72) u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u23 23),(R (R Z6200 u18 18) u82 82),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R (R Z2369 u38 38) u42 42),(R u63 Z3237 63)⟩,⟨⟨Z258,Z5045,Z258,Z258⟩,⟨Z1356,(R Z6896 u108 108),Z1356,Z1356⟩,(R u49 Z2609 49),Z3462⟩,⟨⟨(R u15 Z519 15),(R (R Z5235 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1520,(R (R Z7224 u18 18) u82 82),Z1520,Z1520⟩,(R u49 Z2927 49),Z3733⟩,⟨⟨Z704,(R (R Z5563 u103 103) u120 120),Z704,Z704⟩,⟨(R Z2001 u40 40),Z7642,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3096,Z4118⟩⟩,⟨⟨⟨Z88,(R Z4896 u72 72),Z88,Z88⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z6312 u98 98),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3264⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1393 u95 95),Z6930,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2671 u20 20) u36 36),Z3555⟩,⟨⟨Z578,(R (R (R Z5287 u20 20) u84 84) u103 103),Z578,Z578⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z7242 u18 18) u82 82),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R Z2988 u42 42),Z3767⟩,⟨⟨Z723,(R Z5694 u112 112),Z723,Z723⟩,⟨(R u106 Z2169 106),Z7731,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3128 63),(R (R Z4230 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4931 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,(R (R Z6552 u98 98) u108 108),Z1287,Z1287⟩,(R u113 Z2526 113),Z3325⟩,⟨⟨(R u65 Z446 65),(R Z5170 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1439 96),(R (R Z7052 u18 18) u82 82),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u113 Z2739 113),Z3595⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5309 u20 20) u84 84) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1783,(R (R (R Z7267 u18 18) u82 82) u108 108),Z1783,Z1783⟩,(R u106 Z3010 106),Z3832⟩,⟨⟨(R u79 Z751 79),(R Z5864 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2236 u108 108),Z3186,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4751 u20 20) u72 72) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6152 u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2338,Z3221⟩,⟨⟨(R u65 Z221 65),(R Z4976 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1324,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1324,Z1324⟩,(R u49 Z2547 49),Z3417⟩,⟨⟨Z496,(R (R (R (R Z5205 u20 20) u84 84) u86 86) u120 120),Z496,Z496⟩,⟨(R Z1497 u95 95),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u127 (R u87 Z2850 87) 127),Z3670⟩,⟨⟨Z682,(R (R Z5413 u86 86) u112 112),Z682,Z682⟩,⟨(R u102 Z1906 102),(R Z7390 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3074,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4797 u72 72) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1064 87),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u87 Z1064 87),(R u87 Z1064 87)⟩,(R u106 Z2381 106),(R u63 Z3247 63)⟩,⟨⟨(R Z272 u38 38),Z5050,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1366,(R (R Z6905 u18 18) u82 82),Z1366,Z1366⟩,(R u113 Z2623 113),Z3498⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1536,(R (R (R Z7228 u18 18) u82 82) u98 98),Z1536,Z1536⟩,(R u113 Z2943 113),Z3741⟩,⟨⟨Z708,(R Z5574 u120 120),Z708,Z708⟩,⟨Z2096,Z7676,Z2096,Z2096⟩,Z3108,Z4134⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4907,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,Z6344,Z1236,Z1236⟩,(R Z2476 u40 40),(R u63 Z3269 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5083 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,(R Z7004 u108 108),Z1404,Z1404⟩,Z2700,Z3563⟩,⟨⟨Z585,(R (R (R Z5291 u20 20) u84 84) u103 103),Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7246 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2992,Z3794⟩,⟨⟨(R u15 Z732 15),Z5707,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z7762 u98 98) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3151 127),(R (R (R Z4242 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z152,(R (R Z4935 u20 20) u84 84),Z152,Z152⟩,⟨Z1292,(R Z6612 u108 108),Z1292,Z1292⟩,(R u113 Z2530 113),Z3331⟩,⟨⟨(R u65 Z452 65),Z5182,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,(R (R Z7173 u18 18) u82 82),Z1465,Z1465⟩,Z2753,Z3632⟩,⟨⟨(R u15 Z621 15),(R (R Z5332 u86 86) u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z7283 u18 18) u82 82) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3024 63),Z3854⟩,⟨⟨Z758,(R Z5872 u120 120),Z758,Z758⟩,Z2248,Z3196,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4768 u20 20) u72 72) u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z6184 u18 18) u82 82),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z2344,Z3225⟩,⟨⟨(R u65 Z232 65),Z4989,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z6777,Z1333,Z1333⟩,(R u113 Z2572 113),Z3437⟩,⟨⟨(R u106 Z501 106),(R (R Z5223 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1506,(R (R Z7201 u18 18) u82 82),Z1506,Z1506⟩,(R (R Z2882 u24 24) u40 40),Z3686⟩,⟨⟨Z690,Z5515,Z690,Z690⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7584,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3086,(R (R (R Z3982 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4820 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1085,(R (R Z6224 u18 18) u82 82),Z1085,Z1085⟩,(R u106 (R u102 Z2391 102) 106),(R u127 Z3251 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z5057 u20 20) u84 84) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1375,(R (R Z6911 u18 18) u82 82),Z1375,Z1375⟩,(R u113 Z2634 113),Z3506⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5250 u20 20) u84 84) u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1545,(R (R (R Z7233 u18 18) u82 82) u108 108),Z1545,Z1545⟩,(R u113 Z2953 113),Z3758⟩,⟨⟨Z714,Z5580,Z714,Z714⟩,⟨(R Z2108 u42 42),Z7685,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3118 u108 108),(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4918 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,Z6428,Z1260,Z1260⟩,(R u49 Z2509 49),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z415 1),Z5110,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1418 u20 20),(R (R Z7041 u18 18) u82 82),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u49 Z2713 49),Z3574⟩,⟨⟨Z594,(R (R Z5301 u20 20) u84 84),Z594,Z594⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7252 u18 18) u82 82) u98 98) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u106 Z3001 106),Z3813⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2189,(R Z7848 u108 108),Z2189,Z2189⟩,(R u127 Z3162 127),(R (R Z4250 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4946 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1300,Z6672,Z1300,Z1300⟩,(R u113 Z2534 113),Z3351⟩,⟨⟨Z476,(R Z5188 u112 112),Z476,Z476⟩,⟨Z1479,(R (R (R Z7178 u18 18) u82 82) u98 98),Z1479,Z1479⟩,Z2768,Z3639⟩,⟨⟨(R u79 Z646 79),(R (R Z5337 u86 86) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7288 u18 18) u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3042,Z3863⟩,⟨⟨(R u15 Z763 15),(R Z5991 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2263 u36 36) u42 42),Z3200,(R (R Z4634 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4776 u20 20) u72 72) u84 84) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z962 87),(R (R Z6192 u18 18) u82 82),(R u87 Z962 87),(R u87 Z962 87)⟩,Z2351,Z3229⟩,⟨⟨(R u65 Z239 65),(R (R Z5032 u103 103) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1339 u82 82),(R Z6876 u108 108),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u49 Z2597 49),Z3455⟩,⟨⟨Z506,(R (R (R Z5231 u20 20) u84 84) u112 112),Z506,Z506⟩,⟨Z1510,(R (R Z7219 u18 18) u82 82),Z1510,Z1510⟩,Z2912,Z3703⟩,⟨⟨Z694,Z5531,Z694,Z694⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7638 u108 108),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3091,Z4098⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4825 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z6249,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,Z2401,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5065 u20 20) u84 84) u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1388 u95 95),(R (R Z6915 u18 18) u82 82),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2647,Z3524⟩,⟨⟨Z565,(R (R (R Z5255 u20 20) u84 84) u120 120),Z565,Z565⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z7237 u18 18) u82 82),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2965,Z3762⟩,⟨⟨Z719,(R (R Z5628 u103 103) u112 112),Z719,Z719⟩,⟨(R u106 Z2115 106),(R Z7724 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3122 u108 108),(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4923 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1282,(R Z6476 u108 108),Z1282,Z1282⟩,(R u49 Z2515 49),Z3319⟩,⟨⟨(R u65 Z434 65),(R Z5134 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,(R (R (R Z7048 u18 18) u82 82) u108 108),Z1430,Z1430⟩,(R u113 Z2731 113),Z3587⟩,⟨⟨Z605,(R (R Z5305 u20 20) u84 84),Z605,Z605⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z7256 u18 18) u82 82) u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u106 Z3005 106),Z3828⟩,⟨⟨(R u79 Z746 79),Z5855,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2212,(R u127 Z3166 127),(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4950 u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1309 u18 18),(R (R Z6731 u18 18) u82 82),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u113 Z2538 113),Z3375⟩,⟨⟨(R Z484 u42 42),Z5192,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1483,(R (R Z7187 u18 18) u82 82),Z1483,Z1483⟩,(R u102 Z2787 102),Z3645⟩,⟨⟨(R u79 Z657 79),(R (R Z5395 u86 86) u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7292 u18 18) u82 82),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R u127 Z3051 127),Z3874⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6036 u18 18) u82 82),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2295,Z3209,(R Z4714 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4748 u72 72) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z6131 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2327,Z3216⟩,⟨⟨(R u1 Z201 1),Z4973,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R (R Z6752 u18 18) u82 82),Z1318,Z1318⟩,(R u49 Z2543 49),Z3397⟩,⟨⟨Z491,(R (R (R Z5202 u20 20) u84 84) u86 86),Z491,Z491⟩,⟨(R Z1494 u95 95),(R (R Z7193 u18 18) u82 82),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u63 Z2811 63),Z3663⟩,⟨⟨Z671,(R Z5410 u86 86),Z671,Z671⟩,⟨(R Z1894 u38 38),Z7351,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3063 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R (R Z6204 u18 18) u82 82),Z1048,Z1048⟩,(R (R Z2373 u38 38) u42 42),(R u63 Z3238 63)⟩,⟨⟨Z261,Z5046,Z261,Z261⟩,⟨Z1357,(R (R Z6901 u18 18) u82 82),Z1357,Z1357⟩,(R u49 Z2610 49),Z3464⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5239 u20 20) u84 84) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1527 96),(R (R Z7225 u18 18) u82 82),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u49 Z2930 49),Z3735⟩,⟨⟨Z705,(R Z5565 u103 103),Z705,Z705⟩,⟨(R Z2002 u40 40),(R (R Z7647 u98 98) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3099,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4899 u72 72) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1165 87) 88),Z6320,(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3265 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5071 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,Z6973,Z1394,Z1394⟩,(R u100 Z2681 100),Z3557⟩,⟨⟨Z579,(R (R (R (R Z5288 u20 20) u84 84) u103 103) u112 112),Z579,Z579⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R Z2989 u42 42),Z3771⟩,⟨⟨(R u15 Z726 15),Z5696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z2172 106),(R Z7733 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3136 63),(R (R Z4234 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4932 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1288,(R Z6559 u98 98),Z1288,Z1288⟩,(R u113 Z2527 113),Z3326⟩,⟨⟨(R u65 Z447 65),(R Z5171 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1444 u84 84),Z7116,(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u113 Z2743 113),Z3596⟩,⟨⟨(R Z616 u108 108),(R (R (R Z5310 u20 20) u84 84) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1786 u36 36),(R (R Z7271 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u106 Z3011 106),Z3842⟩,⟨⟨(R u79 Z753 79),Z5868,(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z2237 u108 108),Z3188,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4754 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z6172 u18 18) u82 82),Z917,Z917⟩,Z2340,Z3222⟩,⟨⟨(R u65 Z225 65),Z4978,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1326,(R (R Z6760 u18 18) u82 82),Z1326,Z1326⟩,(R u49 Z2549 49),Z3418⟩,⟨⟨(R u106 Z498 106),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1499 u95 95),(R (R Z7198 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2860,Z3680⟩,⟨⟨Z684,(R (R Z5414 u86 86) u112 112),Z684,Z684⟩,⟨(R Z1923 u103 103),Z7426,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3079,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4813 u72 72),Z35,Z35⟩,⟨(R u87 Z1065 87),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u87 Z1065 87),(R u87 Z1065 87)⟩,(R u102 Z2382 102),(R u127 Z3248 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z5051 u112 112) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1369,(R (R Z6906 u18 18) u82 82),Z1369,Z1369⟩,(R u113 Z2624 113),Z3500⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1538 96),(R (R Z7229 u18 18) u82 82),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u113 Z2946 113),Z3742⟩,⟨⟨Z709,Z5576,Z709,Z709⟩,⟨(R Z2104 u42 42),Z7682,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3110,Z4142⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4915,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1239,(R Z6411 u98 98),Z1239,Z1239⟩,Z2477,(R u63 Z3270 63)⟩,⟨⟨Z406,(R (R Z5084 u86 86) u112 112),Z406,Z406⟩,⟨Z1410,Z7007,Z1410,Z1410⟩,(R u49 Z2701 49),Z3564⟩,⟨⟨Z588,(R (R Z5298 u20 20) u84 84),Z588,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7247 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u106 Z2994 106),Z3797⟩,⟨⟨(R u15 Z735 15),(R (R Z5824 u103 103) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z7768 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u127 Z3152 127),(R (R (R Z4244 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4936 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1294,Z6623,Z1294,Z1294⟩,(R u113 Z2531 113),Z3333⟩,⟨⟨Z455,Z5185,Z455,Z455⟩,⟨Z1470,(R (R Z7175 u18 18) u82 82),Z1470,Z1470⟩,Z2757,Z3633⟩,⟨⟨(R u15 Z622 15),(R Z5334 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1799 100),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3025 63),Z3855⟩,⟨⟨(R u15 Z759 15),(R (R Z5886 u18 18) u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2249,Z3197,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4770 u20 20) u72 72) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u23 23),(R (R Z6185 u18 18) u82 82),(R Z943 u23 23),(R Z943 u23 23)⟩,Z2345,Z3226⟩,⟨⟨(R u65 Z233 65),Z4996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1335 u82 82),Z6806,(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R (R Z2593 u82 82) u98 98),Z3451⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5227 u20 20) u84 84) u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1507,(R (R Z7215 u18 18) u82 82),Z1507,Z1507⟩,(R (R Z2883 u24 24) u40 40),Z3688⟩,⟨⟨Z691,Z5527,Z691,Z691⟩,⟨(R u102 Z1960 102),(R (R Z7592 u98 98) u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3087,(R (R (R Z3984 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4821 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R (R Z6227 u18 18) u82 82),Z1086,Z1086⟩,(R u106 (R u102 Z2392 102) 106),(R u127 Z3253 127)⟩,⟨⟨Z300,(R (R Z5059 u20 20) u84 84),Z300,Z300⟩,⟨Z1376,(R (R (R Z6912 u18 18) u82 82) u108 108),Z1376,Z1376⟩,(R u113 Z2635 113),Z3517⟩,⟨⟨(R u79 Z556 79),(R (R Z5252 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1551 u86 86),(R (R Z7234 u18 18) u82 82),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u113 Z2955 113),Z3759⟩,⟨⟨Z715,(R (R Z5581 u112 112) u120 120),Z715,Z715⟩,⟨(R u106 Z2110 106),Z7687,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3119,(R (R (R Z4191 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4919,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1262,(R Z6432 u108 108),Z1262,Z1262⟩,(R u49 Z2510 49),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u1 Z421 1),(R Z5111 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1421 96),(R (R Z7042 u18 18) u82 82),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u49 Z2718 49),Z3575⟩,⟨⟨Z599,(R (R Z5302 u20 20) u84 84),Z599,Z599⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z7253 u18 18) u82 82) u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z3002,Z3823⟩,⟨⟨(R u79 Z742 79),(R (R Z5833 u103 103) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2191,Z7852,Z2191,Z2191⟩,(R u127 Z3163 127),(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4947 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1301,(R Z6684 u108 108),Z1301,Z1301⟩,(R u113 Z2535 113),Z3352⟩,⟨⟨(R Z481 u42 42),(R Z5189 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1480,(R (R (R Z7183 u18 18) u82 82) u108 108),Z1480,Z1480⟩,(R Z2774 u38 38),Z3641⟩,⟨⟨(R u79 Z647 79),(R Z5339 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z7289 u18 18) u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u127 Z3045 127),Z3866⟩,⟨⟨(R u15 Z765 15),Z5999,(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R Z2264 u36 36) u42 42),Z3201,(R (R Z4636 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4778 u20 20) u72 72) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z963,(R (R (R Z6195 u18 18) u82 82) u98 98),Z963,Z963⟩,Z2352,(R u63 Z3232 63)⟩,⟨⟨Z244,(R Z5034 u103 103),Z244,Z244⟩,⟨(R Z1340 u82 82),Z6883,(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R u49 Z2598 49),Z3456⟩,⟨⟨Z512,(R (R (R Z5232 u20 20) u84 84) u120 120),Z512,Z512⟩,⟨Z1517,(R (R Z7221 u18 18) u82 82),Z1517,Z1517⟩,(R u49 Z2914 49),Z3719⟩,⟨⟨Z695,(R Z5560 u103 103),Z695,Z695⟩,⟨(R u102 (R Z1975 u98 98) 102),Z7639,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,Z3092,Z4100⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4832 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z6256 u98 98),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3258 127)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z5067 u20 20) u84 84),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1389 u95 95),(R (R Z6916 u18 18) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2658,Z3525⟩,⟨⟨Z569,(R (R Z5256 u20 20) u84 84),Z569,Z569⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R (R Z7238 u18 18) u82 82) u98 98),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,Z2972,Z3763⟩,⟨⟨Z720,(R Z5639 u112 112),Z720,Z720⟩,⟨(R u106 Z2116 106),(R Z7725 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z3123 u108 108),(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4924 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1283,Z6492,Z1283,Z1283⟩,(R u49 Z2518 49),Z3320⟩,⟨⟨(R u65 Z437 65),Z5136,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1432 96),(R (R Z7049 u18 18) u82 82),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u113 Z2732 113),Z3589⟩,⟨⟨Z608,(R (R Z5306 u20 20) u84 84),Z608,Z608⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z7260 u18 18) u82 82) u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3006,Z3829⟩,⟨⟨(R u79 Z747 79),(R Z5858 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2214,Z3175,(R (R Z4298 u86 86) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4951 u86 86),Z194,Z194⟩,⟨(R Z1310 u18 18),Z6746,(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u113 Z2539 113),Z3380⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1490,(R (R Z7189 u18 18) u82 82),Z1490,Z1490⟩,(R u102 Z2796 102),Z3647⟩,⟨⟨(R u79 Z658 79),(R (R Z5404 u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z7330,Z1871,Z1871⟩,(R u127 Z3056 127),Z3875⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6056,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2300,Z3210,Z4730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22890 ok22890)
