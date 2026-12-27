import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s30190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 90117) (lf 90117)) (node (lf 1319067) (lf 819738698689216528) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 9150512912042392404040) (lf 4899528713) (lf 4899528713)) (node (lf 909391) (lf 7231952416195958210572) (lf 909391) (lf 909391))) (node (node (lf 10268778631) (lf 89620667195420) (lf 10268778631) (lf 10268778631)) (node (lf 1941675) (lf 1117005965339246608) (lf 1941675) (lf 1941675)) (node (lf 6510206993) (lf 9396019212) (lf 6510206993) (lf 6510206993)) (node (lf 16712130743) (lf 111063023042616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 122606687322150) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609204256956) (lf 1098979471933538360) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 84122774184073) (lf 963872585778118714) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 1117015860944044078) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 5460866824533992112136) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 963856087935844368) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 981902380201885782) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 129752305074196) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 109964249595920) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 7379400274593406222360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 860288693830090772) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 13154091076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182836931263069331474) (lf 109962102112302) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653869361651826838) (lf 918836589034422300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 1004418177973239864) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023615) (lf 8707809067571555745862) (lf 2023615) (lf 2023615))) (node (node (lf 6107127819) (lf 981894683016511560) (lf 6107127819) (lf 6107127819)) (node (lf 175925887434784) (lf 9150485879449511854132) (lf 175925887434784) (lf 175925887434784)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047)) (lf 3506479))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 900818886352863248) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 9150566962934502342742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528306044981) (lf 1062930883168403476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10537246859) (lf 878300893584719896) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 7600869289869380583448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 12819300408) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 129756465823826) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312389) (lf 138549404860462) (lf 10537312389) (lf 10537312389)) (node (lf 12416639129) (lf 1135019266753396764) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668512) (lf 122608700588100) (lf 140752589668512) (lf 140752589668512)) (lf 3326211)) (node (node (lf 18143888187405) (lf 123158994116704) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 9150485880549023481910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 8560136001704948105224) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 12416508041) (lf 1135009369000722448) (lf 12416508041) (lf 12416508041)) (node (lf 61028197556295) (lf 882810539452432392) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114357) (lf 115460130095146) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706439) (lf 1116982327987077144) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447603) (lf 8265042148516679974936) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430052505) (lf 14966997074) (lf 14430052505) (lf 14430052505)) (node (lf 68727329366077) (lf 8560136024794692288562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 900819991971561526) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 112163608395822) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 1062960575552520266) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 103914386137229) (lf 1135024764781297750) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 1008918479200059450) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 81373255860236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 1826977) (lf 927825091356721168) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 9150548940839411433544) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 9003056020057410568204) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490135177) (lf 89620398407696) (lf 13490135177) (lf 13490135177)) (node (lf 1941645) (lf 1117010363385823248) (lf 1941645) (lf 1941645)) (node (lf 598033) (lf 846753702135431180) (lf 598033) (lf 598033)) (node (lf 16577781943) (lf 129754720993336) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 981891931620196380) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 1116978477548290076) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1062942977796333610) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1720442135784570974) (lf 8560172059089269456956) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 88520954912905) (lf 1008908582051905594) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399665309) (lf 7379517383576880857140) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 270361) (lf 1134992876326060048) (lf 270361) (lf 270361)) (node (lf 99740291233317385788735498) (lf 1008926176989413466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 6936804515414115024916) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 117660831105040) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 9150287705672744402968) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007251) (lf 891817739512496148) (lf 2007251) (lf 2007251)) (node (lf 141303956283625) (lf 111063962566726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657363) (lf 113260637044782) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 918844285615931420) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 1098983324787834936) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 9003074072938827055186) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1117002669690388552) (lf 10537361547) (lf 10537361547)) (node (lf 21475295264) (lf 1135019268364009524) (lf 21475295264) (lf 21475295264)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (lf 3309875))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 981883680853491728) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871693) (lf 9298167939321234718810) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936101522781798452) (lf 107763280150566) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112710479093893) (lf 878304192119652376) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 918834389742698520) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 14966816828) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 16375513180) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8265105201110486532124) (lf 16711622837) (lf 16711622837)) (node (lf 876647) (lf 945864786217418822) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 51131384569877) (lf 138552156905596) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369576645) (lf 1008918478931623990) (lf 15369576645) (lf 15369576645)) (node (lf 7449960523) (lf 9002893888271801679880) (lf 7449960523) (lf 7449960523)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 127555698213000) (lf 981894675969933328) (lf 127555698213000) (lf 127555698213000)) (node (lf 113813078204559) (lf 909832137216704520) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 134151828045866) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973577) (lf 89620667023388) (lf 1140973577) (lf 1140973577)) (node (lf 134702859460787) (lf 963882480644571160) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843353) (lf 15570821224) (lf 1843353) (lf 1843353)) (node (lf 14020088513050675216444) (lf 7453331383668640809016) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026202252887867526) (lf 981884785264377910) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1008916274136809518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 122609640112210) (lf 1925283) (lf 1925283)) (lf 3227925)) (node (node (lf 846764701413228684) (lf 1117012565295038554) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393151111) (lf 8265123232001670463546) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517284) (lf 97865930522636) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 1826971) (lf 1116976278524854288) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 9298140907827865796680) (lf 110514274869385) (lf 110514274869385)) (node (lf 909417) (lf 101165002326036) (lf 909417) (lf 909417))) (node (node (lf 2885787659) (lf 10939121680) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1135026961187029008) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 945832893937762316) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 111063291478076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7896017197248293535772) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 1004413779524010034) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105567) (lf 9003056046445689634876) (lf 2105567) (lf 2105567))) (node (node (lf 10805780617) (lf 1135014320964337722) (lf 10805780617) (lf 10805780617)) (node (lf 139100906021021) (lf 918836590645035060) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 666607517815701512) (lf 7047274567) (lf 7047274567)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 13690585104) (lf 10805813401) (lf 10805813401)) (node (lf 129207314784459) (lf 1135030265090900064) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880243) (lf 7748479269057321205780) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 123158389325840) (lf 1155085) (lf 1155085)) (node (lf 133602810945683) (lf 927825091356901400) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443400341) (lf 1062972117538930708) (lf 16443400341) (lf 16443400341)) (node (lf 17249018089) (lf 129755660517446) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925139) (lf 119857706909742) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136281) (lf 8265042150715703230492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 945859282216828988) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 14698111123) (lf 1135017065582231619) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 9150593965840568942644) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 6936804508817045258248) (lf 8121032805) (lf 8121032805)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 900819985864507408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 630578720997998600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 129753513033766) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 112163273506840) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 7379535382582227583000) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843415) (lf 13289119814) (lf 1843415) (lf 1843415)) (node (lf 16846250203) (lf 6936804525309719674918) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 963877534721294388) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 9150593952646429409308) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 122608834805830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 8043744286519220420662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261412394) (lf 8560181037701221892104) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 113263388508176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999912930287337614) (lf 74773166784520) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 108863597101106) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 7896134288639582126104) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950537) (lf 15838576735) (lf 16711950537) (lf 16711950537)) (node (lf 141304224719085) (lf 9002857885863061717048) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143619751945) (lf 1116992774085738550) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 123158993305646) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1062972121699680338) (lf 1876069) (lf 1876069)) (lf 3375385)) (node (node (lf 270359) (lf 1117015865977405536) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 963882483865796680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590605) (lf 108861046964236) (lf 139104127590605) (lf 139104127590605)) (lf 3260747)))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 837755296490422288) (lf 1564815) (lf 1564815)) (node (lf 15638012101) (lf 963883583645859918) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 111060607123476) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 107214597963792) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 702645107840745496) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 12819005460) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872496543863466164280) (lf 129754989428796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004497941) (lf 107214463729710) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 918834390011133980) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 891817741928415288) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 1062957271447470148) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 7600959377255090946100) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 97865662087176) (lf 16040927463) (lf 16040927463)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3391851) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 123151745138704) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 8265123242996786741326) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007157) (lf 8560181044298291658772) (lf 2007157) (lf 2007157))) (node (node (lf 1206973497100812292) (lf 138551552344080) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 1134990677302951960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 12819185706) (lf 16443285653) (lf 16443285653)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 123158389325870) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 963882480913006620) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 891820491177246788) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 117661435977814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 9150422830154240180278) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 9002839845076273135624) (lf 15638257865) (lf 15638257865)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1135007169977434128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 14966390792) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 103365502009386) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154239495) (lf 981874339165716504) (lf 3154239495) (lf 3154239495)) (node (lf 11363464596172608782356) (lf 918844285347495960) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15101255881) (lf 13556768842) (lf 15101255881) (lf 15101255881)) (node (lf 2072701) (lf 7231952437086679138354) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 11585104750433446281242) (lf 900818886352863278) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876163) (lf 945866978798223434) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 103914386186381) (lf 1008923975214694486) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687883271) (lf 8043681238323460374586) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 1044909887320719368) (lf 15906726059) (lf 15906726059)) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15771984011) (lf 138552156323856) (lf 15771984011) (lf 15771984011)) (node (lf 6510207049) (lf 1062954524547579912) (lf 6510207049) (lf 6510207049)) (node (lf 7986798647) (lf 134152364916786) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 900809546141335580) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 8265105198911463276568) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 16376389748) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 9002893914660080746552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598996) (lf 900822190994817082) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 1008923970718318638) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 127550328922204) (lf 7852630117) (lf 7852630117)) (lf 3244315)) (node (node (lf 778267) (lf 1135043458626453624) (lf 778267) (lf 778267)) (node (lf 4899528773) (lf 1135019269706186824) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930598604) (lf 129751768203276) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 155653) (lf 155653)) (node (lf 1319063) (lf 837753097467133968) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 9298086864632337252424) (lf 57729259986953) (lf 57729259986953)) (node (lf 909359) (lf 828739303424589836) (lf 909359) (lf 909359))) (node (node (lf 13490004103) (lf 10939293742) (lf 13490004103) (lf 13490004103)) (node (lf 15906349227) (lf 1135020364117164048) (lf 15906349227) (lf 15906349227)) (node (lf 647185) (lf 14966423564) (lf 647185) (lf 647185)) (node (lf 16577880279) (lf 115461069619256) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 963859940924637212) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 9298275989428408090648) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 1099000915765919782) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 9003056044246666379320) (lf 1007735) (lf 1007735))) (node (node (lf 10268893333) (lf 963877535123947578) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 1135030259721961518) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241477) (lf 76974940848136) (lf 15638241477) (lf 15638241477)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 270365) (lf 981870486713761808) (lf 270365) (lf 270365)) (node (lf 12175256455500754599946) (lf 1008923977966157910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332435) (lf 134150351650836) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624254603) (lf 13691543568) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 918820096091324440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309182611) (lf 1004403881905946644) (lf 16309182611) (lf 16309182611)) (node (lf 16712130805) (lf 127556503011396) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836929063844724740) (lf 109964249595950) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 122607895281720) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1958111) (lf 1044943972181180486) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 1008916274136809507) (lf 6107389979) (lf 6107389979)) (node (lf 21475328056) (lf 9298059832039456702516) (lf 21475328056) (lf 21475328056)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015)) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 112162266054672) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 9298140915524447191126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329300533) (lf 93469628776486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112710479093899) (lf 819744752580083736) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 8264952076524132401176) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 14966784056) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 134154512400466) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147990677) (lf 819754099167117364) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 8265069172313467502620) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1044942872669577284) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 51129505521677) (lf 136353133387896) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 927853685638807606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 9002857859474782650376) (lf 1925227) (lf 1925227)) (lf 3326269))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 1515657) (lf 112163608395792) (lf 1515657) (lf 1515657)) (node (lf 43435743043599) (lf 882780300131205128) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 11409260586) (lf 16980549861) (lf 16980549861))) (node (node (lf 113259295359110) (lf 1116999920173121560) (lf 113259295359110) (lf 113259295359110)) (node (lf 101716973740181) (lf 9150485864056349065240) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868569) (lf 1564764) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 8707709977384637136946) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 927851479636181038) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1062960569982378058) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 6936696433977169445004) (lf 1135024766928781398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486189767) (lf 1117004870257147962) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 963853888912556048) (lf 1269911) (lf 1269911)) (node (lf 7047028745) (lf 9298122893429356281928) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803497552822404) (lf 107212584452112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906349197) (lf 1135024762163740688) (lf 15906349197) (lf 15906349197)) (node (lf 794641) (lf 891817738975625228) (lf 794641) (lf 794641)) (node (lf 16577650871) (lf 134152767569976) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 6862999529118679597084) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 1004403883919212594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 8707746011679214305340) (lf 2105595) (lf 2105595))) (node (node (lf 10805780629) (lf 1008913531397734458) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 8264961099116549947444) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008067021611204) (lf 6789068426640514777096) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 98959536537616) (lf 6509830169) (lf 6509830169)) (node (lf 120410416455883) (lf 1117012568046501978) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 828743701471100948) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 119857706909712) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 9297861658262689251352) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728661) (lf 909808494965243924) (lf 1728661) (lf 1728661)) (node (lf 17249018101) (lf 115462009143366) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516071190675) (lf 113262784528430) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 7600959364060951412764) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 1099000916973879352) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 1062977062656868444) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 1117002671837872200) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 8265069185507607035956) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326259))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 1008905279020367888) (lf 56628003266567) (lf 56628003266567)) (node (lf 130305886822541) (lf 9298276025712291807322) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028083) (lf 108862791794726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472325) (lf 900809545872900120) (lf 13758472325) (lf 13758472325)) (node (lf 33538661834773) (lf 7600878297068635340824) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650887) (lf 13154902084) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 129757942218856) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 900827139937992756) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 9150548916650155622428) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1004418178912763974) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490495621) (lf 1117004869988712502) (lf 13490495621) (lf 13490495621)) (node (lf 8255266891) (lf 7453376393276635529224) (lf 8255266891) (lf 8255266891)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1004413776705437704) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298276040563618513076) (lf 101167015591986) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 107212853067804) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322573461) (lf 981896879154085912) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040009) (lf 15570108511) (lf 2040009) (lf 2040009)) (node (lf 14020088513050138345532) (lf 846777891189915704) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1253401) (lf 981891933365026870) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1117002666804314158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1044950575089516626) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 846763051944411276) (lf 1117012567442522202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486173319) (lf 9298167921729048674362) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127639757) (lf 101164465455116) (lf 139104127639757) (lf 139104127639757)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 1237135) (lf 1134990677302771728) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 9150593976835685220424) (lf 15638012103) (lf 15638012103)) (node (lf 893033) (lf 103364025614356) (lf 893033) (lf 893033))) (node (node (lf 5033271307) (lf 98966985670672) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563759878158) (lf 1117015860944044048) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 50033618214931) (lf 76972190040076) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 115461338054716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15944596496403) (lf 1134996726765027356) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 8264952078723155656732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868826) (lf 945860937054306354) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105535) (lf 7453376426261984362564) (lf 2105535) (lf 2105535))) (node (node (lf 12416458905) (lf 112163608395811) (lf 12416458905) (lf 12416458905)) (node (lf 12685058205) (lf 8264979113515059462196) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 113254932529168) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221707) (lf 8265105228598277226574) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315699) (lf 846758099980615700) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 136350381572112) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 981868287690653720) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007237) (lf 1099000914557960212) (lf 2007237) (lf 2007237)) (node (lf 17249018041) (lf 134153707094086) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657349) (lf 123151745138723) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639449) (lf 9150485866255372320796) (lf 3825639449) (lf 3825639449)) (node (lf 1827035) (lf 105015977672764) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 8121032777) (lf 7231952413996934955016) (lf 8121032777) (lf 8121032777)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 112162400288784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756131049612) (lf 1004384089891045384) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104664576181) (lf 134151559610406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 927848735823216664) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 918836588765986840) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 13288333382) (lf 1761481) (lf 1761481)) (node (lf 16846250171) (lf 7305757421183091310630) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175943) (lf 981883685752750132) (lf 3691175943) (lf 3691175943)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 1044943972181205062) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 1135020368882270286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8265123229802647207990) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8560199052099731406856) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 117661435084816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 122604674056200) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 11946131506) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 878301993364799516) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 8265069170114444247064) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 15839518828) (lf 15101141145) (lf 15101141145)) (node (lf 141304224719037) (lf 7305793459875714990136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338296188949) (lf 1116999922186387510) (lf 31338296188949) (lf 31338296188949)) (node (lf 4094124085) (lf 136353133035566) (lf 4094124085) (lf 4094124085)) (node (lf 7315726437) (lf 1098993770618060882) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 778273) (lf 1135030262339436640) (lf 778273) (lf 778273)) (node (lf 8486466154191170060422) (lf 981896882375311432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 115458116829196) (lf 16980484325) (lf 16980484325)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 8191210140627507527822) (lf 900805692213133328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490495625) (lf 981897982155374670) (lf 13490495625) (lf 13490495625)) (node (lf 8255348851) (lf 115458653700116) (lf 8255348851) (lf 8255348851))) (node (node (lf 80396297311661228071944203) (lf 102265520603152) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 32439284424723) (lf 6641530511643681980440) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698602707) (lf 9932890132) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583224) (lf 134153036005436) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 29138736029701) (lf 100066497314862) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004411580903374904) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 9003056050843736145988) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 963880282359513160) (lf 3959660571) (lf 3959660571)) (node (lf 1135011022429913244) (lf 7896107282434980642868) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 136347495284752) (lf 319523) (lf 319523)) (node (lf 8634058124478226456770) (lf 9150593980134220103758) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727597867123) (lf 8560199058696801173524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206980094371930122) (lf 878287699444989976) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273753084066) (lf 6715425574329711493144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134154513055892) (lf 14966669354) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615731) (lf 134153975529546) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876933) (lf 136347495284771) (lf 10268876933) (lf 10268876933)) (node (lf 11511308765289750364184) (lf 981896879422521372) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321697) (lf 891820484734795844) (lf 6510321697) (lf 6510321697)) (lf 3285391)) (node (node (lf 1286173) (lf 119860458971226) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 918844287360761910) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 7231970428395444469768) (lf 16712016101) (lf 16712016101)) (lf 3391803))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1515687) (lf 900822184887795728) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 1004400582565707784) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028021) (lf 107763548586026) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301723143) (lf 981891931351760920) (lf 5301723143) (lf 5301723143)) (node (lf 11363716799950966136882) (lf 7600959361861928157208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950551) (lf 14966931530) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084845) (lf 828760194145517618) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893319) (lf 1135006073083625524) (lf 10268893319) (lf 10268893319)) (node (lf 11585104750433446215706) (lf 900822184887795758) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848834) (lf 8265042167208377647162) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 1062924286098636808) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 963883575726948368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647241) (lf 1099000913752653832) (lf 647241) (lf 647241)) (node (lf 7986667575) (lf 103366441533496) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 900827138327379996) (lf 3422773267) (lf 3422773267)) (node (lf 1098981675319574676) (lf 8265123213309972791320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398278219) (lf 1004403883113906214) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 8560181064089500958776) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330428896601853558792) (lf 900827140340645946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 1135024762163740718) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 129749620613212) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 188431) (lf 702645106632753168) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 7896134315027861192776) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 286725) (lf 286725)) (node (lf 1319055) (lf 900803493189845008) (lf 1319055) (lf 1319055)) (node (lf 7047028805) (lf 8043744296414825070664) (lf 7047028805) (lf 7047028805)) (node (lf 7449960527) (lf 8560136003903971360780) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268778629) (lf 100066497421366) (lf 10268778629) (lf 10268778629)) (node (lf 1548429) (lf 981902372551442448) (lf 1548429) (lf 1548429)) (node (lf 794697) (lf 765688908842614796) (lf 794697) (lf 794697)) (node (lf 16577880247) (lf 12348784696) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 900805692213280796) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 891817740988891178) (lf 50033349713947) (lf 50033349713947)) (node (lf 974943) (lf 9003074058645175894072) (lf 974943) (lf 974943))) (node (node (lf 10268893321) (lf 981886984287633466) (lf 10268893321) (lf 10268893321)) (node (lf 11658900734477227950108) (lf 1135043453861691438) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16443613413) (lf 6936606350433440595976) (lf 16443613413) (lf 16443613413)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 6509830173) (lf 1008892084880637968) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 1117010369023246422) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332403) (lf 8560054943508725055508) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476787339) (lf 113260637044752) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319406406267060242) (lf 8043483061248158040088) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 1004406080929234964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 129755526299716) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182836931262867980292) (lf 13690585123) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716380) (lf 1044940129259290680) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958079) (lf 1062964968028864594) (lf 1958079) (lf 1958079))) (node (node (lf 85232590957988797898440714) (lf 1008916278633300040) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 175925887434784) (lf 963882482523619380) (lf 175925887434784) (lf 175925887434784)) (node (lf 16577781959) (lf 115457848393736) (lf 16577781959) (lf 16577781959)) (lf 3195187))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 927840484519739408) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 9150593984532266614870) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936103172250681444) (lf 101166210285606) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758472331) (lf 878301993096364056) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286643) (lf 9150395792063801491480) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672278) (lf 12819333180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 15570108508) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925125) (lf 878301994975412276) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297241) (lf 9150512887853136592924) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 1099000917779185732) (lf 942181) (lf 942181)) (lf 3408135)) (node (node (lf 33537050976269) (lf 136353133650040) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 963882482657837110) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 7305793433487435923464) (lf 7315742795) (lf 7315742795)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1908921) (lf 927851479636181008) (lf 1908921) (lf 1908921)) (node (lf 100949364644899552838074382) (lf 1004410478170505224) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461493) (lf 127554758180906) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 1134996726496591896) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 9298059816646293913624) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843401) (lf 778332) (lf 1843401) (lf 1843401)) (node (lf 68726792364093) (lf 7231970454783723536440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 112162401181750) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 963880277192015918) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 720662262378037388) (lf 1008926174237950042) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113812943986823) (lf 1135019268766662714) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389501035) (lf 91268860657676) (lf 8389501035) (lf 8389501035)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 981868287690473488) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 8265123239698251857992) (lf 13490512069) (lf 13490512069)) (node (lf 131407344877774) (lf 93468420816916) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1138699) (lf 89620666875920) (lf 1138699) (lf 1138699)) (node (lf 129754989936780) (lf 1008926169741606928) (lf 129754989936780) (lf 129754989936780)) (node (lf 1513262256589701136) (lf 891789698409218060) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 9150697582724241866934) (lf 107764756545596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968695318) (lf 7379508363183486566428) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407855819) (lf 1004410480989077554) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 8560181066288524214332) (lf 2105591) (lf 2105591))) (node (node (lf 10268876937) (lf 1116994973108994106) (lf 10268876937) (lf 10268876937)) (node (lf 12685107357) (lf 9150404814656219037748) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 6936642379230459625480) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 270353) (lf 102258474074128) (lf 270353) (lf 270353)) (node (lf 129206509478091) (lf 1135026966556016730) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662547) (lf 7305757411287486660628) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 119859854393360) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 810731499300438040) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 945837291984273428) (lf 16443400389) (lf 16443400389)) (node (lf 16712114409) (lf 13288308806) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876947) (lf 117658683621422) (lf 10268876947) (lf 10268876947)) (node (lf 3825655833) (lf 7896107269240841109532) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 891817742196850748) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 1099005860212703324) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 1135017065582231587) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3178869) (lf 1543577607) (lf 1543577607)) (node (lf 56628540137479) (lf 1116991671687872528) (lf 56628540137479) (lf 56628540137479)) (node (lf 129756131049668) (lf 9298276029010826690656) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712114419) (lf 11140825126) (lf 16712114419) (lf 16712114419))) (node (node (lf 13758603405) (lf 900827138058944536) (lf 13758603405) (lf 13758603405)) (node (lf 64325524299827) (lf 8264961083723387158552) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430036119) (lf 13154115652) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 134155988795496) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 112162266964020) (lf 5838675991) (lf 5838675991)) (node (lf 1116994424628740248) (lf 9298122869240100470812) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942187) (lf 108864469696582) (lf 942187) (lf 942187)) (lf 3227913)) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369609413) (lf 8265069186607118663734) (lf 15369609413) (lf 15369609413)) (node (lf 8255266859) (lf 7748524298456525225992) (lf 8255266859) (lf 8255266859)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1117002666804314128) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 945830694914506760) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 103366038880306) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 810737553593761820) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 1008918476918358040) (lf 103916265447573) (lf 103916265447573)) (node (lf 1646745) (lf 15571083368) (lf 1646745) (lf 1646745)) (node (lf 139105067245805) (lf 8560136028093227171896) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 1135017065582231598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 846764701413179532) (lf 1135026963804553306) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466157489772093634) (lf 9298276008120105762874) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484331) (lf 103363488743436) (lf 16980484331) (lf 16980484331)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 1564823) (lf 85764994203664) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 9298167929425630068808) (lf 13490512009) (lf 13490512009)) (node (lf 202317522370664) (lf 107762072190996) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 2885804043) (lf 107214463729680) (lf 2885804043) (lf 2885804043)) (node (lf 1360147563759845390) (lf 1135030259721961488) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12470512453668972421186) (lf 1044912086343999500) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 12617220156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29138736029715) (lf 1135014318951071772) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669491) (lf 9297969746852769595420) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331803290) (lf 1099000916571226162) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056439) (lf 8560181070686570725444) (lf 2056439) (lf 2056439))) (node (node (lf 12416393353) (lf 112163609403464) (lf 12416393353) (lf 12416393353)) (node (lf 16980091061) (lf 9297996781644673400884) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 117653515911184) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 8560136008302017871892) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 136352529055760) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 1008889885857529880) (lf 133603213631667) (lf 133603213631667)) (node (lf 1613973) (lf 12819152934) (lf 1613973) (lf 1613973)) (node (lf 16712016057) (lf 115462277578826) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516339658901) (lf 123156241842222) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 9298059818845317169180) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 1044940129527726140) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 14698111115) (lf 113263389466702) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 7379535399074901999670) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004680) (lf 7305739390291907379208) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178809))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 12282290311) (lf 1008906378532012048) (lf 12282290311) (lf 12282290311)) (node (lf 1062962225558880396) (lf 12818907144) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662517) (lf 97867943788586) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 963859940656201752) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 9150422813661565763608) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 14966898758) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 6936804527508742930474) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659591) (lf 981891933230809140) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 9298275991627431346204) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 1062958370959122502) (lf 1925349) (lf 1925349)) (lf 3457291)) (node (node (lf 86322065875085) (lf 981902377450422358) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 9150593966940080570422) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 8560235080896750436360) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550758539) (lf 123158993305616) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998018190) (lf 1044940126038065160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896983) (lf 127555295051826) (lf 7986896983) (lf 7986896983))) (node (node (lf 1812111379) (lf 837759151358033948) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163571348) (lf 9150512885654113337368) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711950489) (lf 16376127604) (lf 16711950489) (lf 16711950489)) (node (lf 139104664527037) (lf 8560172056890246201400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 1008919572671741998) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 1099000918718709842) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 221207) (lf 1135030264486920288) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1008918480139583560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 9395994636) (lf 15906676941) (lf 15906676941)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 112160655245328) (lf 1318945) (lf 1318945)) (node (lf 15638012041) (lf 1008919579919646798) (lf 15638012041) (lf 15638012041)) (node (lf 7852679251) (lf 9932865556) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 107214866432016) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 6715317487938654404632) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 14966489108) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484920) (lf 108864805060676) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 83417800140907063963435012) (lf 107214597963822) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 9150404801462079504412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1004413779926663224) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8560199086184591867974) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 963880284506996808) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 8043681235024925491252) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 103363220307976) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 138546786975760) (lf 352291) (lf 352291)) (node (lf 8043708269824413548682) (lf 9298167932724164952142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306159669) (lf 945837291782946836) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1206980094170578948) (lf 89620398587928) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929043885775664726162) (lf 7379508360984463310872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 12819251250) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 14093615186) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147957909) (lf 136350381572142) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 1008918477186793500) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348640) (lf 1004418178778546244) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293443)) (node (node (lf 15944730714125) (lf 119860459233370) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259681833026) (lf 7896107283534492270646) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638241481) (lf 7305757404690416893960) (lf 15638241481) (lf 15638241481)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 112162668757008) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 1004403881100640264) (lf 7449731143) (lf 7449731143)) (node (lf 16712114405) (lf 108863060230186) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 1008895936929988632) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255833) (lf 14094426194) (lf 15101255833) (lf 15101255833)) (node (lf 68727732084797) (lf 8707691962986127622194) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282175639) (lf 1135014320561684532) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 112162668757038) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 111057050501194) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 103914654638229) (lf 1117010366271782998) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 1098953083654471688) (lf 16846250187) (lf 16846250187)) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548459) (lf 981897974504865808) (lf 1548459) (lf 1548459)) (node (lf 5302198289) (lf 666609717040283660) (lf 5302198289) (lf 5302198289)) (node (lf 16712130803) (lf 107764488110136) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 112161126055964) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675520925844) (lf 9298140881439586730008) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 67626206978131) (lf 1004413778718703654) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606910140) (lf 9002902921859335503928) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10330428900450345598984) (lf 112162669617210) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094074909) (lf 1008926169741606958) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 134155384815708) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 778263) (lf 83565970915344) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 8043708267617806041160) (lf 40136939708425) (lf 40136939708425)) (node (lf 909419) (lf 6936777489418304241676) (lf 909419) (lf 909419)) (lf 3162451))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 1564833) (lf 112160386777104) (lf 1564833) (lf 1564833)) (node (lf 4899512329) (lf 8265105225299742343240) (lf 4899512329) (lf 4899512329)) (node (lf 7449731119) (lf 1044912086343974924) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490004101) (lf 123156241842243) (lf 13490004101) (lf 13490004101)) (node (lf 1941693) (lf 1008923970718318608) (lf 1941693) (lf 1941693)) (node (lf 6510157841) (lf 1004403881369075724) (lf 6510157841) (lf 6510157841)) (node (lf 16577781975) (lf 127555697705016) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 981874339434151964) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1008892084880785436) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 1004418177033715754) (lf 67626072694811) (lf 67626072694811)) (node (lf 909407) (lf 7305793462074738245692) (lf 909407) (lf 909407))) (node (node (lf 12416393367) (lf 981891933633462330) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 6863008549512073887796) (lf 12685107381) (lf 12685107381)) (node (lf 15906676933) (lf 630578720796672008) (lf 15906676933) (lf 15906676933)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 2214797329) (lf 1116978477548142608) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1135024767532761174) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 801722103706828820) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 117658683621392) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 8264843990133075312664) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728709) (lf 1004410478975811604) (lf 1728709) (lf 1728709)) (node (lf 16712130745) (lf 134153572876356) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931263069331460) (lf 13691543598) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1062972119954849848) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 8707908153360427843666) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008916280780783688) (lf 10537361555) (lf 10537361555)) (node (lf 21475328032) (lf 1008918478797406260) (lf 21475328032) (lf 21475328032)) (node (lf 16577781927) (lf 9127559176) (lf 16577781927) (lf 16577781927)) (lf 3227955))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368103) (lf 963869282075574288) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316468) (lf 103365233573926) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537246853) (lf 837759151089598488) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579221) (lf 7379517368183718068248) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 12617244732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 15838576732) (lf 16980599019) (lf 16980599019))) (node (node (lf 6641530511650192507012) (lf 837768497676632116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 8043744272225569259548) (lf 12416622745) (lf 12416622745)) (node (lf 827459) (lf 1004413780866187334) (lf 827459) (lf 827459)) (lf 3457287)) (node (node (lf 51129237020685) (lf 138552156643452) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758963909) (lf 981896881167351862) (lf 13758963909) (lf 13758963909)) (node (lf 7315742763) (lf 8560172030501967134728) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 1908873) (lf 963880277192015888) (lf 1908873) (lf 1908873)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 129753781469226) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 1135014318682636312) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 927853683625541656) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 1826908) (lf 2040033) (lf 2040033)) (node (lf 14020088513050675347516) (lf 7305757431078695960632) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429905047) (lf 963870386754863158) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 981894675969933358) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 115455097012306) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 846764701413228692) (lf 1008926176385433690) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 93467883945996) (lf 8389501029) (lf 8389501029)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 1564827) (lf 1008889885857349648) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 9150566955237920948296) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 97866467393556) (lf 7449976937) (lf 7449976937))) (node (node (lf 1812045835) (lf 107212852920336) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 1117012562409111568) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 909804096918732812) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 108864268189756) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1116982328255512604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968597014) (lf 918833290499489820) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126021967331868874) (lf 891817741525762098) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105583) (lf 1044938474623041596) (lf 2105583) (lf 2105583))) (node (node (lf 12416393365) (lf 1135009371618508858) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 7379535397975390371892) (lf 16980091067) (lf 16980091067)) (node (lf 7449944167) (lf 7231790284410349322248) (lf 7449944167) (lf 7449944167)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 794657) (lf 109955994992656) (lf 794657) (lf 794657)) (node (lf 113813212455051) (lf 1117015866581385312) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662515) (lf 7453331363877431509012) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 123156241842192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 900803493190025240) (lf 133603213615283) (lf 133603213615283)) (node (lf 14161584277) (lf 1062930883168428052) (lf 14161584277) (lf 14161584277)) (node (lf 16712114361) (lf 127556637229126) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312403) (lf 117660831105070) (lf 10537312403) (lf 10537312403)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 891816086688284732) (lf 778319) (lf 778319)) (node (lf 141304157634784) (lf 9003074085033454960744) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550627475) (lf 1135017068199903304) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 8265123228703135580212) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 6936777487219280986120) (lf 8121032807) (lf 8121032807)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1135006070465789968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 1564767) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905641320629) (lf 127554489745446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918820095354028164) (lf 112161126023192) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 9150404799263056248856) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 14966882372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 134156257230956) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 963869287243235380) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 108858027245638) (lf 876579) (lf 876579)) (lf 3260681)) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13758931077) (lf 9150512902146787754038) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 891787499184635912) (lf 7181262891) (lf 7181262891)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1135017065582231568) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 1004418174752014344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147507) (lf 107764085456946) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702859493557) (lf 1117004867975446552) (lf 134702859493557) (lf 134702859493557)) (node (lf 2039961) (lf 15839256684) (lf 2039961) (lf 2039961)) (node (lf 139105067245757) (lf 8707709980683172020280) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759301653) (lf 1008913531129298998) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 117661435084846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 1062964968028889170) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 927853686846767176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726093) (lf 107761535320076) (lf 15906726093) (lf 15906726093)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 1826967) (lf 810733698323546128) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 9298276015816687157320) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 108861583835156) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 100066497314832) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 1135043453861691408) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 1062926485121916940) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1693419988264583272) (lf 127555966140476) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15944596496389) (lf 98966985670702) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 7379517370382741323804) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 1044942872669552708) (lf 2056431) (lf 2056431))) (node (node (lf 6789122479188201341064) (lf 927851485340483656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139100905971869) (lf 918844287226544180) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 93467615510536) (lf 6912794663) (lf 6912794663)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 123156108116120) (lf 119852807602192) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410416439435) (lf 9298122896727891165262) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224480056519836713138) (lf 8560172037099036901396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 138549404860432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 1116976278525034520) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007189) (lf 14966636582) (lf 2007189) (lf 2007189)) (node (lf 9445854497302812360888) (lf 13556744266) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537345173) (lf 123151745310766) (lf 10537345173) (lf 10537345173)) (node (lf 66524279119897) (lf 927853683893977116) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 1098981670956818492) (lf 1827023) (lf 1827023)) (lf 3219847)) (node (node (lf 14698373275) (lf 117661435715670) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 918836590779252790) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 8560117987306438590472) (lf 16712016103) (lf 16712016103)) (lf 3309881))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 15503646887) (lf 1116992771199516688) (lf 15503646887) (lf 15503646887)) (node (lf 129756131000460) (lf 9127583752) (lf 129756131000460) (lf 129756131000460)) (node (lf 139104933028069) (lf 101166478721066) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723147) (lf 963877532842246168) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 9297996766251510611992) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761433) (lf 13557555274) (lf 1761433) (lf 1761433)) (node (lf 9298289549712696230074) (lf 6936804531906789441586) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 1008905283517022260) (lf 5838921751) (lf 5838921751)) (node (lf 67623924883483) (lf 837768490630152238) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 103914386186389) (lf 981902379597906006) (lf 103914386186389) (lf 103914386186389)) (node (lf 47834057990151) (lf 918844287629197370) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 8707809033486695284744) (lf 15906726091) (lf 15906726091)) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 136353133035536) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 1044909887320743944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 129754318340146) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 878304192388087836) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520925874) (lf 8043744270026546003992) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253129368) (lf 16375513183) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153060609606975724) (lf 8707746009480191049784) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 1117005965339246638) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 127556167467100) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 221199) (lf 1135043456478969976) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 1117004871196672072) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 127552744914956) (lf 16980484301) (lf 16980484301)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 927827290380009488) (lf 2214830105) (lf 2214830105)) (node (lf 1044945627757707400) (lf 1117005970976735310) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 127553281785876) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 109962102112272) (lf 10403029131) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 6862891440528599253016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16309248211) (lf 1004400583371014164) (lf 16309248211) (lf 16309248211)) (node (lf 1693419988130267192) (lf 115461874925636) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10182728842672787832836) (lf 102265520603182) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 7379535384781250838556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 945860937456959544) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 8560235114981610897478) (lf 2023647) (lf 2023647))) (node (node (lf 3959644171) (lf 981894680869027912) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 8265042163909842763828) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 819754091852234768) (lf 417827) (lf 417827)) (node (lf 8634004080183119200394) (lf 8265123247394833252438) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867061) (lf 1044916484390486036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094371930116) (lf 107212584632344) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061900174174208146) (lf 918833290231054360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 14966734898) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 127557442535506) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626117) (lf 136352529055790) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 1117004868243882012) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821409) (lf 107758515617860) (lf 17248821409) (lf 17248821409)) (lf 3318163)) (node (node (lf 33537051025429) (lf 123158993854560) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459205866317692932) (lf 8265042165009354391606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016073) (lf 846751502910849032) (lf 16712016073) (lf 16712016073)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 963872580610506768) (lf 1908903) (lf 1908903)) (node (lf 5302181903) (lf 846751503112175624) (lf 5302181903) (lf 5302181903)) (node (lf 136905641205941) (lf 111062083518506) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136852) (lf 8043681219631762702360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711868617) (lf 14093639762) (lf 16711868617) (lf 16711868617)) (node (lf 68727329366109) (lf 9002839868166017318962) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 1008908577555300398) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 122609103241290) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 103914654638221) (lf 1117010368419266646) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821732469624815622) (lf 9298059835337991585850) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 9740205143286557491204) (lf 10939293712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400973) (lf 1008919572671741968) (lf 1400973) (lf 1400973)) (node (lf 794703) (lf 12818939916) (lf 794703) (lf 794703)) (node (lf 16712130791) (lf 108863999754296) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 9150593950447406153752) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 1004418176765280294) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703804) (lf 1062950674377703480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10330428900450345582600) (lf 927843788759089210) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107765) (lf 1117012562409111598) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 1062977062656868447) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 10551960966120767406094) (lf 810731499300257808) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047028807) (lf 8265069196502723313736) (lf 7047028807) (lf 7047028807)) (node (lf 909415) (lf 6936804511016068513804) (lf 909415) (lf 909415)) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p30190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d43dc47af90ea1eba417c84510a520664228818834b215c0d2481790ae205a3fdc8570ff51fbe42b87ee8eb7215c3ad47f990ce1fe23c2c8650f091cc643287308ffb21943fe470990fa1c22416c8770e1120ae43d8708905321e4384478990e61c222e8c8390ba1154641685508f0f20ac2a84785905215423c1c8310aa11e06417855083ff1e1c0ff47798f0a07fa3aac78903fd1d1e3c181fe8e8b1e040ff41a58ef2069204dc7550135016e3a2805a8e831d1c02d400d8e82003239ec73d00191ce639c800c8e6b1cd400647318e620032800c457088114262958508898b14b426244c38a5a130a263c52d098d1196297846488470ebc2114427875e109a24cc3b109313f8e2998fe29fff08bc29e4d8d873a36323c5c5330f153e861db8fa09f5318d47d44f93876e3e4a7b6c3ab1ed93dae1228f6a9f2f0edc7cb4f8787663e1a7b2c3b31ec93e462998f9082070e7408144778a6e11da1e8c3b307a1143e299850e88870edc221443d876e10f221dc3b708753d3e1228f4e88e314dc238446f8a6e11ba23ac53708e90c761cf831c86430e7c1904323873e0c8a1b7c39d06dd0da61ce836886cf0e741b342598482096215cc24505710af612282bc894b0ee425243f3876a0fca267c535099d0c6e1cf831a863f0e7c18f42c1848a0b0215dc24505750afe12282be84f7090c13d43f1876a0fc21f6c3b507d90fbe1da83ee887f0edc21f4441876e110228bc5330a2d144e29985128a2314cc28845158a6614527a3c3b71e8d1506298854087eb0ed41fa41ed848a07b27b7c39f1edd3ff62c0866a8ee721743b94ffb80720f0a7fcc03901f23fde0928ff59f760f0a7f9c0f91fb93fc62af866a9fdf1ecc405c82510151ec642e87b09fdb3fa43234feb8c8e0f0c7f4c7db10a93f9e07b8fdc9fcb1db442a4fe3836a1e2a1fac06b0b520fd27f0c2450d961b1416043c387560f0a29ec5290a793f6611183751b7f066c0e8477f8fa21dfa6c8c22f1fb1363636583689b0f0e7c0ae831a90b7217442d4d859b0a36066c381c9039636026c3cd91038a361a6c2cd8d1b0a071c6df4fdf8e1a1c5437b4fdd875600e40918fbb07853f6e0d480c103c53f66294853d1f1a0e9a1b5c39d06d53f5e100820b032d1e762e380910aa209c441887c50f39169e7ea82310416079a2d1c5a70b461c9a150c23f05413f56118819697c72cfc1ba8be29ef3171c11e8f788ea3164402885b500fe20dc40d87509fa7034c14a4fd18b2a1884184855104a21d0c418436d873a0db27e7c39d0d960db27e6c1ab03d13f2e31f86e89f9315dc2da4fc7847a02441394b8d881215dc1e14ac58b8e08f40488f7d04e63d743ab4abb9e9a2aec196833917192aee7a68ac5065e2aea7e0c39d0c5618bc1b7473f875e173c39f8fc09f8b00dc1e24fc3873a18ac31783689f8308f404c8272878b15ec1e247338af6171c1d5823d012200dc39947db90361f6a3b6c81b0ed93efe2c286f50cd53ef61d581c71eda3e147ddc7dd0edf1f143b74fb984661c6638c870b0a813ede2ae855f0dad3ed630180d305250f061d5857b07813ece0768a749efb02447be4f7b8af23dea7d8c7a30ec93ebe04c82708f4721943d14fad9d4a15e47534fab8ade192c2fc4fa9821a129203dc033078201ec7d3c74b0fa93e9601983c09f4700ac0ad82b7063d3e860d681a908793e7e245847f14e13e763e3879f90ea1e7a3bdc86d0ef53e6e36386c50add3e662ed860c9f2f028c21f4f958d921bf27c9c0a308813e46366849f0a253e3e1cc86fe9f1b1f34411c82510453e2e11783a89f131b0c0d183589f0f01141e841ed8c6a043415e41eb83d608040f64f798aa23de42f44f85859e03dc092474b90ce1d2a7c1c03b019d3e060bc8f7f900e21d43b84f7d805e03b405c43bd87560ef27bdc6e10bd13de641d886510513dde36f86489eeb0eac1e24f73878217a47b8c7d7107b215c41e47958dc2192239dc73b10a61922399c2730f2a1ccc3e983c49edf1a2c0b3831e8fd71fac43287d29edb15f401c83c49ed718cc36a82be9ed303e40924f678762187407c84988ed721143b546a18d421aa43934f6580860f427b1c17d10671a743c9c775104a21823c5c6c90a251a9635286b10e4d040e3698368800b001400187928203040c080821a8e0316d4419878a8dff1bfc38587008f27187c15044738a6e11ca3a1c7430f253d863c887e790361f9a7afc8650fd51f7e39987de906721944194e5f8b8e171472f4f5d90ca1e527adc6df0bd13d6637285e89eab171c7aa48018e7620027abc59107b920d62da87378e6e20d23f0c7370fc11e963f788570ffd1e363c688670f493d5641d85e88e7f109439f879a8fe70a14746473f8e7e1fca3cbc78d10ce1e5a7a9c8650f151e9e3d3879990ae1e620b0c16102ca00aa0adc16302be00aa0acc15b02b200aa7a8c7b910ea21a27a7c2e3020a0af27a6c335064e0ccc5674f4b8406082c0f44f4983560ad41b34f47835206b42204f458aea1a543224f43840a08340f44f3f8482157c15a82589e7b3cec79e8f3f1d353cee79d82d3058a39e27a0c7130e1606ac1b54f3f859239b279ece7b1e773a2c1668e6a9e733bb43098eee9e6f2fd42458a629e6b0ccc19a88e2877f0eac1df4f339e663cd40178de09e6b3624799c031006a360a798c22f0749) (ReplayFast.packedGroup 6 0x2f1665a9133040e083c5e284ed1f0e3d9489a84d709d207946108bf11846097c59c8c8b0a3644da5e2ccb5226608541cf8721094e12d425984cf178a2ba4196825f04b63282645cc8b227232a2650cd251a3e328468c8d290806164407c80510c3a0f7c24b913f90021f9289ec52f01ba07fa89dc32f140144e60e38d4ca26f100c6bb51358e36083c2538512a2670e7c898c5a900d6096221ec39f087610f42ae801904b144be2eb8f92a25b1b64324512b811644a600c80cea24f41640e851258b220f6a891c4c92243018c1f9511f8132173c213511d8c2e126288dc39d073e446608686350581445e2eb85f8a22b00fc1e85113850a0bf2888c58308323d92887c44b07a1443636c85f8a217048c7f28646a21318bc15d510786ea2e52882c0910179440e2e38fc6a2030e7c0c786af06992c2e5858377162943fe347834ca1fb100c2c8805107bd43ee389872109661ada87cc3fb0b223f2287bc7db1ee943d62ce83f2a1e70e7c878cb89065a2af2877c82f0c8d3fbe7f784c6a1db0dfc1d250eb8d7e1e22847c205041a423a874c37f06ee2e3a873c37702ae19ec14c8327061a0e943d787c6a1cb43945ff848314d54396245847f14c941163199044a1c71afc37550e1809e00cc03f8fa7077d437e338814d045605e43b88775100e2184263869d07a616b420f50dd836e1b5428950db846a418286cc19b0d7e0d6286bc689064543561e384baa1a7053433884c4a1a31eec41650cf852e18e417d502386f6408a866c15b00560aa418f50cb8952133a864c5b31769431e198814b0ce60c3a862cf0f1c6b38140e38e34a187059c26750c18a322aaa85fc22b02f942f6338869aa17708a41bf8333074942e61ce81ab043530060d5836c95032a04244848318012a06540847b14d9414e03b905295272a4c245848318752a4e549847f150142de0d4900381be400a841c157210542d6061842f089d42ce2458c12a1630b0c8458f3ca15f0d6c834c7bb0f91414683483c287230e4482850ad845e0e9a810c6c32041417e82b90ab019a417a855d0ad14ed417e82b90ab20be42b62458c2ea157417c53b50a9864e295a82fc39920bd429e0c7818d04d142961168fb50f3e40763e383a89f5f0f1c364842b17423ebc287844d041a127c2f5901d08e11ece0ab867b03fe1ecc18650a3825a04ec0155097a12e06c415c50a18b0a19aa84fc04f04a1427603b817ca12f07b484b82baa137046410f81d0a1331af43755075a0ea074284bc6330a25425638a8f6b063d424e01e808aa12303341c68fcca11f03340f1508d85323e22845c10505713d5e29e8f570dd1422624d87150a25421e1dc83b70a2142160d581e6a10719ec18650818036051a83fc42b20f541f60ab867b10f541ee385870f0a2a41e61068472a0ef1dfc0e950758efa1efa811c19b0d7e408c0e950738ee61d1a838c7b90e8a0d640a48297063d41be1068514a0db02e4835c7610fb941a62da90678e6e1f52832c0cd1f9940be81783a8a0c700f45c6802aa00f1dcc5d8c7cb07512e863649006949b29342458ba1176141863958540a0bf17dc0f586ff0972115a82ec3a720b7074c82cc77d0f99142e39f850aa0af1cac80c5039833640e282ac1a7035200aa81cc37b2071414e0a5817ca0a306ac7e7504f834e04bc0f3504d8e1a1c5437e504b8bd241263b08842a08f1a0c39350458c621c9a821c6070525410601b80bca07f0e041d3503d8d961cac37e503b833640e635f835aa06f0e9c375903590621f22094c133025200aa5d0c489174140ce1098196a0630e94817cf8502f940b60ad8320a0571b5428b50298cf6055c263502782ba0c7a5d0c4e5174140963b98178a0471bac3bfc77f10e140860d1850aa03f0574190501d87c615ba80dc14d02f940661198540a02f16742375015835a1452809c42b2023126c287500f8b520fca806c3c71f49402e0ce851d20131af4285500788561452802c231026e0792801c42f015d3f4611183a69f7b0f1c22b4faf8be2198c37b4fab8e621d940914fa5850e3e8e142845690971f3c4254f858eea1f327bbc4d107e53dce40087d89eb7002c05e4f579062207a7a4c7db0f012e3602e805f043521f639e878090f707fc41548798afa3faa43bc51f0a7921d60868635057d21ce37485790dd51e7611e879c90db0e7c7d1486b8b0a3eaa433c3ab1ee5219611d8fd08ea3100c3a8407b875601ea42ec5791eed215e2bc8f5a90a700cc5c6473f81321cfa1e2c3ab078921261d58fa4908f00e47de48458b9e3eba412c3ad1ead206e01c8f84853f08fc14f4273847a09ca138c23d04e110a61d7842890230e7c7a443db875a0f6a1efc3ad07bd094611d8250849f08ec12742538476094a212c3af08490a9611f82a4854708fc15147d180720efa24bc3b1092d0f761d683dc892b0ec424a450b8a56142a3aac7d10ea91f3e3e887ce8f831f443e047778fa21dda0ffc82503fd1df6412877c8fef20943fb47c5904a20423b1c8250ec51dd64128774801b1f1400647c38f8a1f0a3b0c7c50ec11d4e3e287528f571f143d5473d90361cf23afc81b0ebd200e40d88028137212404d474190921d0241cc849108d1eb642e87ac9013217440445d190da1742418c86d10d52036436880c8f7721b43dd478990ea1e223a2c8750e89201e43a88068f73)) (q (ReplayFast.packedGroup 6 0x457e2b280a11972171c88d8cdd0c3a0b0c8af8c9905ce3314428c6e10c92214441e8f7aa2bf446c66e861d0586455442a86490dc245761428cc4972b446c665839d073e0ae484582bb01e2008464c85650c5e09ec67a8cb9172a0a2c8ae8ce30dbe33ba8aec28b19de171c8add155179721042f44b9599ea33746658c99198a2f2c5ca9159851233ba5e5c71b0e260a2437c4b9580720e7416b86e10f2a2e5442a83751795151e2a3857d1995151e88d839d073e332c67a862f05820aec17580f119ba326401c85770af615142a3843d04760e741cf862f05820aec00d82c305d233146748c7f19de176465c91570eca1ff424b8499097a13e46928cd701321cc4027805918aa33442ce841707e5455e09281c919c545563ed8f6ca2a7157c2ab85c0a25700ec89551518c5e0ba415d4d7381e235ca8a7c57f0b814536027817500f11e5630e879481430e74050514b881221228a4c6950c8d451e009801b011543e60098021019d3496224912e8bb30e742ec80a0996b171c42b4c61812613ec2134bc380a2116c1ee443d9786318421e8cb51a4a451c12e91429a4b318465a8c7f005e3492630c43d18c243e45e191479996112c67750f9a1f233bc5e1cbc32267184c67450f9a1f20a0465c50f998c22f0c21e8cb5226633a46688ccb18fe11140488cd707fe116c2e784250fda1f8441280511a4935ae3cd875f220931865e18ce90aee32d4899825d18c20f0c3ea87370fba1d4c12d8cd118aa330487c8d1f0d2a05d46b58cf4a28b03e4091443d996a097c21e5143806631528a0c56504f544e635685c09ae703e41ce839f22360b043178d72a26f03dc07c8cbd223633723f3c03307863e9c03e47818fce1e027f5c68f1fd543fe3e983c28fcb1cec3f250f380661f743ea87530e6e01fc633c3311f9131861fd840918cd10f621e8c61203b33a42bb8cca98c310f46308cb48e8f1ec43a34fef8aba17e27a4c2fd1a9a0bda6bbc0ff0e6135361ce839f1a5304141604c698f2605e2630cc6918c2332c674913319a20fec1cf8d2918aa018413082591982154c2ae8d4d106e1f6c1de4d4da1f21a5467a86670bf134a62c8805107f60eac42987d30fbe0f743ee87530066120c03e4c6998c231a46658d4d1a5213bc6308c691996353469486af18c231a4899825d19a2332c67483fb1982107c8794d29873e34a455d834d198134a6634913319a2332c67483fb1a5232f40b58fe71ad712dc64c4d4da266334467483fb1a5232f41cf8cf51a9a293434a8cc1069a05ac0c78fe719313536389872104b61ada68fc05100fd32862b2866a98d3332c1618d2922660e7c6748cd1197a0fec6508cc104c2315401980511a3e33d430f82cf059a32646628c690db20f0c3ee87d90ea620bc03f86451a7305ac87f4c69873a0e6c0dd81e1050631fc6348cb89a3f44cc66882c31a5232f467483fb194233048808c9905960a1c6624d1989623372650c2c3073a0b2416382c519ea326466286f5073606ec0f0828318fe32e401b8c69878641ac8824c61999631848998c6919a232846774d138e6e43e2650cce90c3e097462a8c4f0b2208fc1d58ca119ae344c65c85c71a321e02634cc6119d244cc6688cbd19de446c1fd859107560e741cf8cdd0c3a31a412c855d0abe0b04010810504f6326465c8039047a171c7a483c298d30fec1d5839d073e012400c801b00c20b0462a856510a609ec3e98cb9047a31a2630c39d073e347c6748c61197a34e400d82c10c5e33d269ccd39197a35346654d6180a205d403f4d4d873a0e7c12c855f0582041407882c319ea32641728fdd198205d46924d39997a34a61ce839f05760ae42af801b04b131868998d291a72100c6304d29a2660fec2048d289a3f347c67440a1814209ea6a4c0910171318612e8c609a5309746334d1f9a3e349612e8c549a3f44cc6688ccb189e33bc6508d1f19ad32860198591080601441d6823f0b8a0f0c3e987dd0faa1f7c3c287531941347e0198c4f0b22100c02883ad047e344c65c85c71a3220dc3c085b50c4e1894310860f1056202c1e187d30fba1f7c3a983df21a601fa68cc03308061f6c1e14d13873a32a62ef80ad04f5328639b882507be189c312862100fe16d43008c8ba1a6202c4154c698b220eb4645443d996a44cc21e85710b0616242c3839f0aa609641ce85550032155c00d82c119d233441ce827b197216441d6823d19ea33bc65e8c69096a171c3c28c9919c62134167885c99171f7c3c288250b9e171c22c843f1ac131a630f861d094e344a60fc5c70f092f0e12f8cb48f43003c1e8443d8f42307c27687a1183e1e8465a91330836319c10c872508ea44d427584e5087a2f0c6344c1f87a200fc62a4bcb8eda04925e3c5cf08492f16577832d17952bae16182ba8f4332d48998725043211d43d0913508791e863d08bc5196a44cc1cf84a709da44d427584e519ae2f0c6a68d4909f62bac6158bc7029a431c3388fee978732d489982190e4a11d422d839f183a2f0c60f8ae704560cbc86387af20391e865e28cb522660e743928219040e083c1cf8f871eca0f440078011094e44d412c81e50aba167c220847719ae322c6508bd716c22eec5f98b2917de055c0d182230c0e037489e87a10529322e103820f03ca35346a48c8b09f62cea650c3d50806306c6b584fb1aed) (ReplayFast.packedGroup 6 0x18bc08282eb057d45ce0e580bca2e31f743b080bca2df441483583c4a2db00ec045516b8d2e45a642d8828a077434403e481380b2165c1ee480f8c3a3f947b447c1822212ea129c61f0ede15f41d582cf103603dc3248647043e06743b482a305421474284837b0296203c40987b10f821d5486382532075459e2c687848e771cec3ec51659a321f728b1c5330a6e02b42ef8442a2c318bc15f4463898212fc231846110f5036e06b80db0e61457e29a85331f51456633386fa9fcb3f943244b01863e0c841558afd84ae15ba27cc4f916022bec28f8afc9603146c28e8b00a087037482151579f5212ea8aac321057544fe20a8aa4a2373eec08f50d18eb61d32860c6c321a2423281ad0350dd1041e08384a48f57187c07b83c30fa61f743ec87a30ede1eaa7d4c3b91f51403e29985371b2b175c21d4aa580c60fba42bc671029a0ce41d487cb0ee6202442d817d0f4f131c201869c8f4b1b540db836c8f331af481b479586e60b3c7c447698c4a1afc151474180d6403a27ccaa521822a9a06cc3410641016e01f80450026004424783cb079e455c30e805b1b1203e406c82c322ba0b5c6ce8da7038e1d0415f86330ed2368c22084f90a2612647a387ff102e287459484870a451da601f80451b1218740168421227d1d066d3848f06ba43746cb84411b4613ec2e784990f4a318206cc03f008a362401680d90eda3da41ecc1c71b4d036601f80d91b56187442a885d1b4d036601f80451b1203e430e83cf005a004406c8da3088213e424c88050ede0f6206cc03f008a362401680d887b3446c1438d9c84970ffc412405b807e011402d80f91b11016e8ab803f00b6170c30e8da304961ffc3f78c611b4d092e01f849909f6369a06cd1551b4d016e2e1861d079600fc022802d001e0ec42eb85df0e820a5c6c48dab1b2e03e42bc823d01221e543cc8fc704e2036402d878481b300fc41d876880b70ec43fe87310932125c0aa80d904960f647c487bb00b51d060078013005a011401f83cb1b2a177c2eb85c30c3a315c6c48dab1b2e366407c8579047a02443d383530f3209c43a0883d0ed3215c6d3474181f218741d887ff0ed21e1c39c84971ed2055406c824b07b207043a047998aba170c1d8879b0f32200c39e8787092e12f41ec91588f4f0a8c3d391029b2b36548aecd99059e36226cac2c30bbe175c2b2855d0c3a0ec415f82bd069e36246d58d9701f20b5411e80912206366c3cd831110061cf46ca849700b212f48acc3f31b41455e01f8daca2ab024c07c81c709f604943b28f5f0ffa109c8a1c54d09311de62ce83f08ebb1dac3ae47418e821de289fc0f91b46369c04981c709f6126440287ff0ec21fbc40b80b7084644f624085228f530a7c40187a8a25f125c00483dea2370b5c0e28f68a2031b24287443f8bae10fa87bc5df0881417604980b89fd7064c0c3821a9fbb1b7c2904fb18b22100c02883dc978716442018bc28f2b0b5c3ca81c510aa1db47b44d73893244fc4124d4d8b26427a68cc76f02452e1e05580ad06d92d5e34590c290a309d40d983668f5720bc151881b06f619222ecc3a50a8f028434d4545a07e1d143e344b18446417214fc0ff0c4e1262124d13d105502863e78862800b151c65e8ccb18fe0014660829f0142151464c8cc5059603dc66583ab087a0e741cf84b119720d445ab8b8704920994131901d19d2315420488531fba1f540b58737069a1a3c2da44b1998a0b2c07b84b08a8b151c6658c7f000a0a7c0508cc1197a151466282cd220233d22a2c547197a151430f86271a3233d22a2c29f0a8e332c63f8005198202841cf826519d2098c62a8409228640740c79101069a3fac67a40a1998a330465e82c30a8a32641788cf50afa187c3d58cb90bb2028467785c310a12ede417883e8f5733041788cf50c3e15f41618cc5176e000c3d5864921ee21525dbc3510c3e0a8c3d1884d0c921eae3718ce28a8b151465e478385461eac3c14b958d361d0e43187cf0751151607b82c30e8615148ac4743998a0b0c07b84b119720d4401c82a30f521db48ab44b18bb233bc2bd911a853f0a1463f425384760254029800c81372c641ba8bb6800b32f421e830118fe1c6c10780050a8a15ec2be8cef19ea176465c825301360ce414f8c990962337407f916119c6144c150912f0f52335c401845f89f6126214fc0f70072048c7d882a08137176465c809b06a20a2c662409b873a0e7c5c386611771001665e809b18fe0014129c2c522b9001664c800501fe067e2558cdc800b32640cf9143096e33d421e83010c3e00143d1884d0c8e1a541338ce8833f10f418084ab19ba189c15090f70f51026e65e80f700720b1c04d812302e71dac3ec8f7481370b1c01c80f7087a0c0463f8c4f02e605bc0ba8c550076067c8aa841519a2016404d419f887a01240318cd10b2e099c67483fb0e85026e21e8597075608ec1fc83c30fa61f7c7a987a30e620f74129829f033e116c22f826d01361de23a1c3c304a21d0c3ee45478a8e332c63f8b950586353467a82eb05d232646b98c9922b3446c662515582d605d40458c54a23700e47ba87dd0ede455a6a6cc7f22b2446c66e854718fe2e541618ccb22be353464c91550f2a45728aad15510a945862248ce319ae02642e784fb09321e94213515fa2be45625e5d0f71795))) (q (q (ReplayFast.packedGroup 6 0x2bfa429c8270f9e3e2a25fc61f0541117e2988533181a2cbc28f8c1087bf0b3c65f428b81f2117a130c25d196d05c6317866a81ab03542598cce81ab45dc06a8853051605dc1fd8577038600e407c83c30fba1f543b787370b6a05c408f8337024905c664181c719cd03561458c83198605dc1fd81c30aee16b402a803507861f5439b85b50fba1d4c3e987fd0fbe214c07c8639196e149c1308c5900a23ec468f83df0fce18040b68171097e42f406a885910c61d543c485070c461262429c4a919c114964038858851712a4670917715ce184c01c817707f615dc1e187d50e6e1f6440c87dd0ede1f4c3fe81c30a6616d43478cf31a4a161460d828b10a618bc33586d919b6339c50f84fb0a49306e2998d2501f2049466d8ce7143e13ec88e8fbe95cf184c0bb83fb0aee14cc1619177007203e41e187d30fba1ff43b7812519e6349466d8ce7143e45d41748cbe943f339c0e48cc890a732fc1658cc88fef13ec8a18c608fd300c46b0478385ae1e0a0bbc5350a6e05da3c1c1c90dc6203a3bbc5350a6e346c1fa8cfa838714d429b81c28d8314d429b8aa48d231d4c3f4431186220aea322c5870086443a302c23d0ae6307a2e5c3330a9f05e41ebcf850749093e07f86270f05015602a91630a9e403c2228c9d07ae32ec2e5900f088a33b4667824f0fba1f543b087371a92101410b85310e3e14dc62c818d04ba098c65b83211986120c2458593179a319c57945cba01e111467685cb0ec21f741278cce8ba3289423f8a1e8b9703b46a4454f993a33cc02a8ced22c632ec673854f096a333a2a7c5c7012215cc1d580370a0a33e42558ce11f8a1ccc3e987dd0fae0d3c3fe8761107a0bac05e85e9197e147414f4549a0ce3f2229dc6df0c8914161d58cb51ee23f12281c61d0c8d1406010814689831f743b08d48892704140a3446588b6204a230d1711ee9093e2bb824e87b7102487943d7806e333a127c4050785070e2c9859102ef32dc1fa8cd482a308bc1d48f8d1ffd037683583c281b7065427b405580aa327206bcb3f0a3630ba02ac4b50a0a45dc667805519b600dc6768577075612ac29a85270a6e024c0a88d7501ba102442980d70fa61f743ea87df1ea63d7c3a987610e6e109c21281c30a02036c6a583f519fe164c0278d4d049e43842da86730c06052c28140db8b22014423080db07bd054601b8c610fd63dd206ecced0aee12ac6378d111eea352c3e98f5f08b6109202ac4ab00aa356c2e285cf1ae20a0468340db8b6a01fc3488c8a81af00dc2bb8f750fba1d841eb40558a9a15242829177199e00dc6768577016214d429385371eea1f4c3fe81511aca0154635840901ae0a7c24a84990016002407e80db01ba33f41fa817687af039405c41c3806e070c07580b682ef02c4076844f083e298a06ec4090fa63d4c01b8d4d049e340c87980dd0f65036e29985371835035e20480370aee3dd43ea87370fa63d4c3ef85490a6a149c29b86c109fe035c7d88d4707ea33f40278d4d049e43842da87e70ce6180c0a580e501d621ea06bc6c1081200dc2bb8f750fa61f742a783ab0162149c06b83d702ee024406d43d78a6214d42278c2282ef14d429b849307ae00346a3804f07ea33f206dc605016214c4293844f17ea13ac6178691105a184c2e840d78c0a13fc36080370aee3dd43ec882f0fba1d843e987fd0fbe153428c86450d2220ac3fb80d708ca14ec26083da81af035c0bb4055a2ee05446b28505199e00dc67685771eea1f4c3fe87df0a9e15342a483ab0162149c037818d0b961b0427f8d111a8e0fec02a860507b6124c25f84c101b6113c3bb882b0a7714ec0ff47778a62149c5fa8aed09d630bc34a817b0eee1c221edc54d0a9244ba1ebc49307ae1cc20bbc0370a36350202acd111a8e063403785310a4e14dc1ed83dd098201542278c1d15ce14ec83981769a2314d429b913e8b9700dc2bb8f750fb2206441787dd0ec21f4c3fe80b10a6614dc14f84991a22002c07885cb1837113c60d45cb831a00f405885310a66172c34a8d1d05c6113c0a38c290376350624080b682a345dc0a88cf88b93102403f41518a9a1414667803719da15dc7ba87d30ffa13ec24c80f11ebe024c21187d9103220bc3ee876102a200f40c685c90b97191c1618147037644f405b45c9831a14c429a868f09ee105422d8cd482a3333c01b8ced0aee3dd43ea87370a6214d40a88c590812172c34786950b9213da2e5c5490b6905462828ccf006e33b42bb8f750fa61ff43ea87370a920fdc0a885b48b93063c661415199da1a442a685c90a4e172c415880b09f6125424c8151098e348e1e9841e9a07070c075903b016d213e41a884e8a07140c280887a9a0314d429b8d0307ea355a083c5350a66041a639c105057d141628284ab1ad1141667684b50a0a13ac6a080b1089e14c429b840518332fbc23f8bf48a0b45dc6af8ced1afa45e425a8d410aea3dd43ea87370fa61f7c68080b10a6214d429385330a6e45ec8be86951a46063c27b8c73082a113c6a8845b15ce306460d8c1d07ba053411581790a0a01548394c738a6212d4058853718e6113c7cf8fb2a2fb33b46a0917b1a0215d42da517b8a6214d41fb840909ee06346395179806e12d46a04d018a6a14dc2c985911a020fd46a85177896e3272652c287194945d627d829e85d7) (ReplayFast.packedGroup 6 0x2bf2919c5b30c2948c6117822904462a9a5f5cbeb06ee0e045914beb97d60dd45a9522f893a13da58ecb1d065a2aa2916c2c105f52fb65738bd492e725cc4714b2597da0ddc1c08b2497db2d541ba8beca34b469417e522ba4262d92914c58502e135f66be81f583ea0d62913c63f21764896050869ea4471eec7e4522180b2094290fc07702f548760a181eaa43714b4338887aa4330cdc8c24f519ea240e290bc65305f528661be837314311dfe1c1877ea42b0ddc1c08a18a42718fc116833521da028485e52118ba617e2907c38706d948362f9856ea4134824905c333066a2842904ca4d067227fa854d0a9066a0cbc51f50a9a15229328d2c387234944ee1c982f694af295c19c913a94af28441968a56a40f481c1bf8381142d481e514837d149d48161008540a3c70fa4036447988f22a0a894c00f2251462e2458a6e936b27048f189b4953b0cbc54e5173865e23124b9c32d12e51c8e39287230e3a0c8c10d918b22e5480e1c382a710a1480632982ab05ed462e39287230212462a8ffc275015d47ee8fd8b4123fb0ddc59051fba33a0dd45f251f986ee2c7a8fbcf531a9947d671082cf1ced47ce31782bca3e3350486651ef97462e7c28c8b9ca38b14b48e251ed8b0646e28f5c01d0032003c12a815b00d92ef60a6814b177921b66a0886c9e6b3cd4526833911812c9e1b9837d06fe2c9a2a7c14d0a9d47a619c83351579479e0a384baa3cb0cd45e051e388f226528f0c57b0fcd43ce1bf90f2a3b30df41bf8b54a0b7088c1be905b239d3c5e39287170e461c3c8ec4dd98b66376479183fd1e2d419e8338454a3bf027c04e821aa3bb042c1af82b8a3b70a6484151d98b4609628ebc231026a0d1c2d381e7010a02040d381a90056091417a4fc19f8219aa3d3c3390f4d3d467a890e2a3ab0524191477f8d7a14740ce877ea3a70ee486e89ee9017202c3e64c6998d21a728e8c0a11e6145fe8ae840122fd473e111837d07493c7619f8f1c8c1b157c2b2860c8f4f0534338822907020e9481887cb1012216c3d3477f83a21dfc7e551cd829619cc8d651cb866629328e4c66b1e79461608c851f2309471e19c90bb0a8f18fc2a351c58ce243aa381c2250e05093e11f824e893f127c215850ea38704648d651c18082051a8dfc1ab07120a9c1b551bd8482091418e470387061c0a8c2c21f0a7a208440f87730ef646140bc47038a3e18fc381853c90d343ac35f837b10d21ba28ddcfc906f6066c83a51b98b321702635c60b18d546de157836aa36b0ccc2a751b3893e35c22a7c22902320df42a751b18e1e1c741a4864f0d6d46be155831e9e3b0aac8134f138d86068c2844dcb9b963c742048f128e07208440f885b10621a6c3818fca9a4701bc69151a790b620c431f91a68cbf0d2432f51ad98d21a6a860c52b218146ae010801b01c546a61538f6ea343059c19150fd9c3e4684766469180a243f4348807ca34f1b9c381869aa34b0b0417c51a380c611c28d0c2cf1ce9467e1fc8ea29eff3dfc0be519d8a3e0e047c6519b84160c8a8ccc14b1af91cd63a58734898f19c4263519787ea107a8cac67306621a728c9c3c9232319a42c55073a0e605e28c7c669079a162a8c6c22902320df41eb817aa317042c10d4f018dca1b8478051898db61e223c9c17d0f261a6a8c3c167064142660859172a0ef088c406c381074907c640687c882ff067483b909882f705fc0f8817aa30b07d40e8518395b20ce45fb5031845240c28c0c2cf1c1945fe7598e17059e39c28bec03f011540ee02f84ce906719cc419903aa2bb45746d6517b845245e61d2873981421a720d2c1a50e7145d603484cd07e545ce1af82bea2e318fc34d514b8ce6052c43d513f9cfa44fc6cd51498d7a1e22872c01121c9450e6d683fd1d6544fe1fe8e7ea27b129c5ab465f8e1e1c7432f85bb0d6d44be0188d9ea23b041415e510f8202051a7c6cfff1f1a3cc23bcc04f0fcd02fe09e82fc817702fc00080ba882f105c03187789f4f3e9c42450f38c7e0cd477850e58032022a86cc10905790a8e30f80f70545430e07b84bea0d7216434d424f8762093a3d9c52d0f65419e2ed900090db15ac43648678af6219a829c5752291346e1168d1aa07f02448b9453b8af214ea81dc22720a5355e2cc8d5691af089446b500f806e3dd26a0c1631a8133f63458cfc81b3057406c4fc986f643627e2c223207d3ece1d58fc4908b08f44224f7187fe101474e4f158aee452a138c0910b8e09c26e8c42f01be11c26e3c5990b361c9a6e2c5831ec935f6339830c97fb126c6b84a7d94fa3034534848117f935d66ad90e49ae306b42894a7d94fa121c23e8c3894fb2a3423c8a7c9ad30b546d64d658ac215642e04d6180d20fba6afc20b040607926adc489090a11ec53f4d578ba615fc2b74d5180ce086a6a5cd4b14ea11f460e4d4b890e11e45384d47890a122453a4d4184aa0c8268dc3a11f3a3f4a683cd1b1a82341c1ff8dc69a83350468dc4071a3535066838dc49a4b10047574d1b8816100478a4d07880a0fe46e84d03a08a0afa67fc22902f133f625490c291af146c29e48d591aa235c2b74cfb844608b411489fa9917205c3ff4c6f86e60dd458942dd85320b72635c6090add319e215907f18c3150410082050a2a1c5c2394c1f8e1e1c5c37b4c1b844a0742573c32f065a)) (q (ReplayFast.packedGroup 6 0xfe46a14c51850633dc64584951afe200422284490fb2350c64a857d201d308629585291032134c3fc48198a5a14ac94884891509205e8dc85c10b3a11d23fccc0d0fd7122454647438e0a07cc0fe8f628b9f1c7423384ce805b33dc2be8283005a00f49468521880e31da246d243134910a62cd86830add0a0e3098cf105121fac141844f0fd633dc2ba852b0a52173c20283bd0fa61f643ef8819224a10a46a78c8d0a46072c697442999ee10142ba83bd0fa61ff424a87d50ff21484214848d1acd1486202852919ee15d41de87d9103214ac29086e30e860a1c6444743880a15d41de87d30ffa12543a180ed102e0a1c2468d30902f0a1c62f45cf85063332246c063082a14ac29685290992173c552855f085630fc25284e90026022a141c7eb1842112c22282828853324c2148c7085070a0c67b44298a5e14a424642838a5614a425a84a705061ffc24a8c911ace35646568fdd038e1fc440c8522850714ac29487ef102e31446498c8f18fa148c21481c9190a0a0c6444c51902e1fbc29585291fba35748868caa984333dc29585291842325c6bd84b5094e32bc6b781c725021252246c40b0919308667b8c210fe220047b94c218fd6111c6b184291a111fae6288c210fd5334e2ea85d70a1d32062eb856e9843315c296852918420f4427284d3184530862949283079613445fa448d81da12323f5cc51199a33c43f5803719011fae67b85750fd633642eb8c57251a0f0c3e987df224a17e41438cd319be1324295852d0a52308461186c918db1cac37d47eb851215d43f583bd0fa63d7c214828119091fae01b8fdd0fd60f0a401c80310a9173e20a9122885314bc29580990b9e10a2628c40518ae0fdc2058ccd00b70f447b2911518a2016c6364c5799ee315c2c38ce519e131b62538c6c99cb129c6728c8b19bd4a2602180ce9ee712542538d6e9aab105464dc03d2511315e6668cf7193615c462b8f73077a1f4c94587d30fbe44943098d6f1aaa13249489283089a10ac9434f73993615c41de87d30fbe3d7c8928f731fba3202948c52b0a5a14a49484c81851232027b9cf7319a534be1438d2e9ee715c464d8cd92526337c24a8f7307794a4e295852d0a521324941928708564a4660284e5187d4a1e297852d0a522fec2728c32a50714b42948bf109ca308a7eec52f0a564a0a62bccf719364a447ee8c569a1309fc6844c578ae2212462b4fdd8fb220649438fdd19c94a4694385e304ce162a947c7d307794a1e9438ceaa51b0f0c7b984948e8714bc294848d0e860ef224ac61d0a5614b424a4c8b8a5614b430e8fdd191612527eec52b0a523f7264dcc9b19994a2e30e852b0a5a1ff424a4c9b87ee101c1fc8c5719a6154c89084c919be018c2b8852b0a5a187424a88010fb23dd47b6802d19364a260c6808aa50f15fc678528581da01f2892c52f0a5a4492941c09308454a066458522a21b071c29146278a5614a43ff8817221a1482150c6270541109e2e2842680fb00bc03e43db8b26013c3e983db1ea6427a32bc48b09062eaa325c64b0cae31aa93fc39f0d021c9a87bc0ad21ed0fc603583f0a4770e5c37f480f838e203a1f8c5a907e141d670a82cf1cdd3e1682282ba9ae7066c83a90388ff7087c1108a068e871fec3eb46298c5618a4393469d845a1d0a24fc6cd093d19fe545837714bd188e1c0923a89fb08bc1d487cb10b619c434e814d0cfe16cc19c8671045e14a423f861102a20ea43e587c70ee620243c48cff098e434c31184fd01f201446b9467f86723e1233ec67f0cfa15ba93ec773213949ee3018fd2a4f3401c0bc520d8bda483285fc6710d390d161a2901e9f0b42fc7c28f8a898f0534263509d844e42723a1c743217946068c08e54a4ef0ccc8c652758bae110a939c5a50e4d371e6e385c0a4cf43a49335271a4da2904937c47b148949b62448483173149ae11683a6a4d30e4c09a81eaa4cf0dcc5ef526582ba065a931c22d244949861338265032d497e2ce85c0a4bb180c3c4525b8b661a7239cc739075149661cc830d8bee1bfa0fac7cb0f8e1ec43dc81f50619495e32c86b6a4ab199c37f41278cb604861ca86fe81ab03546764003824e000c0905253982a0e045984ef39de63bd41fc8efaa29b00c48a64fe384ea3f8a920c5e324810e2e365838aa3330cc48cc4f1d8d0a3c728d9c6cd2365461e345918688c714bc231503b80c640ea928c66705f930ae26784f6898313041e140d781ae30aa927c66705f52cde59b8b289fc706cc90746158c2a0ea2425c3511ce91856425861490af08a442b4bc781322f1a21fcfe3087d493604881c7016d492e2be8ecc9c97013c0288e4aa49315ec2bb8ecaa48f20bc922c61d0c9147361ba91cca48712144df4e379c6e101c6c94f099e1237042028dba9e13102c2038f0895970cbc5654f9988ce3e62825c03910f102e62e38091209602e2920c57b1f592cde23d8b36a39b066c258438b87160db25ecc19d03362f62779c40507fe3bca58ec33123992a7654e8b1ca47f08a491ec3390751489691283a8953b0ce454e4bed845e08a446e4ae795ce2fb419c8acca2e708a41118aa092e745cc4b9523b833a146c60d4ac9865e0ce45645173867245ca91cc14305f948de32d86b6a46b10ac23851af8c2a212c1d34b01867a46f45804afd867a46f40b39187235e) (ReplayFast.packedGroup 6 0x1614678802d0b02184c675443589122a52214c48914490286050842920fe00b421486ab091a0284315870f0e161c3438281f303fa14b42948c23137e270431c84a909ae2ff428684370a4e10d41f386690add12360508c6708521cb429684d114fe4a0c2d98c24814319fc050848d09a213a461b448d8a5214ac33f80a10a5a30fc26b833915f50286295852d0a521b3461f848d0cfe028433f874310be20e438392328e8700b431c87050d351b3633f87070a5607cc29684d10142139460285b30c29028601686390e0a07cc30980a08cff10a433f852b0a5a14a461f872d188119fe2688429005a14ac29486ab188d18ae214802d0c7218bc315867f0e5a1cac268870d0e0a14ac0f9852d1886310436685d90a5a14ac1928c37065e409c5e846cd8a5614b41b8838106ee2d1c7a08be68cff14a4315852b08521c34387802d0c5a14b461f843707c21aac259852b0a5230342968c3f005a155c2af870503e607f42e0852100de135c623863915f61e4c32a8337175d18ae016862d08521c3c385850d085635c4016852d0caa18ac26884e9174a2ce2315c52d0a52308c016864d0caa18e438281f303fa14a426b8527967a2bb45d38c2f066e470a28bcb3115c204645cf450d88de145c2394437886e11d2235c11915c110a601686cd0a1a0f9c235867f0a5214ac21489e50e0a149c1f08c0d13ce18e40f981fd0966135c26a8afb188e30a4216856f0b0219a42908baf00de0cdc3c945278caa194432684d7175e312462391c715f5143629585290cfe10a4366802d0c721c140f981fd19fa2f4c28686550c9a134c26b8baf188e303457d832b0966189c3c9450d8cfe1b34214852b0a52143423589e513ce00b46358475042630a4216856f0d0e432a286c02d0a5614a42c485810fd612362698c0c88d719fc294852b085227944f386cd005a1234235849508de18b4635448d805a14ac29485890b0a1134614446b8a5210a433f852b0d9a0f843fc44298d9a11ac24d842888d71b3433f842b091a083423590890a19123621584350d9a19fc01685291032149c38b862b08ea0f8424683b7005a14a42b785890b022fd4334865d0a422e9c61784d700de16cc57683370e85149e36685270936144c105820f0b9e1c9c26584748d9b19fc3664a678b0a17e2366c52b0a5214b461f86cd0a5614a42968c3f005a12a421448338726079a33fc4d10a8208d401686390e0a14ac0f981fd0a5a19fc5428af72522139c03b8833188119fe2a08235040200b431c870503e607f42968c670cfe4a0c574807709ce3094419c3390f2519fe01686390e0a07cc0fe852d1416139427384a914ce2a243c590dd067219fc4194c378a5614b419c8af6974b07f42968ba5236a2ba2610c42b08992be643887cf074d189e20384011a75148657c85211a8502861d480a10d31143610c82130a4e1c9c28683e10c4d1436267850d08dd2be6202840b18c52a1e198879290671e4c205917a9033182c1f384748fd7317c20283ff1a751ce61db858519011b460d8802a8d9b10ac61146278a52351c5fa4517841a11a428b44c9866220ca24ac46f08e21c7421bc213099d10c623784710e2e41ba214c50f0a221c5c83c4283836e40aa016c4290a5614a421884d3005a3034294852b0fd500b662b802d085210c4141852f0a5210dc4e689cf09361444287820b0e2a016c267859d19d510de0168431086e11cc237820d0992144221bc02d08621c5c80844318a5a14a421487390a5a14a42148c0709122a1a214c4e709ca134440c802d085241ec630442989a20a0c297852d17f630d42748af106721d0c03b8a7a80b71b34368856e805b2be42688af908620edc1418c570a5e14ac294805b0852350c4df8c29183a10d421b84d709aa134c24d84bb15da30bc5fa8d6d022200b463483f902c20cc419b8d5317922e9c2658b0088530a0c02d8429094e35b2214c52f0a5210c4141805b1af230742958c29086a315c67b8c8b1afe189c24a405b95f210c462b85290852106402d8bf509ae2bb403b8a748853315c1db8af9086214a44df852f183a14ac614843508520a0c61084d709aa12ec5768c2f022231a4198833717922bf45d34c218a5210c42958c2909362be6294852d184210c46114739850613b42758af9188a1c140f9873898430a0c2188a7f8e0a07cc29684e709d2309439c8ae8886314bc2968529184210ac2188c3314fe139c61a4a7f850629fc6bc8c21085614b4218852f0a5230cc628928709d235b457884a70672350c203874294ff3084215852d086214bc2948c3309ca14bc2968431184210ac1418a7f18ee30d42948c3318ae33dc382852703e631c45fd8c3709d22bc419c874322f2101c3708d3f088a35ea63bc52d0a5214bc61984f117f6122453d4a7f8a5a14a42978c21085610c4619828318ae33dc273852d0a5e14a461987050a4e07cc61a84e509d231c45788c3706721b8c8bc443189a210c4610842b0a5e14a426a8c3a8863308414184311af20a0c24d8c511ad910c62698c57076e308421885290a5e10ac26889cd08521a3c1418cf714fe30f424d878b0416497c2674a7f8a5210ac2978bff076e10c44e684290c7e2eac26b8af315fa2f34198883314fd31c6830872b0d92081c6e34c21903213446104c698e0a07cc0fe8c688e730ce439c4c5f9aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x14e429483b3076a0edc1dc87a90ee21dcc40388210a7a12ec0a1876912120a0c843850f086223dc1058715120243ac267845d098e24123d4c0ff07660ed41dc87a916ae0ce4649822b07660ee4482814d0f8205e23d4c97304560ecc1dc84bb0222050c0bc814b11e507f647380ff07660ee425d8111028624540fe881f0ef61ea448e4977876a0ee40a6814b12ed24761d983b7089e27223d4c9150f5208ac29c83b5076e0ee405881cf1942421c28788b9041a1c5c23b89ce8f5306640ce908713dd07f61da83b711ae27bc21889d3090222e207fc3b3076e03fc0fe89c9019a113a0fec0ff13f2239c31c891504560ed41dc833903fa1a6c85e867312ed07f6430886310461f3c46b83a523a60dd44c840ff81fe18e429c83b7077207f42878ca1045e3ffc410881f104e216c41887cf0f5224444f583811a111ea63d488bb0ed223ae19c869a8f530e044068d090672236a124c3b5077224745ab892e83fb18e429c86b90492421c65081fd0f520e0445d47a98c721ae40fe8529045614f440e83810d722444475925d0ed30ed41dc86710ce632aa124c7170d721c5429483b5076e0ee40cc820b041a133c23b87690a3e22ec48888eb120a2404115814d0ce209223b4c3b50e2a0ee410584cf0d7218e40fe8fff0702208445d8911120a216c19c90bc8493181c12440ff81fe18e40888463022200a400f8025002e0e4c0f580cd119e04441c981eb019a14e41da83b7045614f4410882710b61f3c3b4820d035611c44da89c509a60ce41d290bd13051da61c981eb019a14e41da83b703ce081423889b509a6271419c90bd1a8503fe07f81430ed2118c1c98e3288c7320423180cd18911da61b881eb1902033470e84638a3226f207fc6390a720b0c1dc84b708c60dc417482ef1aa6328471e8e2701fe07f435e87a90ed107f60fe8f57045622ea6a9c3b5076e0ee4843850f04161c5435c84cf063e07f448288f3117624440a68671066208ac8d644638a720ed41db83b91aa638bc7168e311c66147c48488bb210e143c11581990416083438a86b90e2e133c23b890508c624026a9cd530a72328470e4d53876e0ee41418377070223da6a7c46f11a512c61c084b093070ddc4c14d43915212044e549878d7e1af44c3498b93ce0a0c4c54d3f8c0624e269dc3812136416485d4d31a24e49aa697c223033a0742684c6bd0dd133f68348fc8842308443934945928a2d5c4a84cf78d020c72678cf5313c520fe923883e964f06ac1b34b0b96162c9a675c01f002e022a672c4e70cd50dae153831d06361c541b54cdf9f4e01fa4f1c597244125de4bb8b5713c532b628f8519195932864848ca11229232646d8283119133661da83b902960534666c96f195f2d5c4ed4cad911e32044564ca1994227d24e7c48b0906273a655c8f316ae2412650c51b13dd325e7648e7305923a1264ac3b707724402484c9090a3a147c4f34909921a14644844c93828612ea648c2a705ed323e1bd90e2991b13ec6ea4c8b8416080c0f34c89822249e2642c0cd08a932060d6908698fb458443a810b0f152c2e1c08b0a964f2c2c5939106859b31f471182cd1c1d31f616582d71cf131de1bd8f5098e31694345912098d306cc8ff4c638e52495a630c0ab0885317e83a8ea68ba7174c2ea872698af0e0c90c4c518bea17bc2b74c49872607aa622c70b0c6d310e2aa8ca08873037c21c4c41a4923a942b98ea2987f1c2c1b64c3b806e0f0a61bc1e1238106fe0df80f5024910e621c8472986b37dc0e38e1e986700e47fb4c2f829a3dfc2634c259fea000a5ffc68b2341152620485491e292fee6b5910297cf16a412d8f6f04b10d16340834497a719c492d474782961d1c8cc4bd186ea3f420bfc51d02fd2c2e5938b0a979b1c6c38986fa974b15fc2fc4b478fba3dd225fc7a30476187c07b87850e62093425f4b3985323b5a57dc535208d2bde2ab85f88943187407c910a836306c425085108eab052c3aa436b84160daa258c19d0a3a12c2577c3751fa2066c85748d18d9e46da246c04f0aee10243f3437986f21232467c8d1119e00aa55fcabf23962bba55fc33506722afa150c0ff05412bc62eb844095d316dc2dd856e95131c541b54a8784860a32542c44f24ea115a53fc577249527062b4855b0bf1217e2a983f2907315742aa85c090330aa418d47f98db217a23f5c23b009e05d47d540bd806a071405e47af845208b4507475da41a1be22f4c5c70bd11d0e1de8fe920a51c1e11e80910e611b463ae81228d9b41b4424467f866a0e943e591a70f91126630e84988cbb161c88b4627888e4a22290c1b1021d123619582990ce61afc246885922e112363d787b91af907f628f82251ead07ce0d6823303cd028632e864d0add00b624680a1005a18e4382852f03e607f429684d109ca13a425984e717f630d457883390f2601bc31385210c5716741f64527836a1b42246c52d0a5214bc0508c3309a6149c246852d0a5214bc0508c33005a18e438281f303fa2ffc1f8862b09ae13545798c3b24be14840378793064a0cc48c38bcc8c5712cc01645278a520284297852d1866135c29480a10a5e149c5ff852d186600b431c870503e607f4579862b187612cc67e8627150e2f32315c529014214bc29684d51865149e29480a10a5e14b42698c328a1b2be4373448d805a) (ReplayFast.packedGroup 6 0x1c5437d40ff8e6a01fa014c2290751009638e84ce802f005c45a802513e2139424489aa804b005c24588b4802f0ed41dc8017004a0edc01484951ae900a62698017802e03fc4dc83b3076e17dc22640258ace158400b84e90ab215ac26888d509ca26742d98ceb01fe13a427284d1133a359464a83b71152232403b8dd2802f005c2748025005213b44d34029802e13a41ea8025890a005c276801f8916228200bc0ff0492181c0bf88c103fa237c64a88db1176235c40f877b044a146c0ce866707660ee400b87c1039d005e014801f004a0ecc00b83b701620a0c46741fd886205fe30381fd0ee61f2c0bf923c83fb03fc0fe814d0cce0ecc1dc83390f8233fa3b8c5750fca20920fec14d0c0e092433888ef043e03fc3b8895903fa139431c8f35112a252c03b87928c0f092407f860720ae25643b8c48b1129181e1d983b90cce324a124c2490c0e237c245888a8ed30a24381c4b703d5181e124843189ca10c22fdc28903d510c6466801f0766005c1da808b1aca341a141c5f708a909260a683370ce208a41248bb1066e1dcc42d817905ae1a6a124c229066e0ecc1dc83a50b961f2c088885b0ee21a6a0fec0290766005c1dc905723cd05fe10f8227111d03fe0bf80ff12ba27e40fe88e7066e25dc2b585590cd60ecc1dc8229191212ea0fec17f09d213b441389f482ff0a0c0fe84d709d213b40bf8431049213b426b8671133a121c4544431850607f426b84e902fe17ec21888611046122c6568ffe8bf70a0c0fe84d709d213b40bf82499356121c45a417f93e2276c0bf852d1a7e092442c8431866a45c2124c3b707721e2487586bd131507f6124828301fe15ac2ac85670ac23cd43b488e3086245c442c85fb11be134446a852d0c061e2487581fc8bf710c48b88859076a0edc29487031176320446d86bd0f1217ec3038d4e8ed3214c07f82831e6a15ac2ac866b06fe42ec3e587730ed21dd44884769a1761f2c42d863f217a1da2429c0ff0ad61564335889c83fb1af40fe4249849224fa3bacc81113227ac4f885191f1909263ba824905051da61bf83b3076a0edc1dc91c7113a08a433687690cfe178c25d81110b9605242678c851371092645f91c70ce219cc12447758506135c2748775127e18fc1bf892f1272474485e4775866a24fa141c56b0ab203fc3358a4d0eea246426b89510a5a13a44ac828310a622e4477851f044a22c429e48b987660ee409b84ba9163497440e477581fe1dd44604283876e0ee435f86bd12920a0c4aa4853876a0ee4338867312891dd607f8a4d06721dd44ac885311611dd607f8a4d067215ac2ac866b09ca13444a5895111721dd44308bd291730ecc1dc84bb09a20444419895091633ffc28c919d12aa3204477489d80520ecc00b83b90376479a44cc3b3077212ec268811113be20ce0a68cfe886315ac2ac85670ac20ed41dc86710ce623545ab88c481ff03fc274843088c740d47e2443181fe10c4419834709da04f444c89ab08c605446c8832f06ee258c456897a88c7147c23188fa913304f41a38487195a22d40a88d91065e0ddc44c889d115b0e1c15382f4906710c407f84ed104f26cc24388b88ee318e425d443181fe13b44d383d5891222c20bfc3b5077219c43398ccc81ff03fc1ea817f121a050c2188d3f13ea27c446f83b30772320425d84d313ce18e44ed88d30d7a19c4414885b11d510c669f89f513e20ecc1da83b9134e16cc64084bb09ee279c31c8b570a561af48b5867312dd0f56272817f003e0ecc00b83b51aca022c1ea8d0711f50f5600f8017011613442188d6507660ee40a184bb07aa08a41d983b51a0e23321eacc8107aa0ed41db8833041a1dc42fd84770c0624aa3b8cc81115a234c31c877111e6209c8b588f70b66228247bc0d30b66248a479c8b501a624fa3b8cc81115a234c3b888271356122445a4827803e005c0458d650ad615642b38561076e19c446a88a9133a23244134833846620ca1c4c3892109234e296852b13ad22b635c86bf0d7a261c8df81fd134222b44f5896b099316cc264477199020f5411983b5076e1e243e387710332083443d847111a605344e5477183ce0dc41d343d5803e005c0458d6507aa120c45043d587660ed41dc877111920f5447988f7120a01dc48088b4920b0ecc1da83b911c624062d98dd909f63c7a47bc3b50772373c27d8dcc91e7122445648c98ad615642b383b30ac20ed41dc88d513be22a44eb80770b6632346ec47718ad615642b38561076e1dc41ea88d513be22a4413c0770b66374a3b8c3b3076a0edc6e5443189ca26cc24488b882ff03fc0bf89f511ce087c4fc88e7117225dc19c83a909ca1f2c93e89b282ff03fc0bf88df13e222c42188d3f0ee1201e19c90768ee3087c66c83b5076e0ee43b889e7210e143c0cc820b0e2a1ae4267921b13b51dc610f8cd9076a0ee429586bd033a07fc8a5882b12de19c4657443181a624e20bfc3b3076e1394268817f089e00a400f8025002e271446789950f4e26e20bfc1bb004a005c06780b109ca359400f8017011606ec1d983b5076e113468385e322e622841c0817f09062684218899883fb0edc1dc88c881ff07f43b880fe8f530dec6df47718a3e089429e882708bb1f3c7e240ff81fe0ecc1dc845d192622ea22ec0ff07660ee422e8c931221117611581fd01fe)) (q (ReplayFast.packedGroup 6 0x7bc08b8271074e1f1c3cf83051066225444b895f1f6a0d4c76b833309c6230a44ac3271cf50c163cf8245048606641b381171126250c4a38fb50c061afc1a987891fa60c1476b429d853a09c4663429d8a5209144ad89f3053a3cf2403c24504822ffc44881170486201c4ad88b712ea180c116832707521f343e38883113a1e241b986b906d2263a403c24504822ffc4488271100e088c7e287cd0f8e1e7c44a8898913b045c122824104860c9c76b8ed11daa0c1c14781fe9133045c12288931286034c30181ff052a0c1c1818ed6900f2244138824504822ffc08b88071e7a224c4a188ed24d6180c41387c7110643ac4a3427186fe09c2403c24504822ffc4488117100e23b444688f110e2034c11683270f9a07fc76b83071da1201e31c824504822ffc1218827053a22643e387c90f7220c444e86e70bc60a34066880706b2253414c8964913b1ae435e86bf17fa261244cd0ad24d622ba44ac4d51065224612282f7096e0bd2447c7c7022e180c3c488830cf6229a441c7c70f3e1f34069822d1fa60c2e18581fe90e349ac7e2888c88bb25d4438845d11e121c6478895f111615644b4479d86b21e741ad4861848a0a647364859864e2ce2419c56d048a156c16191c884e309c4413837f070223b2412c2450482218240fc7ef178d2036253850e900f23d4066897c8fcb139427384e9135e27dc42b88e48f8300dc88247a9848a0904121836906ce1c548cd479d84de21923cdc14906351cf633690ea8dd738841638e768cf3199c91d462386aa0c1c184887a8c0319b4191430f861e22ba297c48b09062732231c90b06ea26221a2c89b06ea2232187c47f11490b7611683a8853b15b42ad8ce484e3256c1bb8946849b0ddc935411785ba045c12688e924b2249a126c11704e20e541264271922e09c408c88bd09d2209449a4271922e0df411187e5074a1f2c3d681170536247c13882d885370914121838f1b1909c648b8299123609141208bff125a0df411187e5074a1f2c3b9811705ba20cc49388bd0bee05747ef8322849b045c16e86ff0bee249a08bc2dd1282118c47482230702045c48b88590f9a1f1c3be87b904e224c42ac891f07363f2414d8623049a24d214dc2cf1d3509c611188590f9220c43e6877d0f961ec43f283810482067428e86bd11163f2c69d81d1127a22f4167834509c6246c841892c822f250423188e90702088c16e8245100e20343e6877d022e0bec17b81110f8224d4126891f0ab224c428e8d2e849b3f6428e87a8822f250423188e9100e0b741c3891f0a5e045c1a388bc822f045c19e891a822f088c40687c70f7240e47e486bf03361f2441887cd0efa1f2c3d88381110608e414d829d0296180408b881f03a61bac439809104e21e743cd86790e7a0934187481f8a3e147449a87a9924e24c4633892909062242300c223101a40943e5452f844620343e387b91f921f343be87cf048a090417c87a9022224d47ec851d124e24c463389290a5e1804875866d063a246c1848e44900f0b741228241064a0be409e88bd06720cb4403893c88c70b741228463064a1f9489d89168fcb09041998335064e22f449e83451235118e3f287cb10b625042318827123e224440f848b1269207e48b82450482139c49e837912362ffc4968bd309ca24823f2c941104e247c1bb83a288c70b7412283930fc90b7616e894108c60e041bb88e9104e247a231c2dd111e250431c846311d2209c1c9891f103e1afc37388710f9e0e8c122832502860bd2403ccf71235118e16e89410c72118c498845d1115118e16e888f128218e42ac891f0d7e201c231445d88ba21c2403c559123e1afc111851f126a249c6338661125224f42978601100e246c339832f0f121f1c4064807848a09045ff892d0ce21e243e39077100e0c946c388bc911f15b42ad866b104a139c49a488b8a3a3422430c34319ed21661bf824504820e9485d8325064e22f46c3891a904f0914121838d164d2096245889085bb209442c88e9104e0e3c1ca891f122e218449a82dd117a1214276892090c3245c27488bd236a21840a6892109b224b2430c333231a01dc448482790b222444748927104a49ac3e6877d048a090c6c6891f0336088c2fb8a870162073441388bd0916436c49a48598732249c429c5f7019a2a1a412c24504860dc46c6891f06e6209216ec639048a090419988271e621f2c3b987ad10660b744968bff1235209e08c88258cce245a40fc2430bc60a3406689268fcb050c17d47a98a3e21c412283811f8a1f343be862302220be431c8d090dd224c435f891f0ab306dc2ac46238702147c11287a90c46306c48f8931033215623e0c51f044a044412182ed101a1f343be87a90c46247c3d289308f7f08cc0f24793843e3f2428f87bf104614f234dc67302961dcc3d8885b02f2466434d8111219d149685f8525098d1dee35186ab0e4d1dd660a8b310a3a303239acc71203d181e01c911b078515ae81a83a28acf0dfc5a045618066219a2acc24504861b541b74545929a26dc4be89c721ce2592218c51f0dd50e8667d83a087ab08a493c43b98afa0f0a00fc4ef0115005e00f83b9002e139c1ea43b9890a007e00b84e709d6007c4d343b78e5248da1dac25f1a0d0ece38b86fa8507180c14a4249833a15120fec6810641073e0198cde82ff) (ReplayFast.packedGroup 6 0x94e2958252853b0ce42a74295867245ea147c68510d907361c19184829f100c34840fb867240c2077c0ef029e228a077c0ef10a603ea0a7c0ef048603ec0a7848b137e03342fb828c829f03bc82b80fa81df053c44680ef0912139447c414f829e091412180fb1b1a226c0cd834504462f443e6877d051e0a5408881cd01620a342fb88a2852b091492780fa851f053c122824301f636341a280ef11260a3c7098027002a13a40a3428f823213a444441f78232384a0f7c2350a81053e0a780ef03de0a3c12281170442034c07d872b048636341d387cb0f8e00b442d879f1f6a07dc3a2819903362614364878b09521bea0fbc1170c0609141208bff048603ec6c6814906360c8c192866d0d021e2414a81f713190a5612283551cd907de122824301f636340fb428f848a09040f78bff022e053c11080d301f603bc1218d8d0a56067430183a70f961f343e3885b03fe052418d8323064a19b434087890d8626340fbc981029a2f4c46384f312f107be0a780ef03de07dc0ce852b022e08840698245048603ec6c683a70f9a07fc147895f029613a4463428f822e180c1d387c70f3e3f4c7da87b90a56034c3618f890f12188c4b886710912259c26c896083ef07bc01681170442053c1d387c70c0603ec077872b03ee27a44b486730f121ae437e85f7137507de07d80ef0e561b2437d8541040212a43c541ef89ce03ba0a9c72b1f29053e1ba8245048603ec6c6814f02a6257c19e81f682a7091412180fb1b1a03bc0a988c702960cb408b822101a6091412180fb1b1a0ea43e3802d09061d144be897f033a319c4c2415389d203ba0a7c37506fa251a077c0ef048a090c07d8d8d08c6122c1a240ef853a03bc0a7848b112d053e077814f048a090c07d8d8d0529053e1bc81ef01de08bc1228e6d022e0a3c148852906a6188a077c29d12da07bc08b8245048603ec6c6898904da242c152819b110e045c11c88af04462f4406987cd005a12243be876303fe0734077814b02a6053c01880fe854b03ec12180b1051a17dc4df429d854a242c4df824504822ffc4ec852d0446090c07d8d8d1312066c08b85f7115e034c14e87cd24d50a7607d8245048207fc0a4829c854b091412180fb1b1a0a940cc85950dce23d444681a30902241c5d088fe8dcf0664122824301f636340cd819d113626142408ba112fd1656122824301f636344be819b11f90a9608b81ef054a0a3c1bcc2411c8d0a9607d82a50bee0c1624588a2854b14a4122824101f6413419180d902922fb43a287c721590a76826832283df0a740f7890b022e22bc7da8f9d17a107be14e81ef091622320f7c37503dd0a76122824301f636344c482958916226a138c4b9089d07de33382f683df090c72c4155878e308207dc2450486055419280fb116e08b41d4802d0912122c4d789f309b207bc4c7836906ce1ea435c8199111e25d20f7c0fb02aa22dc08b8603045a120c4e8848b13e612244d784d913c2271c63389ed005a034c0d186c320fa0a941a0897481f7055407d8223045a08a44468889104e0d041a3834b1136225c4498379116503ee122824301f61ae435e86bf06d2261444d8483091625f44bf8c67131103ee0aa832507521f1c13282630ada156c07d8341068e0d2c138866b03ee07bc14a8893116619cc31f8d370f110a563e38117005a1e2444186730cf60a744ee41f78f9220c44b889430c7e1b9c3098f1081f7055419283a90f8e045c07d81f7052a180c152c11701a60c941d487cd054a00b4244834303fe230c4b0814d09be259a152c11701a61f1c3e68245048200b4244848b0f1207fc3368149064625c44b0896d0ce213644b34295822e091412088970c062ffc3d48825114e226c8e288b283ef055419283a901f61f2c0f781f711120a541a4869b11650a563e6877d04e2224c430889b0ab2209c455888d0527147484d41f787521f1c08b802d11061e220f7c603022d03ee08b8603048a090c0cc836703f207dc3e3879f02aa09941318117052a0a4c3c4859503de0c1433d8675054a03ea22ec95f104a263207dc2451b3a39b484f878d01f50a961bb8271067a257a07dc35301f60a92182c7c70f3e07dc08b8293048a090c0cc8367114e0c144c041ef8f8e1e7c0fb811705260914121819906ce0a740f7889a853b1f1c3cf81f7022e0a4c122824303320d9c244848b053a0c1426c8978860b0ddc1a98daf1dc203b43098dfd05123b8a14ec245048606641b3898903df0ddc1a98e6c82ab21644038891022e0914120824304e20554449894f045a49ac29686030f9a1f1c3cf81ef03320c141b3831d0e7a251a0f7c1171126034c122824111321e6c0ff4155912221641388807048a090479e88330c7233dc14e81ef112a045c44b888512ce034c116926b0c061f343e387c903fe1e7c41881551f6a3f4c44e845d104e257a44ec7b90c061afc1ac90eb04de1b9c2f3886483df22441208245106633dc79e863910b209c4403824303de06641d383670f9220c444a895f0d7e066c37388f10bc60a34066854490b3201c4488117048a0904121895b116e278441980d3045a14b467b8975064e055c1d487cb0f9a1ec40ff91db03320d9c4c7480791220914120824317fe0a74403819906ce22744ad8975131e0dcc42c489d848a090c448824117fe0a74403819906ce))) (q (q (ReplayFast.packedGroup 6 0x23044f28487133d0ca60d6842b0a22129c22a4243869e0b0c26a854483f303bc1b883990e5223c484684f3120d066611c80ef06e20e8c3e387b9060a0d3c1438353003a0b0c0dd839b0e5206644b288c1091225820ccc19b01de0dc414c81f906b1009e0778117050e180c14d8239004e0c1400e837103320e3c364872908ba0e8c12184f31309090e3e381170a560674441878903f31ae437b4199822e0a6c1a98239060a034c0778371033225d44c7822d0746209c29787cd122614ac0ce81ff0296055c47284e313c1066614d8305058603bc0cc839b0916008c4c4419985360d4c11c8305061e116412282430ab2209c19484e103320dbc35c81f9022e180c077837107461f1c3c4867b0a16122c27389e48a170674481848909be23e2194c0ef06e2045c4b488f107460ca485244e18ab20a6c11c8305022e180c077837107461384382888289c303bc1b883a30f8e1f34016822d022e180c06981ff0f12052c0ab86bd13aa138c46c429b86a608e4013830501de0dc408b89710c061384285898d0ab227a4295829b074627dc3e388832291142e2708353004e25c411c8305061e0a6408b80d301de0dc411683a30f661f1c4ee87b9211a0d644f486b92026270a270c117004e180c1a9897104720c14077837103f2066428583a30f961f1c3d8856d13ba138424489a88c7b1d5c882456d848a090c33d878923b61ae41b7898c8a1725c4161834d113e26342ac882713d2067448743538472009c08b830501a60c3c22c80ef06e209141208bff050a209428589dd0c0614b411683a3214a1f2c3e687c70f5a15b40ff819906a6066c1ab890f0f1219b4191820303ca044416c456d848209145ff882513ba05240a6831b06822382285c2ff01de0dc408b882508ba1564413829b074642944f4890f13ee0ca63e6851d033a1af43e2850a8473009c1228241064a08e467b8d870666238211cc33304720c9c4614239804e13bc1938970804f0cd4182801d01de0ca41318265050a009c11c456b8e6e353417f88b8847308e470480ed1bbd08e616185b30d1e0914120869d0ada2ffc26b834c804f03bc194828504ca098c3478305003a0c3c22c82450c7e009c8ae90fd1e6608e42d981170c0605ac07783710746346c3e5804f101201fc3a487df1ea63ec46a6902909ae15b211cc6410c7a1a3c16180ef048a09041a68bff0ad60e3c1cc85b30b5e15b411c88cb0916139446e423980e208e22b6c99b091613944ec4239829a089c0778371022e08e48da90a50b96220447a826d04de045443e456b8c7e278447284fd0fca27ca013c2c301de0dc4122802704820054088818f028e0d341cc8bff13c223941168569829a172a194c569065203bc1228287050a39ac7448deb059e38442b588410fb63ecc25a8e7c8ad732d47424569803a3a2a194c2431cad0c161228241060a15a44598329112e0c746c3866d11120cdc453856c86530ca445585691166045c30180ef06e20cac33990c1113603bc1b888270536223445b863f0d7a14742b543298ad222cc18282450482156444d83291b0e225c195872c86530c142b488b30ab2226c122824111120ca419b88970ada0c7433688a781de0e648e388b686530a6400e80ef048a2224194856d1dbe0a1c1cc8edd116e1b7c76d456989de22241828569104a225c413889b0652227e122872d853239aa2b4c3050ad213bc2b6c88d0586009c00a8889028e04647084569904a0c9c44b430581de0dc419283a30f961f343e387b10efa0c1445988250696225c44485691136156414d838d115622dc4468293833a0a4a2b4c7cb0f62476c26a88a6860b0c9408b8603060a0d0444b86730ad2135c45345698a5a476c3c4889b0ab20a6c45586bd116d0c1634782c301de09141208889069a2ffc4538671053a471c45d888c80471cb480c401d81de007401184e7113d008e2738304803b0b0c18780ef0ada00742ad80230ad2158c33588bf118a0c1618289be918b03bc44fd00d113d230680680ee917f1bbc83084d1095212cc2728201040a0fcc28984711f4a110244fc8bf115e121444f48bf8912122c4d248a58cda47544b2430f861e22fc452847b09ca227a45fc489090613944cb48bda23e3d7c7aa48bb873222da45cc5b51a7201fa297c559053627b2187c52f061d22d60348d50916308c47eb81e29153014443e48a19d360b3c736489981c200aa3c5d07f0f1522561ca92548f031e041ee48918ac6167c2ce806d0055207635e85190f12207429e488f8e3a1c3c35b488b873207aa443c5a124e5151e19a854721d9005e00b8c5090db005c906486b802e2ba2050c01701411d7600b875c80b7005c02d4527802e149a430c01720a919f600b867c90b3005c816464b802e192a429c017160120ce00b8afc9033005c8f5480d802e47c2403c01723ad1ebe00b8c6a8f53005c6ab479b802e4332094c01702511e3600b90a28f17005c7d74763802e418a39ec01710d51b9e00b8f9a82b7005c0ad4159802e05620b0c01702c100ae00b802a8adf005c2b746c981de0a6c1cc88f48d2332d45db853a8cbb34946d44627850e03ba2cac4051875153e406844e8423083c10845298702222a035c06b17cd13ce36486f688c7352c60c428f8ada0a3a21cc22f0f5d0de6051862686ab057c40c4345888a1972152c6090871) (ReplayFast.packedGroup 6 0x1b2402a84650976457c6678253083a327414d84a51a56342c2be83f902ed129664e8cf922be32fc7b687d30f4603dc3964253999e085c02a84650976457c3648209032e15a41298ca31966327c2be861f05923dd408b87d9196220bc32486e31949117e1988d1e84a7457c2478055078a14c4299853708be31746958d0b07fa15f47b6861f108e0b3c07b86011fce1f4c3ee87d9022e321c3d1882f1a4e112432482531a3a116c28f8c3888bf457c22f82d5058e345222fd15f0a6214d4299845f01e203dc2528c5b1a2a185c1fe81750afa3db461287d9037620bc89684f888bf1cfc22f87650fa6048c7b6817518f51cfe62d8d1502ea128222fc7a308be1cb630f872d2185117e63d83fd02ea117a396c57d1eda12843ec833121dd11962328ccf007232722b4c569007200cc6294569994e00c46324465999e1b2423286ad095214c429a8ce1193a03e42b484f702d6048c3b587d907f20efa2b4c05519860fdc20e83bf18b21f740ba8d1888cb1ab4254856905861cb412f84648e5b085c298853504121c1693084f68dd333848a28c9c8d9315a466a462b8072117e8b287d0828f00f40a3445d838e30ca02ac25b00a905de1de87d9105e1f743b782cf0c3e206c32481bb0db2117a06dc17718b20ff466740558a6214d402a86c908ba1abc06d445d98b232dc36480550a6214d425986af09ee333c0b5862b08ba33b2315cccf196e31643158cd507fa4382315c5350a6e18aa364c0550d5e1ba4382805505e20b0c25486c88dd3099465b8ced078a0f1c1fb82630386333c2bb83bd0dd21f743ea8c5905fe1d4c39b8033009e22e2382c26519da32dc1e283c707ee015410b871f05de13b4131834d05fe0c8c3178fbf1882333c374c3bd0fa647dc62c4465878a0f1c1fb85330a6e32dc64e8ccf19c2335411d8039075603e402c83bf0fa61f5c3ef8731107a11940468cdb24ea110c8b18cf3188632ec2bd87f88d930f141e383f7193a333c6708a1f0c4703e4300c039024a3eec1df445f8a6214cc3ba845f0a36146459a45e781da1b322b6c289089d0c162998535060a3ea46704427884e002c24c45698a6a14dc209862a8a8b187430f854519c101561328054820f19242a68f7a80ab33b402a85470ad2327413781c319f215b40838ccf075609fc1448cbb1ef233ca083c6170c3a041c670456d8dc60a146644569999e33e408884bb09c6457c3ee8cbf0ede206c1428a1e8ab30f1c6ba405580aa151e1e283c70a6214dc6ba405599f2333c64180550222211c25d8545a2be32fa297ca2914461464512450ba3f22cd2271c57700723dd2270cc5b1e2a343225fc61f10b912867b6803922c9117620490e087b733b406a83db1e29013602680fe886308a42b443df845e19c42a343c5878a14dc7cf43c58a6229d4298853706a7120c60e4329865a2f22187c04f02ed0c2e1858c311852147459e430b86162d0428c8b3a8617146c28f8c2c860b327414dc3df19f109be2ba8cf884db03340f54249866e489a121c38106ee2a7a11cc3c7182907e606f80e10f1907460828c3683330b540ba84a0822f15f436f873b0789009e16082bd05d21e9200ec01d01de009c08b88b7072a224a08bc027061e03bc0cc8393070e0e544c78913033608b408b80d301de0dc412282410c063f443e687c7138e1e7c3dc8fd31f6a07444f6852b1f121b0c0ff86230f120524300897483a3319c24589f283330074013811701a60c3c077837112b60e641c788ed128e08b43018fd10f9a1f1c3e7894d0f3e17dc7e982850332254c215845283331b0c1214027803a03bc1b88117048a009c43f889307260e1c44688711136088c3e587cd0f8e1f2435f819b0f621df43dc883115de0d64136826f03f2179c45181990dd247340e88639022200d417c8d4906920d1c19e87571166222444b84bf218d0666187851f0a3a066445741f98d7e0c3c07783710862323c457851d1146066663388aa804f03bc187801d03f208e41c3839308b20dc408b802711ea3f4424587cd0f8e26243e2879f18ce3ed40cc8984804f045c30180ef061e00740fc82390726034c1b8824504821afc14d822d074e1f343e387cf0f3e3f4c12489070a56068c0ff8789004e0524336832311e1092608b860301de0dc411683a70f8e1e7c7e987cf0f9a1afc069819b049200b4122824103fe1e2401381490cda0c8c4b44249833603bc1b883a70f9220c43e387b90f9a1f1435f81170c0614ac28e824920161e244398057075e1e7214dc1f901de0c3c2158287050a114a11cc11701a6116407783710c0608b41d387cd0f8e1f3c3e2879f1f6a3f4c11c838d128e1afc121895318ce122c4ab4243848a090429581a30f1207fc013866d02920c8c4a142398db203bc1cd88ed069e156439f900b12a507e600e811701a603bc1b8894d07260e1c30188fd12fa08847e8819b0f9a1f1c3e7879f1fa600b435f8245048243ac0ff80271149066639f900a804f0c2c384401d804e0d3c0778117050a0a1c301829b06a608e418280d3003a0b0c1878371045a0e8c8528d1b0f9a1f1c3e487b9106206640fc839b048622144ba86bf12ca0ca44b4852b034607fc87580570f3a190c44e424381de009c1a782c3003a0c1411c835305360a1c1b883a30f8e1ee40cc81f9073608b4142830f211a090c194830509ce)) (q (ReplayFast.packedGroup 6 0x233e5f88bf9172e2fdc1ef8bf4919b2b9455084b115bd232e5648bc49193145418f48c78a2a409a344c68914d5231628a8322918710b42f048c18afa490476748bf8b021bbc25248bb8d9e1b4c43548b9826200aa1b7c6cf06dd22d638a88b4916f1fdc87248b58bc21452459d119097522be7b8919f1d5d1dfe08c877e915710bc23948a780aa0fca452c02101c5228e27584ed0699228628a8304913f3a2c73582cf1c21227657d86870add1a263448a40913743f42028c5e912f27fc1968a3e91271a541374689943629bc5028c5714d9145634486850add016e02d85270a2917762ee8304911b0fec73f48898b2209ba3d9c19d0f651a9e35386b306091b5e31986d6910f221c6de83f91b75221e20084071e0d22166d88ee507fa3b9a441cfe5024922069178c2a90ff220443f8dc0910321fc2008f0c90ff0ffc2058dbc90e319f435b43b790e21c541db487d8d1a13f2439c247087a117c18c84fd0add21c632d87290df1217626a874090ab36ac2058eca909f0834424c20503cd210638a870b0d6d20de41b8d9f08163a8a41bc405080e36a2413c2ad005520960b4821a9037164c769480d80621e0a3fcce97081236723fbc1850322086a3f4c2d51d351f96557833916d51f6e6fb86951bf51f46430821a8f630414015479d80ba468a3c3c3c70dd11dee8b082bb02be1cda3bbc6e70ded1dae1ce82ad092200aa3b1ca51065e29b23a7c0ab04351d0e29385128e7f0cb45e7473783fa0c842cd85c08e5b1c6c28a472785860af238fd0dd19511c461978bbe8dd3139c6ba46d188be0af233ac67508f619d42428baa88f317742214239847211e461e847d152911e62438478847329bc60184810471154607c81c7006a05dc3b28124884f15e42e283af09f618743c385510fde200421346c9806a1b4482e46c1860a1bdc1ce839a8d4b37ac74281c71c211a8621985108ceb2e6423f8b9e8c53147c28c8b2e8c1306cc0c4c1af005504a602081810312124409480cf03aa0f12300c0ab0881179e10290328ba72284709449b89364372094c01d0922010409480ce8b6b08347d08f470c1211d22d1c47f141d15a601985e68ab315f47fd4547859e430a2a2c81b1f760ee229dc0a9043514de19e880c80ab015445a453580aa221a299c0550ef514c602a8f8489fb01542e944e380aa1a92270c0551fd5131602a8d02894b01546e3449180aa477a247c0550c51119602a927e88bf0154822442580aa42e21edc0550ec50f1602a8b8c865701542d1430f80aa1a82080c05502010c1602a87268437015410d429b80aa0754887426f8aea213c3234261806a38420dec03101da493207ac0f5037a049202ac05519cd094e2a68424842f0ce427e4209892219d4262407b81da01ea0e8c57d0789070e007908081b70c9c50040d5807a0224249405581aa12dc06a821701b608240b58ced0a6214d413784b5095613dc1fb805504a6333c6708cf90c3a1d0a02ac055198608240b5853101aa085c29a84f707ee12d406d8ced04de070c19b85b5106e1f6c1de8cce81ab08240b580d503a2457c24780db0e3e015438886b704a633b418282f9061d03561048c9d04a605d425980d5066231646888ccf01b633b427187d51a26335206ac4b304a6036c67680d5041232740ba8ccf09c61f4c7a989e319aa344462c42098412151c66742098412036c676857704c200e462c917705361b0466a83fb077a3fa41ed429b81b633b42bb83f705360ef2130c0db19da15dc1048f750fb220bc1308c590d8233541fd83db01aa12dc19543db80aa330c06d8ced0e2214c438f85330d6e33e434a8545181e304c28c8f44878b0b3c7f3426187ee036c67685771eea082462c829b02220984195c0551986082462c80db19da15dc7ba87d50e6e1f743b787d31ea6070c2da86951a2233e466a84a913c60cac374429b80aa330c1fb87d50e6e036c6768577038632742da86950535082606d8209193a33b402a84b507b6345c2048f15006643843ee83c50eed0f6e06d8209193a12d467681c307b61a542a48cce87b7036c1048c9d096a12dc6768d4508123c5401990e10fba34041e2c7531a3d0c3e526869519f1085e06d80550e221c7c25b86b68413036c02a87110e3e044422f83db042e082425486b6842f015466183c5078e0fdc088845f07b6457c018806f01b633b410b874f0ea61dac3ee84e101ee0b1c0914217806201fc3f4830e84130444104821700de01540cb85310a6a13da1edc209042e01bc02a819701b6074469083db096634f222fc1110412085c0378055032e123c0e8805501b60354150c24704d1074606d8055078a1c4429885350e3e1adc86a84f681b70f1429885370ab2036a0bbcf5f0ffa1fda06dcccf02ee094c06d829b0a8a15f4298818d0a6a107427b868f0d920744323853b05a633cc1438cc883a315f442a87db07f20ef206dc177096e33e4232825302ee12ac364857d094a091c670854518b2036c028803310921f9c43c87d30fba1f643d18753105e347c22f924502d60a843718cbf19920b9c0e844a5996e15f423282530d92151462c83fd0066212487088790fa60cc4678446588ca316412982c905a615f416181770d9201441fe803310921f9c3ee87531a3e05ac65f8cc903a307440768c8288cb05dc14dc4b719f1094e02a8cc282ef) (ReplayFast.packedGroup 6 0xbc3c7875b207e3a8253fca7f077a1f4c3ee8f530ec241046fb8d831a9a379250cc9510c8227d64a8891309162862320ce9b1bda19047468e5913ea367257dc2b51b192bbe1718aee87671c3c1d94af797c6072c2d98df692eb0df4594490da3ee1f4a31bc6c502fe18dc4ba890c8c6f12ac171863695df455c17d417f8e1a05fa574c37317c12b5e0e28e1e959b19cc5ca443f887e365247ac3e711e92b26195886c9583241c74d4aa39482122c5cf448d9b3a27c47238e97091a3a3254fc0ed18a92a1e1ba8bd6948b03bc2f986e78dce1bea51fd08b1e9e18ce3198c009447056c1914a1f838a381a500c36906ce1c2c90249f98b662c924fbca6f0906300a4fac0910ad127ce5948b3f154628742648b1893e303b46f6480b9016131a4f7c1ad0a2127b60f58fcd18e527ae70f82d71d99278e7b089e293d31944376853510d924d617d84bb126a24324f3c1ed0599279651284831685278638a871d0e422272300c5d70c0123c647882bc93bf3a5470981c71bd92776056836504f5276e5268339158127661628cbc916304dc0acc15911611c463888c1293a30cd4609499992e6006400d89989257274449549d7838e2fea4eac6e70df1274e193833517a924ae1c9892a93a304d40ac49cf8a2a407a495c135116124860fc85e68a7724ac243920682b3031c06081591fa90cbe490832e814b029429d432f949a0cbc5c448fb939e23ec6cf49cf87f2101c6d049cd8192030c0ac48a7820a13120dcc3f3114e00640dc40db81b6225a442c5671109272e00d80e312312726239899101c20fca40dc591103523667808f050dc63bfa0b2c1651391235646a88d8924f47a44938a4c939303848f14907930a241a4e3ca6d067228124e2c2cf1db123e610988f89387029c10d49bf93860ccc4df49c3949a0ce456149bf866a2bfa3f5c3b101f21faa02ac12f03aa015401549bd819a3ef24ddc51d188d26e60198d9a904f3f8c413836886db3f8c1b482ad06da00ac105820d00d926de87c91c0936b1944331856e9367031c0608858935f124406749ab9cde0b2475349a99b5a0b246cc49a784ee483a46cc2f71a520bf2121c24311b20dd456b49a187e226824d2c515064126868c383ed1ac21694190499f860a14d4346499d8a2a0c72315c0f70c55266e48c82c0933306e402a48b9828a22e24cbc51d1519265648c82be93231ebc237487d94ce253c269865510f9263e5a8848b144d26366fc81c51c41262e1b9837f17c926265fc83811651261e5f28375168126161bf837d166925ce4b983f29307301c6058519180926068749267174525b61ca896c92ff13f45d2497d97d6122c90a497b92f62a542418c3c92f711fc2458a8292f331a401545678ace2c3c1c08ba886270c4c1af821a8ba7184c75142cd859a174a2b3c37d0acd25de76686df1d8925d6155921692e73edc29a48a18de21bb4450497194ce1cbc27e496f87c610b42b74901841624024b6c5f724a9077e24585a283b3077c0ec821a916b1c7445a496b8aa63fc2306c2bf0c1a131248cc109123125a63728ec892cf113423a8c6092cb1c8438986b692c7460473449618ec22d1a478c10b021223c415d495f8e521ada4aec60d091d17762ed85dc86a73e7c1a9417b823205ea4adcc4314cd195e32b8a4508fe292a4acc3392395168e2d18a0892af24ac245920692ab281c2458aec92a70e7c34084fc92a3290c2458ba6929f154c7f7494d8e5221c24a5c7290df522861cf88a086c70d8c4a4d141058123de01b88f686a70d4c53a49478e3a1c5c31b87ae8e73195439c844e928b1ebc23a49438b0e111488a49418a2a216248ac56515ed240610181e28ad3101c2b4407b880e01ea2a2c0390a8903d601a80f4804f18bc0134877806e45ba419c68b10651b3e36789148d4318cc4804225844a21da0dac1b50d4124fe0438083127b0074015432b848e0caa49cc2211a611fae01887ea8d9b00cc36645cb8452172a1bdc37b1ae51e6e8de879a926b1e947d4433f867e407a498cb9717f22fdc5948ad917e61dfe10f877e925724ac1bf8381162524be18f91bd02b523264648241063524b639890fe92572d4c1be8bb292530c6c19082450a2921668de8858924f0ccc5714923982e0ce45724921864e479248fc91f15860c9c566491f865a0ccc5c5491da1e20c9c1998ac686530ca4576491b977e0cb4570449d8b36167427b8161099e127444849198216086a48bd1fb17d5245615783689227244c637837d1725244e6378b2292230ab41b3490f95c22cc493b8b9e921b22cc17d490b86ea2f7a484c0a904f5241e5868381174524161c08b16913b22741824903845219fe1bf867e92030d8415d48ff84460ea247ec7170df904e60a6902e825704e4095802a91f7100474e432b887a0caa3bac535114d18a63ba8629166a146c60845278a4e1442396c20f0e5923e610580af02b51b461b681af0da20da2412c3c5104923de01c8de091eb1a1c2d548f38b0e4452478c39d043523be477840b080e3bd2477cdb3080a36da476c4b3083d23ae174817091d302ac293844291cf102c6d048e587fe10046d448e388a60f420ccc031033123862238dc491bf1f747b647a187da0fbc2a987a091bb12d417e48db8b361a3246cc2431555234e4698ae3065e2b1a46ac63305ed234e19683391781))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c3d9807b0b0e13a427383d100260a1c00e872b0df61b9c1d9871b0d8a1b2c24a834d098a096c86b820320c11256143807b067a12524c7d1d9149924d623b833d041a269c24a47b389ca016a2a7ca2914260a7454b44c988de11c43878aaa892b004c022922c859b48543d94103896a09b202dc28900b60a1c36881ea80b701ec081828705121b4402d8a7f14b211142fb82cd0a763a541318265021a18a42428435092a18fc26484ef09f210a46c2851d00ee2a3227ec2190e4a11ca264c9bb131d1256788840b1b8510d62428434821b153c0d88f6a80b71b4403d810305020a1c144801d0b0e0bec53f8d75088a17dc1e7826304b609941a3833d0692043427b849502ca0f9c00b805b0d9e13f474a84f90c5212142648d85081638d2264c4c9131d13f649a848517d5040e275807b078e040a0bfc3e30c1611ba081c17f0e5e0a04143807b0b0e48442fc89150da22ba408184fd059a254227ec4fd05752ba6368807b0b0e05fc2fc85d5122a48443978345050e0bec27e8353163211cc1f08219133d1b4625a807a820717541ce81030da213f61cf831509f905fe14383b302fe099412d85ed0bee007403d8587081a16ac2b7835308ea11bc10680df1f221102551cae906e6122c52e463588e611c430583f2821b18d40868b2e94b32bf455147b39452296454887b315152cfe3ce808a9677213c067453b8a76241a59cd26d24dd2cbe44c8b2b8f5e11ca53dca7b10ae2822591ca1b09062caa032c46f08e2019478b4b1ba1fa102c8ae46e78e561b9a264c4c9144907e60fc84749633007448a911713220d4a0ebc1dd03ae0f12589cce3038e3262588c31506c20c12580c89908e92bfe2448a2113f6215c5134afd8912121452544c989922c6a455c02b113222aa57dc5a122412bde2688bf095e7119c227408d811a10142038dde95df1dbc0014aab840a150202ac1db00a92a6e7a1897f9e9601b2344c2b50d11236e48a88db12fd019e03380e2950f1bb437884a4909311d42da8848947f2c4c2458a16940326ec62649e984664242484c23303d23f3448449e7806600e46c4414f829e369a4c1c0c11217031c01546538dda1bc43298ac8918b2e3c1ba8b0c829f3ab40a78ec48d1321445114641988623141a6407b84c6099441b807a891b123458846379f864282246c857153501ee246807b0c6e0a1c14484e50d12487411986408d1301ec26884e5091a18dc14082870a16241c34482e514011a263d28aef140119067a18f4b084a2602285c50b0702242a2a1c39d161512361328289050e098c12d848c87eb139c1a6407b84c6099441b807a811b37242058f1a80f702342758343069218dc1408287051201ec4838981164e28fc0f5407b811a0d24131826509d62a8c3478637050e03bc1448d7509aa29fc1fa858d0a86005c24f8ded01de190485a8e9504da04bc0a0802b130604440248e8d1b3a10c403d43f59d2e3a342a48d9c82a3134c1fa408d8c6e098c143828105120c9404682650d12487412d8837091a494c49a87a50c52054249ad25312fa462a344c287126a02341328689069a1a3431b8263051220dc6ba8641889e10ac32046898c6e0d0412d8935011a098c143828909ee20dc077868903d605040978d7502ca243e85a802a8d13241c3448ded01da122c4874935811a29fa408c9e709751a3609b826c8c83241c3148e94811b0a2432082631022113c14380ef011a1954172921d0bea18dc140825b04ca107c246868d12de229e4be897a8b47168c2418af288bf072c22f4811811a0a241438641243a17d413184d309da18dc140832504b6099419e841f091a24d408882e30d1a2c941218beb0916437c4be8a8a8d1b113c07786cf0f4a21444b78a848c8302342698637050e0a041448325129e245419e868d0c82299c1728971243a040c48b8cc48c83023419e825b04ca19023c7c9e90751190631b84d304c60a041438289064a487449a813105c6051420f80ef06a612341f2891710a200aa22fc8a715550236144808d089e0a1c077826309da0d342fa85ef0a2a099420f825b0c6e1cbc14085e30c8209b47a5812f0646117c4b789ed043a195c549867f12f5117e1cf881108be119c306464192ae1232046c26309da099412d8637069a0bfc140828705122454850841f09da0fdc07785e30c8206ec0f58141025e42ac3c7808d00560f944bd8657087219fa320c915214242ac4a885670c8127a634d87ca914f2d545a690df16a5226606f88988c6f18dc27382650bee229c13188371e6d229e27586378bee098c14380ef0c6e199c37888a7150e415c83084e9040e134413289e91a0e2e5c56c8bf716520a745f84a87914e28624f9c373163d229e31b86f10cce098c14380ef09da0d341cf826513d2107a31bc5f704c60a04143828904b6099431b905709ca4184274872b02fe0ecc1008203040e3f3c453833d150e3c244f98ec50b662f8a4f9caf713e52a1e2468a8713e5229e1a6832310ea229c25d46378c6e28662fb8a7e8c6f286419e826504c6107c26985f7050e03bc140893505c6363431b886d07c60d4a50cc5f7143229fe6a38f369433099412d85f704c60a04143828911460d4c17f841f07ee0ecc2fb80ef07c621b457d90ab143206ec7a191b308e62bc4046878f92a2190453f8e491d4637bc6cf8e5b1a9a) (ReplayFast.packedGroup 6 0x1cbc2c2825f07be21f420f896f089d0f8e00e805b042a1da414484e509da134c25b804707c609a420985b908ce194443644678b0a0a0462190a10e5e18dc5d281b383662aec73d43e38b0a0a24140824704be24fc1ef843d083e0ecc9148c4321421cbc2478515063e119c47c42158b0a0a242df84df0d56245c134841f07660f7c10a83e312a6204439e8af3091d21f6123843d12e20c6443e493f8ca21bb43788ac88c6f18dc58547698ed2016a48bc5bf09be1aac3518269083e0ecc1ef83e3063e254c39e862f002d016e275805a8e7f0ce439f429b841e0a6a47ad0b102b1194e120865286c7276466040a981520d8a061c0c3216d1ec630588f48bbf177c4ee46d38da6269a3bdc2450f6112762b1849c8d3718bc3bd433186621a6a11cc23908c52076295881c8f030eb43c048bf8de622fa3b5c2450ed521ce12288728537080414d475d81de1d722ffc40723c1016e276805a8bfb17f42ff8784921f0a3c12b801691d316e42b743e587ca22aa412c90f16a22d5428c8b4e815f145405745d782b2124c79e45d182b2447479e445f91f2269202dc4e500b50f961f28b0080b70a2402d415193ca122c2e841319192072c0e48de280b704c402d83c700f504c602d83c702a2113c2eb82fd02220bdc26989f5003a17dc09885b9083a005c15582af140239ec7428deb12fa117a098c3c7089e0bf4098814505ee08dc00e8a7b07be09a4041893f11d2029c549897b122e25f41ce82a7104929ee0988145078e10bc44c88b9127e0f9440c83b294032b9c2458a5693eb054402d89e1819a4872280c0110a0125fe0a0812f0055243e500851f0a36312a464ce291dd6071c6ff415180b60f1c0a842b5820a243a0a8c4e502a201ec02d85f713c21a2473d895700f6195c14485f50bde007415a88c912fe10546e8812f127d25fe00e83b30826097c32b8dd1028204bc44c897f005523267a588c893c3016c2fb815100f6007479e8689056a255c73d42b5820a0a0415a890fa23a18cc15c4689937e122c90442b58bde17d428a807b1a8217dc397828905020ad400b85b91262095c04384150d110ad61cf8105056a18340a0890e82a313940a849c38196011a0a8c07b00b617dc00e828105121cbc0a88087083a105412e8689157639ec0f589568d1317d42f7839f128214540d98321063a00846e8801711f218342d58717170d0546144804700b617dc397807b02b229342fa85ef003a05442dc841304be005c0f581b3157639ec6f58a3f240e03b40e28d8a83670e7c4a085150d1200846e8860d0639054614482810bee0ecc20f82691262054400b828f200606a40d98b0b122f3a6c74b86951cf5236e47c831e8bf70af415d810b1f9d0f8630089c315e1016e0fa805a87bf097412f9196815f23e4429405b87be02bc0a1805a87bf0bf4057c1f509ca254405789150bf63cf4639805b0502300438b828909ca42ac1a98f4308ea0f8446d848b14f20f7c53948dba1e630c2368c6d1149917ee2fd805a8fd32ea41bb8b9082b3056416b87e91c250b5e16982d11c45056673d81339d160b5c70840af83ea02ba06ac70d13c102be02d905712a2007479e80d5011205641408289072202ba06ac05b157e0a041c8905712a22a8c73d40af826608c4639908b051e06a40f4405b89ca016c05780d5122e159c73d40d589ca016c46d83531e7a007406a80af0bda17cc40882b50486245e27680af157d204628a856f0f5e16e412b83e30b55090e4fa8e7a81ab02bc272805b0502236c2768abb01aa39ec1a989f50f4a20442c38419081a2c647e786010836019413440d59e7a13b40e190b10926090c88e80d50f4a3cfc008820d15e209a41a9841308e1236e057882789ca2542121d11d21163f3c48a40af89ca016c17e82f7020a02bc41382a709da051446d8243122e39ea121c2431d2e3a6c34a90aa91b7245400e87a91519209e272805b015e24547a482fd0e5e12d417b8105003a0b04140814509a6236c1d984150106209c38b8a7a815f139402d82fd05ee041400e85ed0be60a041448aad2402145443688531262082c1098415127e02bc2558945087d2ab6272805b05fa12d417b8105003a3f848ac81450e1e2ab420a8a7a955b0ecc546c01d082629ee580835294c31454429424384862c9249ac25f230d090e19c8242926316e412b82688f6705348da46d186722ab21d9c41f226209a20fac07b050e07d408181f5050e0a2403d85870f663e1c0f541f580b6139c02d84e90da21ecc13283b30bde17dc03d844500b60a041438289003a161c13183cf09a207d41a6825b0a2a23e419189351262277c5868b33166a2cb49098a1a926b17dc00e8b0b120e0ad41598b2f16720df457f41f580f6161c14482870502016c3d983b3088a17dc36884d1079e098c1328a61126207d44ef8b2283eb0bec14b801d064a24d419e81f4926324c457f41f593be07d2530c2fb0bee007443f8935150226ec244847b14f526ee591838113ed24d636782ad165d24c66c2840b218907d658f8b33162e286c59a86bf049a19cc0fa487f8a161b9e2448495a42a29841ba8a2887671ecc02d8287051201ec2c38f87222a0f44007826509a2129c27384e907660d1490885f9129e24542ea8cd307e612542b3887f1261125649a8b371b0a277c4c4840b080238e40e48f228767)) (q (ReplayFast.packedGroup 6 0xa24143855d0aa6158c2af84f7031a2d44378844f14cd2d362a98b4d050a2d4c8b685630f1a11340f38f8296a745b42b1878d09662d4605f8b4f82b229625a6c8a1148700fc47148a188a229fa378c8a10de116a6305846f07d605fc5a385a91486113244dc89b05f9290e2d4817f0c1611bc1f58b470ad9226e09590928b53182c23982050b5241844a745a982fe182c23783eb1936182c2398205169a2d3c0bf846f0b5216741f58553168e15742af82130ac6098c4d28a4311360af42749146969f157c2a990610cd5226e44d832f06e9290e5cb848914852d36305846f0b3a0fac1f3847302fe157413185530426158c5308b470abe13a484991471196469431c8b1f10312d1e01f84e901152d063228b4096871b7c2834b418ac600fc430900512bd2cf601a83c30fba1dbc06e800b023d2cde027857b1e2a10242c987d30fce073c2a48f53044e2c746a64007881215dc0034b2d81da298a45ec4fb11791de60768778964329dc503885714e52c7e73e84051d0d2b4e61a8ec4950f083410281e490e73dbc4399186932f147c4cb4a5d847e35da4e7c61d139d28760b1831a8ad71f4c3ee87d51ea61d4c2b549cf8066045a4c3c713040e15024bcc4b5129b02c400248d991b23bc477586df1ddd1c063808d4c91f3095c4e74461806e11823c7c0f7039205ce01c817302491d3e2c28a868cb715ec7ac46158afa19221dbd16102b10dd674483178c263a1a120c24112320c5c4bc8994862f090448c83170e9e00aa1b9c8f9130e199c1b9409b8bf60dd41db8bd7013613b456943b78912297204dc3b7064a17ec10f837306922f8c19e809b06e21e3a1dbc8f9130e18541db8be306e60dc419c86670cb60bf408883d48cb723e44c385ed0be60dcc1b880ef0292052c530809a8c2b2c7c1b943b791f2261c1b9865b06e20edc2fd83750c2a2d722fdca1d16422cb459e43b78bf60eda30ac22911f2261c1b9865b06e203bc2f185f30bda253430185ad0c2a0cb404d920110d52cb6272848916512c862458a1c86e72cb45908373161d2cb61ba837d17212c7e47c898706e2495258cc86b108123e61c091fc8317062c0c189ae916b23e445a832080d701ac3a04aff8b3a2bce2c0913889430b54250495f80c6104404546cd99ee24721e2c68112bd01f60768f7d21a201f2003c7e7000e1b3214dc1c300ba003c14d81db0789007e01f8063003d2bc62238f64913b227448b48838cf2016c74486130cf2127474346798cf2016c1cc86ff0cb2220c0668abe8da31b4419a8333156d220e1cc805b11061bfa576c9b31e960c82574c68113663d2c0fe467980b619e2556c399243927561668a7e872309fc1c8449d8732016c24e86fe8bf703bc39485b70b76275224ec88304ca12dc1cc805b209a097c4d985fb15d2127406685bf0c720bd455d85bf0b5a415c82f8aad244917ee12f805b07324134317827f04ca26cc33385fa95d313b424e489188720ea224ec659093a220e25b888a893b415c06080c70b0217041cc8267093a12dc645888303cd127610282310939016e1cc90570bee016c53f484990923e5a441c20d034e224240cca6317e21a745fb473990320d32296c9a116ad141e88290490bd10d5e8908738827f04fc02341a583da437484b417d8c3e03dc44140fd845219c419c8b94812f0ce4338860301a6089c0a6852d247e42943e587cd0f8e1dcc40481ff0f1205f486980970a0e03f41ab807100e60692573c5c704e5037601b80dd20812b261999030958f33f47e24aad845e08a457648fd8e1e23f2551d0f50e710f86237847504260f82266c305062a14c2151c2cf054505a62668168951b298c2418bee887f083421f43cb8796011a191c8f9064529ee3868c4493eb12d422a4323916a0c8a4f9c4b5083d27961c08aa093bb160c1e8485f90be0f424ecc44b0ded269e2d08f9892fb2ccc60784b1182d05a6034816892f7071c71047a189a21e824bacec508063ab24b8c23b084d25be11e842682af2ef456e8157158d254e2c98250927f1b2c39586f8922f14d41f948c5918a0df44f948db85860e6a460c975172d229e2e38766914b16cc34f46f18dda1bc44cf487da3ea3b3a428c8c11f59197e8d8865f0f5d1fee3098f0a8ed3035426747678af2456a39dc57d0e751cf626b8aa48e731d0413447238b723b2c2bc8ecc8b7315d42b98ece8a9f086c48c80a88a2b183c8c444df8ee6202480d8d23098d10fe109810f11310f963fd822f16790f8e3f0876686cf0afc4528722859b0a1c02d4243881a11c210ac68111b506261b38851031106d62a78a8a83673a1474a82d31d9103ee053894480b7016c068c07b096607d202dc05b0966016c0d9866709d606cc10a80870112105412e806f0ed2016c2c28289003a13942698655095212dc91882f5052e090c2f7844f01f6280474281311cf605444a287af07ca10ac06882ad087e0b3207dc4e5003a0dac4d28941102205240da83e3104a13e407d8467892a10fe2458bea87c7229c74a42438b0a2c620d9c215010e022420a825d0ed2016c2c282890502007427584e5095206cc32885f70bda090c2fd845f102210fa121c01d1b1a267455d8242836716141408c43214218dc39781b314cd085602d85850512007410a83e30cce13942698655096e0bd42338269082616e439c8b1888cf) (ReplayFast.packedGroup 6 0x109c66b80a300ad067e0898ce903d2067c63f8c55022633a408e80050e4a08642c383d1153e261c222840b08e6299423f8a6a83d3261c00283cf023a29fa089c11304ce08e408e8005073a081c1078c7f19de2a7c1438cc510da07a2089c98704ce0864392811308e608e41ce8ca918fe315465c8f7d0ec2210c0028ce3196a12cc67a4239800a047438d872504321c4c3228dc511c2261c396847319de338c66b8a7d09f633742568cf513b21b7c11c41e38e7e2b2c57a411d859a04741328542833f184c677411d800a106408e806f05410476002811d081e104463a82cd0c2631e208ec2190e4a11d44c381138db6001203dc04f00f9015e57884471181014e08c8876801b0204042802a800b067c674800504c6003462a4005998201ec14380050226125403d827d011205ac21e8ccb0aee0eac1ce839f006e06346278cef1972326430780910b8e44dc2508cf503c632f418082c700a60cec2d986932192037422e886910cd014e048843d0b261ed43db8f5d0c0a1c1c3b6875f15ce1884312805300ae04746a4819b044221ea0f1c39d073e4542089c07b050e332c0898005006e10f42c9836319ea1a5420281e286c70014058839f0cc2115c4654113999601ec002827d02262c4c197809119710cbe2bb846083c715dc8284113833e0e7c4a68aba801b0014665819f203a01ec674806f092a10f42048593009e00cc1d5823b073e09f41438cef197247840488f150a92073c06e87dd0d1e05ac0068113069a0bb464c407b8bfe0a040f1807b1981078e0cf8ce9064a17fc24a87bd125a00140c68325073e0b340f182f5065e16cc1b18a4c83c70c941ce839f059a078c884832f11ea16cc52641e3859a081c10780b103c60e7417e8cc512c217dc1b94961873a2c942d9850a925b13bc3dec325033e332c1cf87bd125a253417a84eb080a24721b1c3631989253625b8964925b1ef419284950bfe332c21e839d073e2aec17a82cd11a6424c1fd80630b6634b46878d0506020d445dc47bd864a12542ff819f19960e7c3de82cd080a234a3dec39d073e259431782c1059a451a24ac19f05430a8421e41e983d212522cac5770b2917fe0cf8543a26633ba0cfc19f087a099c62a804f04ca33040028ccb073e2a7c20385ff0ec60b34677419f833e33144a68207041e1ef435681e9179a150a3dec265033e332c00280370d5a0b0c3478cf51e9215f430b8fed1ee91eae1ce8bcd161634ca0cfc2670f56332c4a68c7f18aa03b413e80371972067c6a4857d12c1067e01b843d073a315465c8cf5009e02446a482eb0eae32f43d0819e8f57099c1328ccb087a326462a91371982013c0ba828719de15ec0e784a107ee0ff467a8aff19a11d5606684568db735d41e383528b1f226423845479eb6047a1adc57d0f5508fe1d5805107fa24b210fc4090129012e2bc861f00621cec2ac904b0db6012c3e9409580721cea025c54503a2087c3d182a30336151c30f80f7047e00e41d587bd06b6171c3c2804b0eaa163c8a5404b8096025439847bd8ce61ef43dd885b105a183c8ca486f8336438c8118c7710de1c1c02581fe816703b450d400d816601c4006495f9e1e3cb43708f2a922324440e481c71c09244650f8f0e8eab1d544319194820f1b842bc81068ecf15343b348e981ee30ca39dc73b0771239e3718e408c9315d432448c98aee187c324c6e30c9113f671b840b09f919263248fe91e2923062aa844090db0a242bf825f093a17dc7c389dd002612cc5e6826524a2056443685c12372166c53f872b09d231b436584c5063a2aec0988b0e90db12cc39485b70cf913d652684f514b11a9e1a186a10d4d1fa6048857b0ad11e96849912b02860a6a3d0c3b114b90a6e4bc829a8c8310343d0412992f204a204dc5f7013506be01f895e821706bc48840a9821602a20b8c1710c810db6077836c8de308344b346d58f5e272234dc5810d35015602080548d330fdc59c467d948a1bfa32ec98b0fd1182e4f18812836f06dc36a920e8c030cf445644db864e294221dd1690d3103ee22080fb08750f862de88e8860713447d442118cba2394473420184023bec2008db684030ffc2058db4826304c44648e03038a38aa06ac0d50cfa13da04dc2cd01a20804144821116520c0c53f84f515b2026c26d8b9717e20e2e08c843086070a1c53f84e9230639ea100c2010423415c53f420191820a2404dc5f3072a034404d8f8724a1026e0688aad1652298c116839501de17cc2f682010136120c9358bef0f9a1f1c140879f16c2034c301802d01da3f4c6ce824704222f5c0cd81ff029226945dd83031cf508461ca80ef0d9e0e2c3d2886d0c02007a04dc281072a03bc2f9809b0d9e0e2c3d2820d0c022cac546420194c60e5407785f3000a0a042458bf5151a1cac82b8ded01361b2c367838b0f4a21b43d78201042216941f0456d807e106c04544fd9b2610146c743e795c205fe2458a04825b16cc292401f8c1611bc0bf812d003e04b41f3807b09fa15b44a745a9865a0f5227ec60b08de16942ce8c6287cf04b4305846f07d605fc1f384ef22d90f9e0bf83e7025a11462738a7e87cf154c5218450825b16a4305847301be0814106846f07ce0fac0bf84fd04c62d342a98563050e0a043789115007e2d042fb802b011606c4397812d133212cc4888b4e8de3))) (q (q (ReplayFast.packedGroup 6 0x14c40718237048a13948a342458c5e0ba41c782bf01ae14c437a801301c608dc259813500361bcc377824509ca198c32c84d1157e12b42ee88ef128a2a32071c6f5026a1bcc0f784ed14fd035e37a838f026a0bac15d86f3040a150406b9265011229fa06bc6f3040a150431782e9071e0afc084801b004212cc15d824501ae1c7419080e304be0974236864b083e220206bc6f5002633ec37982050a820ba41c7813518fa0aec377863908ca1b2455f866d1d0a2e5406b4391899614d215dc2e9071e442209ac4b31f45004e1cc8703019a0e44175884f0cb2415c31782450c7204d415f82bb0a66004c00d860d043a19e453f84d321562e5433883899846122c53941358c5e0b94441813504620e5c8268c8b109e0e242d384090c1e00ec3cd8061064110ee2d38c8b109e13ca016c02d0875012e016804a8e7f00b44374515805a1452396c02d10f51c9601690728e4300b43a3471b805a43aa389c02d20e11c26016882883ff00b40ff4707805a1d12380c02d0e111bde016882c8ddb00b441546cb805a1e22364c6f30dde0c12360c397100d1a4e11881e51abe08342798fd68ad7013c2c9856a80bf017c849460d82ba0a82302c981164e241a1edc58107b615ba2eac01d0f190c3e2ea86f5061e03bc3d445d59382253c2be430f8c0a1bb4187457d8f5216048a7857d0add027e04e809f0c1906b60d687be8afb1754187454b8b06167c2e043b98afa0ee443c87d50a9620d231ac09103961182291c8150a450f0601b83c08b970a1c0f545b9850e24022d5d1431d4d14ae1c98fda89e70074042808105410fd61418f9d11fd09ee1318f32825b12cc274827b02590f667408e8309f63a12191cdfb038e3b22186caab128909ee2fb8120825b17dc1e384b504f604b4273891d0e561bdc37f86a120ae1b2c1b884f3069a227c48e8cfb14822c345ce8abd17122f6429583a502961f340ff80d316b109ee13d872b079a00743bb859f1fbe15041018265064109ee39583cd003a1ddc60f8fdf04f6103412b85aa84f71cac37b82ff0dfe415c36583cd003a1ddc2c686c7183e3f7c09686d9079e0c34022843d0042006c8a384d104ae16ac1f78541040a09ec31a8af106460f642dc83f50c263b1c6fc80ed12f6286a1facf331b12360c6cb8da7038e141c6d543d99d9636a42bc83d90bd239921ecc83b1ea6427c72743239d9a184c767430d803a09f41428257064616aa096c5f7003a0c341e78fdf0e561bdc36583cd0eee307c363825707ea099409643599b060f646c4412d8e5600741e683cf1fbe307c37b86c70d961ddc1fb84e704ae0fd419286ff20ae1ae41b885ab07a606bc13e828506460a5c02284d1025a36241ac8693155216cc6d4435986b236a42d98a271696053408e435999f604645268c2f0912291a096c12d06b2293434985b300ee14945234359825a1a4c03b81190742172c3e3814d0f720d6452f469387421f1c3dc83590912280a1acc19b06b104b6096848913f504b603b8a27025a2882191c32321ae2ffc5118163085e0fba1fac941063a008421e430d879a007439585f7061a1bdc3bb86a107ea099c2ce8693096a45fa353c5791d151a4e18683f504ca0a1482b84e715761a9c25a86a487eb1cac2fb86f70d8e0c3414283cd20ae1a4c25a83f5003a21c455d86a50d4f122450b4693861a1cac2fb86f70d420a1413e86d909ce0d3455d8e891bd612d487e89630b72098431ec6a50a0d189670f80391d4518866fb8ad71d2d001600286a68c1f00144cd460d800a22da120c00504811816002874e831700140c541d7800a075a052c005014917fe002889c899b001426645dd800a245a189c005062516a60028b108a9f00142a74549800a26ba02ac00500a906e600281b88a8700144b94535800a267a299c005132914c600289188a13001430641d9800a0762271c0050bb91386002895c898b00143ba44ad800a22fa252c0050fed12860028534892b00142994491800a14c2247c00509c5117600284e0887b00142624427800a1292204c00509210f6e002848e873f00141ed430f800a0c3a080c00502010c1600283048437001410d439d859a0a321b9c157177616a456c436380a2073a19dc0050c1a00844e5430182ea384a162c33907490ace1198fdb209e242c0f542a1800a08c43e84277891211ec53842398e0e18f2111c393243904ae30092030255086600982b3125d083e0e38b3c840f198491c4045808a124a0f4c2c505a2383a0e9c3392449067e28e86bd033a088c3e687c90efa1f144188d2f03a640242848fcb01f21b220c4c27704ea250208ec227200e4272089c5930e01015e077827f01960622002c057000a12cc25a811d05fa08642749135033e044c1ca839303d233d467188250d2a33a208ec005096a12cc38d87250e26081c10787210472067c1508a4d043213a40029135096a12cc089811d0e360e743898207041e079c37d87ab161647bc2d98d34854300142598057073e0e7447a82c3096a1c6c3928713040e083c3908239850e0a140f286c08433067c02b8005096612d410c8cc100ae0e7c8898aba8433001425a819f040e083c1cf81e503d22a745898c7e83d3015c660419f80ae044c87d800480af015c259800480af098c0cf811d000a1914677811319d210f42c98cf50476338c253913519ba) (ReplayFast.packedGroup 6 0x3c4bf418195a20cb45da40ab859237a2017c46d1b3e00bc6f7405f8302017a015c899005602ac239441184c6099c44743e9803e0fca130c2611bd509ee27384ef11ee0fa4799841b096609ec208888f1aea06bc23a80e10ad910461338f328807104489043e99bde00d470a42a3845a0fa2055c0ab0435087e340885883a3100c3c241c1938a3be2025c2cf009503de30f803707560b3c42380f7043e15642a281d10fa607040b687a30e7e0a8a1f4caf91a11058664d831e804b0584015889907d2009423b46338c7e229223ed1531ff901861318061083612cc25a847d09ce18ca23ec4b50966106c030863b09d20bf40ac8e7b124e276c23e92088c7712d4259841b00c218ce17e81590ce9018620d806088df11bc2c78105128d18b674b8e950c1b18a42d9882480c312cc030803f096a01b4223879d168e022c0ca831e857f007c890406180c20f3404f406180c212cc25a8263063d0186274803f07a2139c25984b50c1a10b4217808b04ce018415f803f01de098c17e894115763ce2306c03f07a2114c15fc2cd12860afc3ce8263168e12cc2eec4b5063f0bf45a742bf84ce0b344798645096612d4709826d1aea139c27484d104c6056417e8a4d057e244418f85b3124d173639e81ae8b972644238862d0c5e10fa2dac42d1321169e2c085c08b47384c73d82c71cd9107e2ce841e879316741e445718d2a0ee22adc90d1e2915560ae90d88aa7387c74b82d11d0d151e24484850a6329541968a0e884b1c3438a871d180210f2201c66f0d7618ec365906a83bf077c2d143c9882645d214fc29f1d050de601c912e863f098c09842bd82322b8a10bc03b0ed5027e04f8a7f059a01b420d841909d613b485584d304ee0ac40768a75140e085c53942b19bf2184c6fb42779b56184c6d442438dbe309a04fc09d08b2027c2748cfb09ca139c268810f14c6460c5fb899315b22fc45b0869d0ce20ea406986030f961f1c404885b0f3e1b2c263861b0a8d043e2448b20813f006425a806d0f7e16d400c84c9013b139404cc277151901b604f8243050a098c03684b5191501b6121825b01320a14077809f0086006425384b509da139427583c9013a01b443082bd021e0de41a682b1063d0de607782b7063f251436d42bd850a027c077898284870a1404f8043096612d404e8c8b05fa0564121841b1eca155452c8b970b961a62121c4b3050a12d40ac82fd104e0262067c2b90c660af204fc043096a033c14282430836027a159c30506c210f2121c09909ca010c04e837904861b6a04ec09d167506f62458c308133006425a8f65094e155404c81bd13de35c438b8285109106f614284b50132213c7b285551f2600642ad8557222211c423184b51916213c259801909d2139c15982330a8201b4212870d037a096c17e41bd8e7214cc0ac831f0a6a08045cb40998c8a12cc2e683791eca156c2538043013244a429340998aa63d942b884a7096a12cc8888019080606f46d381bd1c3a06f413f80311d7a3b247628eb71cc6397c75683b101f218742c88099047a22a2201c5531eca15c42538645096a12cc88880190a62369475f84031d5514c613f85311b4e36a46d68da31b2e36842c8896e8a630a142fd827f0a6225d40e48e8f08063a5a298ce230a6225d470b84031c4a22f471d45539eca15c42538645096a12cc8888019050a17747908f271bae100c37f8e990bba3c9479486e317f106f65f98b290a3a2fe200cc40d0966006425a81bd0c8a3d942b885a7050a154c2eececf1d323884763880d1b55172e0ec823303e615047c985dc8b4f10340de8645094e006476041bd837a0a1c25a85a703d6172c4ef85fa8b97172c6f081cb0bf5172e0e485fa8b4f07ac6fa8e951c3a07142fd4441896a172a0dec4a700323b0400c840d0b4e06f42208df91d9618346d541bd8966006432084b50b4e12f42a98f330e4637e47108dab1d9e03e43c1861d092e3a644028761037a09f473346419d8e0066206801914fd18362058b2c8aa710340d784d7088344542a991208033178c2d384e9003212d425981af1e6611043098ec50e463b346fb8ad316863992220c27d03d617ec3098ad280330a142068f650aaa010c25a8a7f09a2190442f801901c244a40f98233088215042eec70f08e5173614286fe8b4f10342c1859d13ba170400784d521e9151e2448fb50506173402c85970c161e042d891948a6b295c24488d28a63384c37088e68a5f160c8f690170b8113ce45d848e899b1d7c3b681c70a8d0c3e18786511229132e00e85530aba23e2250cbc308b6207c3f1448d850e0562236c0370066360a232cd9b1ad2362220fc41315e5102609885fa872f461c12b887286cf095450e4315829607141ea43118c221b2a08ec33302390afe2468b0c85771e1c54042af9c3a0b54764428b8f9e1c02122c387055e0bea094c1290f4904d6401828a821314bc071c9971522146c54a40d782320df470940138576035c1a086f3071e1bbc17480d7099a1bd431782bf026a0aec18a86af06220c94259801b10ea004c31c826504c6091407181091a0e2d5c40c410989423dda071c2bf0212006c11b80e31101091637a80d704ca0ba413186f3071e1bbc266862f06220afc084801b00260aec47684e5046e038e298846d06cd035e37a862f05d20e3c15f801301ae)) (q (ReplayFast.packedGroup 6 0x13ec05b87f10fda20043f084990012022c70b845b049502de25a8e1d094e386c27d911f05023832001c093088a099c25380d100063b147428ebd0d2a15d416a8503109a3d7c129808b1d59000e01a8093094e111406881c700063a0c1ec852301f23d9c0bb87ff0eae1fbc05b84810845000e0e380350126099c25382d50aa23afc34a82c10fea1fc43b78761105e03d40928003016e414c079822701ce186430d81ff0c221bb2160c4a7088a099c75f825301163aaa129c3ff04a504d622580d11bee37ac6f087db1bea37ec6f9857505aa140c30e8134851f129c25a809f088a034414782671d0238647548eb51d763ae430e82d50d2a0ffc444428f813e1114045c063083600fc04585cd09ae0fa2137c09f096a0344232828f088a368c6c48da70aa2129c6d242538b22116c129826e851f027c2258d82851710b423b421980aa47020f3c6f315c903ee00e89b481970b347de40c983ce160407d801d083e0324065865503a5079e25b80c909da03ec25981310eaa09942c080fb003a107c06480cb03a618bc6e8841d095212cc09886ad138610fc1479235157613943288e8508ae3e94084827f1cf63f0c245891283a716d41f040cb819213b406486ad0c7216b42728a930872074c0ef40c9803a1ab441c85810192032c23e81e714c2084c40b8a8083cf10dc35680cb09a212dc2c0915309d211f40648af30b3e0074259841f026203ec0f38c67061a205c22b870b01c245b410c82651f4a09fc17a87551386221c1b685130581086660b8ae316d630244698bc1181e180c33d828b0051079e35680c91501032e0648437003a1ab48a9841f0b02415c395830d01962d142418a268197199c06486ad086e04c4256903d15e6167c25b8a4d0196099434d8e110b46072474240cb886e2bcc35684e90b3e20e400e8581064a2aec34d899c819310dc00e85810d5a46e441c84a90966107c09880fb08ae113405180cb096e08cc80c80c90e1635c4378844303ce205c10c843e819704c407d84b308ae113405184370d5a20e42b18443019612b40a940cb803a04c407d84b308ae113405186ad086e2bcc2cd86390b5a11f42748cfb244a14d406585368ac716043569153086e107c00e80fb061a1cac2748af30b3611f441c88170426214c29a81310966115c070916d0e16167c1328fa504fe032c1b6887f1cf5144e33382ad164910de579859b0952107c35684b7003a16048dc91531aea251421b820504261c121bcc3791c2903ee34f80990d5a1a7c132826715e612dc2c084a90b32158c41c855f0b362bfc21b8991128a03ec10682050bce144c38c84f68d3f1ab431c85ad0e3e1394855869f10c61f3c9318f8b14e91c7e35684ed09ca144238bc0cd11151c3e5fc863b172e240c5fb4701881638fa2e5c3c7013d12e601f8585097200743ce801f061e172c26b83f28deb101c3bc436f9e7e0dba379cac715a11b160d886788d5313dc00c913c8c4f01443d041f7870607da207c583081e497a2bec32508ca16ac16a8e1707fa38520fac57d0cb207d432c801d0b4e0e644a545a78d8e1b1458c457d8cb23e3a2aec29d012d0f6e1ed86a90b4d10ce8a9867713210c3e01f8b3e844742cc5364131859a12cc13386f50c4e15f42db86f3061e12dc14482230e02167c2ce855d04ca160414380470866250447d88d31b3637ac09880b28867113c219842f0e1e0dac47d850b1d2a384c5918e7b1b3a071c0ba88cc8e1f23ec469813116451c0613386f50c4e15f409e84e90b3a166413285e70c9f11d46ba457da29e193c2be46f5859a1bcc356847c8de717dc187414b82961c92377c33520b51b26114880b07511a4e1c08b328d0b326c0c681c28a4703e427d81770a45078e52b848303c5075e2448485141d066e35f901f1b0e19b414b92230ded051e0cd86bf0e5902f68a3909303ae051a005cffb0fba1d840e280bd001630ca204c1eb081119de2ce914e8c03166c8a744df84ca24d224bc89f0d0a0b1a1cfc4df0f9507c67e281f12015078633b849683b70ba445941d5826e1a4a094c387054e1804901836700821824544879a81df1c7c87b40558252076c0f0904f01de0754060839f00aa1b2436dc26513e51b2606686c9026e1b6c27b4129819a139409446c9895603040f080ef026e13540a1805516ae0d32094c0c10db604a400e86c901311b6e0ed86b30a8229fa364c137028625fc02a80e10e711aee13e82fc8d3b08b4535460f8c5e183a228c45106411a66537848b182919d6117867e8aaf1b7c40744a19b623ba476a8eed09423b9a16bc5570ce90a4e1c1829282670b5c0994219802623aa010c02104310b1611482c489970d042654241848223c231bc3710c6d0db61c3836c8ba30b0c2e8418b8082062a279c4f311aa123a342c2c905aa383a14fc29f1cd50b1e7118e79058e227a33cc109091218a233ac5650c5e231a0d8c01d1aea10ac0d883cd0bea11320d8c42b0362127c59783cf0196113a337c4730e2e4052299c203042614ca055cdeb015637ea325c39313c1190621080b108a518ee4aa8a070912139456c405b80b61bfa2a2c4b305f914464aa833921550e5e1cb913085171af4145450f85aa3882236c48514a911466c3868518e504ee13e8908802b1444287820b212900460a2813b157e13ac09d814508a22afa007c0150022) (ReplayFast.packedGroup 6 0x2474644a3819209a21bcc8d10da60dda1a2c34509b60c9c04f434589120d12145c377072e0a2a168ce1d1d0a0b4474a436793ce0de200ec01d06cd074e00e81d28867007421944a1803a169a16bc01d05ad126600e84f2825300740944025803a0092015c01d0055120600e878a88fb00744c14477803a22c20c4c01d03110a8600e82a087c300741f040d5803a0352238c01d0c1111be00e889a88db0074511446b803a17fa22fc01d1169116e00e8768889f00744bf444b803a2042222c01d1339085600e8214888700745304441803a149a21fc01d0e8510de00e8b00885b007445541f9803a07e2211c01d165d0ffe00e889882e300740b843f1803a22e21f4c01d13990f6e00e892a87b3007436a43d1803a251200bc01d002d0f1600e886a8143007405043b7803a14da1cbc01d0f5d056e00e815a86ef00742b743118d7a19c418890be86db0bbc6214219879e270a080c10104310d9e32f8b0086b7461c0fe84f6868b122c1938bbe83f707ec0749030864715cc74c430d81a209a2185c0b91bc10b1e275885c85070f1c036424f89661bfa0e8c5e503a1079e0f38aa0849b093c72d85c71d4904962458a1a801300246f6806d08963a6409284190449049625a8e13001237b403684471d223a542258e9900c236742598e9b0af2093474b8583094e3a4c09285c10a9616344b88e46849b00246f6806d0896068e3098e98801301846ce80b103463a6425a80088347068c112c6131d2d068e25a80b100c2367400480c91d3612d405880611b3a3a644f88e9503d6277c37f86df145104960648e9b0d1e1ad40cc8e7a8013277c06880031d1a384c73d81750012032474d81590249002673d817500de3a5c3fc85770c0e00240e7416f878e18ea095c3b70205032e065816f025635d20b7d019035a1c2c2558d70825710ac4f7866f089e12bc54340b7858e3052006c2cb02de039c1928223066a296400682a706ce04aa006c0e702de088c19a8a5914fe0b2c192800d045e122c52d81a314de0ddc1d387cd1046089405b8a1a834725b453f400d9e3a35d453f84cb003a29ac5ed8b690c06068c3e3879f1fa6091c06c800d0cda1c3438a871d10720f6c38d8c15072a1d720d1ca6b17a2093459886c11829003600e80d906aa09a46388dd1001905be073816f0672088a0b7c3e701cf0c2c27480e706722b94502816f15a21afc12687c7155e1e7c165832501a6180c14186cb048e19c48c38adc82df13a419282cb0616039c19c8a05124e46a43f28add0ce22b94241860323062b6c6338adf0d7a1b2c3e38fc513d22a82073ca6d0616305c274918301ce0dc43498377046641945ee40e789d22b8c8c1830b182e08a449382cb064a0e9c3e38a8118ce303c35e80e720323ee438691bf17ba068c38980d30fc9039e6078c1704520e9c3e38b3312fa067428e80e7127205bc383412b803a04aa185c30b09d2271a185c30b09d2460c493801d059604b48308203061a17ac2f88a60861b249c00e82cb089a10b4530866502410c2e54090db0672120c56d42cb91a60b2c2458762859713a438842718cfe19d434e41d589a2302a001c1e9000504c61668a18815f075c1f3409f891211b2001c003079e027a001c1cb050e161c14082cd07a2075415d800309ce13a42f782710c8a0d1400e80d1059602bc185813122a6152c22f85d111ba49c2057c01d0a6a0cd405792708617128410089ba859703441f8867704d1075600182cd0b0e139c2748345003a0344264830f086609a4032c4d10e81000e1668d75068a019403784b9000501962c38345059a09c44ea82cb079e35d400e80d1050e01940ea89910b1e1934251846f063d07562c38345059a09c44ea83cf05960194143885d059a034413481310bb901961438d7513aa0074068843304d21cbc032874100d60e5c6ba801d0f5e44c4155862f0bae2962032cdd103aa0192165cd75003a0344490847308e21ebc26b874109de454c1344271859a191422041e98bee027a0e5c06f0615040e2d181e91c220b2c7354037859a072c08180371cea034414082870512099c12f8e6d05ee3cf46f48d990c0a0d6c166801d006e39d42bf80d11cd617bc200899d1ce219dc34780ed09ea225a0e5c037019239d2081c5f7006e39d404f82671cde3664203809a806f0c8c2fb832301a209c401b8e6f089637a41438e731cf239b417b8f3d03961b8c0818b14806f39cc1388e790aea0c8c1dd840505120ef46f487dd006e0f12138c30d07b20db470780b104e20c8a1ecc323088a39bc73980370b2a1f741e2c76105023e9472a903f1cd90db62598e6f0b2a1f743b08e73038e1f041408e5486b71974593856686470b34186809f1cde10142ca87dd0ec2026c04f8e6f17f20a1c1408e6d1caa0e043e0430d851237a2185c4b300050b1e5358c13173e484c60342c1806e1302147c55f0b3e4552137c4e10c9a1cba09ac1350975094e2358b3084970b2c1ad41d581a2243a0bbd187078a13da09ac4d51f51049657788de823f18ec08c85fa821b160c2e040f586160f1c31440b7819a0752045c6eb1d1101161738044800709bc147809f096a106c253844504ce04d422580d100063b247118ec3064600d42a884fb01f2148c16182c702ee14e40868765023e05ac1878a7c8007111413384a7096a000c70e8e1b1c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba08ac115047105ee273807707ee08a40a88371036a06c419983d702f506d60da81f5018604920dac1f5036205441b88b31144a13bc5538077154e2b240a684d5169106c60d584eb14b106ae1ca815182a2196406886fe82a3196439484a10df5035e0ef815101ae195a0d3c1d908a9012e01c804a83431fe4256419f870e0de209fc0c7027d065e19c86c882530cf40944195826e10ea01cc0390495062e16689bc82fb04dc0c54037806e39da0b2c0631aa905861c0819e827709fc09d415d806a1332098c39106090476167817c82370b0c2eb40e1837a29e206fc9a91b35027e15d809880af0a1402b40058692001204ec24f1e11009e0ca802704ca027406683f7068e065401384b304ca13a452c8137046207940d581a7068e2c6c1a082b8813b0064108402784ca065441b4007813a001c06f802709aa19da013c0df000e034404f80c9050e0bf404e89d504be009c6ba81651ba20fc2061c4850851001e04e84d3000e12d404f80d1050e1512003c0e1004e0a2404f89d50bea17bc04e80d11066030c1658e7d1bd63a1c6cd80ed000d038626a809c81870c342fa85ef106644c410840258186009206fc4d30139027e4ea85f7012d02760988097050e034406f80c905fa04c404e810513aa17bc16682890502027c90e80bf046e038433b859d03721b3c1e240e1850e034406f80c905fa04c404e810513aa0b3401380e10512487408d83ff0bea0a0404f83d10d9e12bc314850b1d29046e1668d7481bf0b3401389d501c2037c6ba40e1828a086206fc0d1059a009c13489d50bea17bc14382810262027c08d821301be03841ff844307e2042c12c82fd05ea1b5c330872f0655046e16680d1004e09a43a089d50bea0a1c1e884750caa46c405f84f681ab10ac6ba409f93aa0b340d8409d81a20a1c17b8097859a005a046c0d105120a041438e7d1d0a395c6f586351cf5005e00180d1011a032404b8a59004e027447789d50b0a0344199832703ae027c16b815d0cd6005c0fe409d8d320dfc4ea802701a20a1c73d83450666128c05782d7002d025e2738097011a02744ad84b709d2058408e828704d9025e27384e9011a25ac09a84d1032d023604e80970236023401184e903420a1c06a41a1826a000c0688b1e826b122490440d58afe205c21988390bf211247a1408d8236025c001809d01a2275452c8027026a0dc4046857f050217bc23b81331e76030c15a80d51a82113a046c8ef05a6023209ac11b012e009c52c800301a20a041438f3d091a3c244438477056a097c1e4835a8237025c001811b14b214ec0138287026a3c2433b8886826b000c0688287091a221c26a8aa309de070a08dc4e7023604d404b4197800603448a788af224223ba09ac489240e02742f184e919f6482426883a5036a2c843e6867f18ce1df45138a8f0526284208dc09709d2139c2688135023612249034135891227fa08dca4d058a25643e5885b09122f4c5234097813a025c08d84e9023a139c0b0411d99f6241c2f1811d0cfe2cd457284d1053a302a08ec11d09ce2b8a08ec4d109ce30241c58b328237178c52c869904e2088c26a84ef015e0ccc08d848b16621ecc603411b943607345354097812e275452c811b14de29ac1bf8d910a3206c4534411b812e009c52c89d5000603442f1848b045a268c60a867f06fe088c0d8926b023a135460687cb0f9a02bc60386bd0f321dcc404833303f60534218850d203607fc088811b022a190c0d084ff026a130c11f81c0812f02742f1802309d20584274809714de29b44818a04812f13a449381bb05ba1c3c3e38c670f72065c4d889ad182e2b942688c0b012e2db20cbc22d046613a41bf867f15c6303c26886bd18121434218879521222f720b0c92714822e8c5cb8a4d05ba319c26887cb0f8e2e745cd885b0621047606881370462065c1f485b8813b0b346ba84e9023a0b340b08a8124e2027400180d104de122490482a10c7e0522150cef907f2101c2028efd1b72105c781426f8bc609ba08ec2cd02c22a049388d75013a000c06885e3019248a44b584d1023a0fb4779826f93ee240c33f822d1409058616686e88293122423d8a82813b04c42fb809c823b034455d8927134222bc8a786010b3e0c7200bc257002d009e1438027023a09bc64d411d81a20c7c013c2a102c2451c098825d13aa03441438027212609b4254846f23e645841ad90dd0292296406882d10c5213e408e810888df03440818a58804f009c02e80630c9a1614220c3d11ae90a86013866102c24394068826f050e11ba137c02708220174031864e804f058487289d501a213dc143826f004e0bf423784ab20761a0c3438016804f09bc0e5826702c20a1c12e80d109ee461c8729147096e195414082f5004e275414480170f622a12137c267050e04c44ea8441054209b413744418396058427b90e513aa326c255868500ba018c14d903b0e2a1c745fe847515090a8614380d1063d05862778085030a0634040816105420a1c4274161850e35d4068826702620584137858509520a040428185010209744ea85ef1252110433c8e951d0a3b1416589f9021611c41ff84a4888310ac220426f850227548508637050e09bc24f862c82c30204068828702c112ee549833903bd12e675382d51c2912be25a88fa81b7225c19980da895b) (ReplayFast.packedGroup 6 0x115a0cbc19712da284a0cbca11028e052450689fb02c23f120a9c149141a051c4fd851b0a3a283c0188a12829305240a389fb032e284c0a9809d0706134450584e719f64824508863f0ce217620a9c1530293001c0ef8149015d054e0cb8a13028e27ec7e287c70f3e27f40a98a03036e09ac8218a0918ce18ea0a9c1971426051c4fd8fc513fa180c0a98a110c76319c2788a0908f628120cbc63b0062283c2428a05006212040ef41538f8e1c6c33881d88293055431d41478c76062c05780311426051c04e837f09ce2844904863f07461f2c42d84e5114a28120a3c39313c218ea039c22d07521f2c42d88090ee6053480d90bf032e434c1ea805100e616bc1ee83e31ed104e613a893c825b147c6c8410b8002097427b8263230d03ee0008d9a814708840a3409d813a2934275809d149a139c52c409d813a028c07d8a4702162904274885713fd042e27280a281f71344051ca5909a60274003895114b2195c0aa8a491496028c28d818b147d028e0038a5912a2028c36c809d148e19c432b81551492292c07d86131ffe208442d86970c721bfc1b88d9081f719c452c8951078e195c22c8afd000e3c64276800103aa376c0a6822b006614f41df88210fa61f64404885b0fbe20bc26382091f62185434b40a3813a291c33880a30c0628aa051c00712a2296432b8155149e292452584ed103a08ac0ea409d813a001c4a88a590cae055404e8a5909a608b4245809d175a2ebc52c89510d1e062c51f819d09da2b0c4df923f029a04e43e680e903fd027624480a309ca0272051c4e524d902765cb8c67173a12240188071172e005c04e8b0d096219040f8409d8046139452684e9091200c455e8b9724e20034038923f18ce1f2c3e38b9d10b61af405186110d9619c404e40a3949a42fc04ec4d11735004e6c3901f00263f7a04dc55b1ca102663eb883d1cae17a474440318062026c0968fa48063026c2fb809b09a21394830820521b604b404c872b20ae113422b81530dfa23f437f903d014611e423a86c7019212dc3a080fb07d645b408581ab013a3a5c6ce803102920efc9248aa30ad6391a0d5c09b21b604b422b84e502a61134051872b0dfa11e4830820511fa11d437f86c701f60fac8b6903d20ae026406488371189042e70984fd1189026e82b85fb0132418410e82350c76139c27284d1157e0ea43e5809b17e21224539409b829a1dcc42d8cff02322e5c5e98a4c81331cac0f7809b112a0b342fb872b0a82081404c85f3059a06ac1ca80d1102e0c34329867d05fa0bdc37d8257020a3f8204dc8950be617b416681ab072a17dc06881e90e56415c133912b0a82080c04d8443115e232c0b28408811314743618f1320421874323884d1eba1ff42fe8785108a40e41bd87bb01f2078437b4087800e2252041c8cb078e3e9446540599c3e0b54766401d838e3b1a000c10b07ee00740dc82cd083610740628083010e09fc14280010c260162000c0011d2d016620d82cd083a098c1ba825d07ee06e46208089082a3ac4728928f07ee0162000cecb1cca171c76286e50cb6219c41d80010c4a3d74139877b109506e6166841b083a01820a4c7fb1d2d042e20d82cd08ae007202cc7df1ea601642cb881304a2116423f848305fe078c278853080c3174c752401d84c613940038089083a18ec00e895106660dd200ec08909ca021c20a841d00c2097400e4061883a13940038374803b18ec1a98339065a42ac00e835500c101b61618abe80c30ca42458a5280870324457401f850a093c14184b300da111c00f84b509ce09942978060803f01b4127812d00860a0c2598447003e052413f80cd037201c40d0812d047e042c43f41b9851201b414184b30266093c2238149019a09fc264801f025a06e42d08473041a08140048541187e21fa0dcc12d0966002443f81b908160abc6ee86e11bb50abe37286e31d9d04ce099895e837306e426883cd0d9e0f620a4c06d049e04b414184470966007c144809f055e05240d1c1a31d2d05260a48381019a2c8a157c149055e257c2058da6855f16cc099ce970dc61b94797406182b20bf4938401f84c6018425a813305fa49c4264830f003e1374201424f80da0a0c2238d75050a0334144824f04fe010c004887f0a76042e08586cf079a108a150c4e5097509c619c863a84df009c0ca411d8af204720eacac3091627fa038d18b182a01c42748ae481fb1e7c93d407180e205ac8c58c1509ce248a038c07114de089c8c58c1502720752038ca6f00e20b743e5880910b609bc1618271182e0a8460580fd032e434c85f861d09061dc2150d18b09a23052138d18b09ce3052137d18b182a139c5d18b6d14de462c60a89b1135a305c2ae81d4824b04945984259870a0d3c88c4149829227da075c3c10fae20f43ee87610fa63d742bc85050582440c88285e901d646ea125c233210908fe9038489120d05be0b780ae847315ec5e5415b82b60c6a07bc4b5055e3a1205dd0d1017500e601c80f6846309f470641fb8a1e3b3a0fac4ad1d263fcc70941e5858625aa0d8c055092606c208ec1c70dbe04720ecc4d114150736274800680cf029c03341cb9cfa06f66cd81bd04ce0c5a0e0c2c323e506f66cd81cb1d1100d60e38035220906e6462893f120d00ae21b8063005506c6280846c82f713bc27383f702f6)) (q (ReplayFast.packedGroup 6 0x12d406481ab04ce007c799815302b2160c2af8599012e0d3c1ae838f06c2123c213872f0a7e02ac04c86a51bd62fec72b40ab8aaa498204cc135124d025e2cd8533051d023e08c80c280d305443948127071e124202ac5bf04be099c26f81fd00d22a8a008c0110dbe1b9474d40119d2a1b84764400f8022001c25a809d00aa003c0e1818f09da12dc0478fa50dfe08240d9408f80aa003c0e184ed002229fa007c00f02ca023c0c784ed09ae2a8a047c011096a023c7d28055001e0f4c04e81110c760f9453f84d309d60e24855814d098e0cdc7c0408f80aa004400384b5001e027408884b7011e010404b80c5089a175408d823700ce040204bc17d136d023e003845714fe13b4269808e80ab004400384b50eaa29fc27584d3096a00440038755026e044431d8439157e0ea43e5877300aa05e2047c63b06660f5402ac14d071100462728031012e139c25a809d0222004402a845709d218ec2b38abf19f60ea421884d10f962fc45398773243d01560208285001e139c25b809d09d213440e1811b0e820fcc1a685a50361004625a8031012e1d5409b84e7022218ec55f822907520f543e5814d0ee613445f8921f14e5003e05b809d00aa02b425b84b50022003c0478220801f004405b8055015a0a1425a802f050e12dc42884ab04fa0274088800f03c2037c05583c30fa6026473c8e691d663b0c04886268133078442883c3015602641648e5501d600da04cc7d30ffa325c428829f01321474084400f864a02dc0078cfb00aa02b41b88111025e18ec1d087cb0ee605e40a686db15ee3cda097c055096a3e92072cdab01373a9404d8eca811f09946834011816e003c249829700aa12d41b8809d02223e9400883a10f961eb416c400f816e0154056828704fa0a1408881bb001e099412d84b7096a341c04740bb81da02ec942408f805e023c6c18dab1b4e36b46cf85051b2d023e4288325025e392c09d83c30fce073c3ee8761011e37942b58df6811f089c06e87c101ca023c7328e430296156a09dce5b1d423a945a18dee825f394c7538ecd166e3b3a007c4b7096a01541c681bb016e02b4143827d050a02740888851005e003c7458109052e31cc30b8e851cae04bc09d8ef71c0218fc283413b825e1a4477b412f9b3600bc744913f01d637aa084c0ab03c211840488e56801f01541c680b7015a0274084800f2412122c4df84e5124e454c6398220801f02dc02a800f0212097c1c681dd015a0a1c13e82850b761ac42df84e7025e422c19d821f08be10bc53f412f813a0884366410980aa02dc0568d07021213ac27286888213249c27380cf9f4a29fa056c0010179015605b809d00aa12dc79e80cf00de0004133805f04ba1a14056801711060a6c146813b06b60424096c91f0916036a084c1cb11b23a1c4468070819f015404e84b71e7a041405b821d012e04bc12f8109019e09fc096814111ea09d42274141820a025c12f80cf04fe3d2c09d80b715d22bb41ad872f0e3a16f40a081890879033e14680cf084a26ca09dc23304fe04ec2b289ec821302dc02a84b7043a025c04e8f3d096a041408d91c1095606cc146826b002a042427284e703f206944fa80111109069622b90f6802b43740d28ca90029042627c81090666429424588d91705087601880070dfd04be02a84b7096a025c68380b7025e27cc0fcc071124e2362097c055096e027425a8d07016e13ac273807111b20ccc05740ad8002326a02ac4b703f2016c25a809d04c60994068858b03f20154146825b016e0444255812f028204b47a5893d04ea02b413c89f508b6262c31d8e9b1d2a3a64218824283f3099413180d1096e12d468386ff03f2241c0388e951d321b7c56041f984ca098c4f941838ab6391a00bc0070062005a096ca9b038502de27684b50306063c09b809d096e13a427784d7000e04b40d986ff00e202dc28f8124825b04dc0c184b709d213bc26b8371050a04940fc8071025a02da0fcc007183e115c0fc84628307060c0c683b4830706340c7809d0306087468380c9044108760c6818f04d213bc0c19153223a13a40c7901f0e3a07e46ad4183843a429c064818f030608ac2779153223a407c38687150c0208b41c786f8845b087485384ef22a6447426f84e9026e241c03880b7025a0492115c451211508760c6818f04d203240c7818d02d6027406f8f3d03c20a1c428821c8443037c0f083fd0b5644fc1648e70843b392c0e740038966000c00484b503de007c1fb84e904de1bfc106821d018624441048700843b3614061420d8186102c6c041ef84ca07ba104c6c514fd04f609e809c840b009c7434163800e115a0afc15f02c611f44804203870e02720ffcaa5115d05b61c9809c81e7192c04e404d81ca1c1c0b680f3009907ee1ca809c80970bbc17682e11d9a387c0258e7483df03240a940ff81f203fa0f4c3470139078e8c88669096a05620f0c9ab1cf9077e330809c83b312cc25a815283ab0bdc79e809c8373050c04e408b813a02f48a381ab22c2022a0d5c1fb1d11065e1f8809c82070bd4081809c82c317842c5837682b30be424b809c81ab035453f406788d2019a0a9c15902930bf404e41478c76051c0a484e7141d052629c814709d602ba0a3c153028e27ec0a48a0d033a28440cb809d24121bbc8e780b102c2284c018800702de) (ReplayFast.packedGroup 6 0x502025c01f19f6096c04e80610096026e7658e991b563b3c0978e51009e00cc7678e991882027417d8e21052e15643ee809b0fce0ee43b7875301d206fc39085c88097027400f80611882025417183bd0fb21f5c417883d0c26012c0838ecc812b184c70f8ecd02661d9c04a412f85c604bc01b41419c3e3a5c73a878f1d89048e00f827f0952048a09dc25b0b963104069c0d30273174c3098df71b521bd472740d39bf236ac0698e50825f2324763404b9cda3a6c25f8e9480730a1404e82ef05da0b841fb85cb00963b2c6fc80391b55012e2e98613009636a2091cc411c9239bc72d87f31d463a7c2c983510499034e37a8ea480733884767803700723a92051ce97064607d204bc14701a62aa404b8acf16062b541fa860306120c1c051411ba14a051a086cea5006e38843c78ec6821312b470988e91cd9040643e861321f9023e04781d681eb061c8ee81930436034400c806708a5039e01880d10736114c03389a7062614fc2d440cb80320f3420684e3134e0ddc23580cb1f6d009615985090b9e009206fc39b21ba03d206dc2ad0271035629f854e818b079c038818112361e4c09240c38cce142a05fc0c9015502a6054819f129102d61e489a7089a152204fc28708ad026618c83b6810f10841b880d5070e0e4c1ca8d91010d024e31d92770bf5022603781bd09660bf404f837101ce12242d98295028d021e0618435158e07c45f4407390824694461825706ed016e2de84bb14020aac0e9404d8cce0272014c34b0cc202fa011c029025e04ec0148023025e016c55a4029804613a42728aaf004613a42448146804700a40118031147a12242728b6c804704bc0118029010e052a014c12f00b608a4014814d147224dc4998339247e12243e587cd0f8e2da43b9877d16e201cc583838101122df428e819d03e212c46978093016a134c026901b16f1022651c8007023501ce097805b005204045b84029845200a406286bd00e63f141c0851d033a07c425887cb0f9a1f1c1519037127210841d785c5012602c405a87730f8a15e42f18089067212242298155124a013480d8098811304441c08023058604bc49d808913be0e1c06f407380521224011812f00e62c243258b7280e700a401182c30672036c268848300e62dba06dc0290672008c161848300e6036c08084d916090406325802281b713945b240c5805204040148489018a13945b040c58052319c241810c805304bc51d8029142a048c3d384e5145d00a6011864b1461008e08484e5005204240a0803101b612240118b6c80530424018812f018a256401487cb10b6027451e8a3b0c6628ba0a0c141146205562448b6082831394084c0db025e016c51c8b0709122da40c5812f00b62dc206dc109025e031402d809d029a0a745bc80db09a62da2084c09d025e03144ac80290f9a1df4018810914762e141498b7316fe319c2418b76821300c4062809d023204bc4ac80290f961dcc14e8109147a2dec90f84d916d90426062809d053a1dfc091810909a22dba084c4830211031604e812f018a050467d8a990da2051c55b805b07522ad43e4803110622ae431d863f0a522acc6338483156105062748140829b016c5c04141825e04ee02d814081b712142448a38818b0274097813b09d203140a58399093a036c19a814d0b66081206dc0db1701053609784e9018a052c09b871709da2d820a5c05b17050316274812f018a050651c848909da2da209dc14709122abc097805b09ca2ad2097c12f090a13ac097848b145d04be273812f09d612245b4412f89ce28e2091c4d11469046e0aa848316e904260848489021b13945b1410998ce040624484e516cd008e582802316d6192c268922b013903ae624809c81bf28b406f805b16be12242728b5a81bf139c5af8a2d090e13ac5ad40db82a2016e245805a815b003c708405b9476036c04e833500b628548e787cd1462208c2428a2f078e14e400388d7015a308451b405b9476036c04e8335045e031451e848507520e6451787cb00b6216c2698639217a28d206dc0c5147a14e404340c5891628ec51880c5028e0ce48ce8a150c960274481861304910316245848509da28ba05bc47d24d102b623f848b146502ae0078152813313645b74079883201e204bcaa916062b1c56a407d9576120c17f8de50c1637c203cc0c9003e01f46fd825f019201e416184b504ca1aec253807d1c46099c6d68e8b1ca639a404b8ec280fb129c13280c9096a054c14380790d760b0c00f825f04ce01f47448dab1bf239447108e671d82025e04887ea80fb099406484b504ce007c79980790d760b0c04b8d831b1201f46d340978af2099c25a801f1e66099406480790d760b0c04b8deb1bc2379c6f9819902ea08f42e383b10c3a03e43478123021a459c3b240978af2099c25a801f1e660994064815300f21aec161825f012e08c470d8e1d0dbe20fc65a40978af201f475e8e63047a024474280f9076206640ba868f0246103c3b28e4b0e6101f62bc86df038e155c2838e6080f3025c0868265019212d40a9827d002e02740d5826708ca007c799825f013201e416a8e531bf639a40768f7d21a2453203cce0b04623784027807d1efa03b420087591c2e1d2c02a807902d6036a04cc09d003e1a9c7458deb1cae03b405c86df01ed025e1328017013a))) (q (q (ReplayFast.packedGroup 6 0x47453f8453134e0012004c009000600bc00c82c3069a096c0138035050a09f427b8bff106e13dc345816705860e3443a84cf001e0e6439786a904320f34012801b056e032c47140358032000c0048027050a0b0c00781ad006213443df8d5f150e06a401a84b306da40040d3810e806b1344192803111ca215401a84890c26051c54b8525151500d64bb840b01d1009e12d8003050a09f40dd827700f6184c7288df9009e02ea004c4ef0012000c2748027026e00bc00c82c3006a1c5c79b403589d2135c34688ce80130d2c0018399001212cc01a40098006002401ac00309ae13a400c82c3005e009c3aa88ce801300641618341026e007c80291dd0201000e01a800302a200bc00c82c300120684273853a801300d40018151005e00641618008800700d4001802f0032096c01b803900921bfa01cc019005e000c01a825b0072012e161800e807300dc0d082c3131e00e4024c4b3106d00e62d989ea806f0b0c1a682ff00722614018803680733a5c6ce8183095900d600c82c3001e000c01c802f003200d4024804b0db205ec32c81470e4606d408c8d891c4201d4142830b0461012e0248343003201240018035046e00e401786af05860e6c26a86b316360d7c35084c50421012601a803906e2000c017801905860c941a6825b19f613dc5ff829707521f2c3d6808f05b100d601c800300320a1413e825b09ce20dc161834d05fe00c41cd834f006a01243918f330062012c42a805709122a5a02bc5b3091237dc05c8e648097215402582cf05860d3436f80e9023e25d40738e7280933b346d68ecf1ca637ec7348d4d0b8e1e5c7e34039807200bc00180190092015c26a834302ae06d48da83e680af00e4347802f06e2000c00c832500e2096c44887cb0f8e1eb402b8d891c42387c70582df05b215cc08983090a29015e16185170916051c08c8a1a8093139c01cc0190586000c12d802f00720a14024832505860dc41a688910f961eb427b812517fe0a5c16c811902dd00e600c82c30006096c017828504fa00e4024c07700fd00e6018807105860dc401a80390096388201cc32500620e8c3e587ad00e2040414b82db0c7e0af459940358b1200e2001c0190586003c001401d895a367401980608013241c00484ad1b3a310401980348007000c00e8c4106ce13a441b802f00320b0c12d8061006f0df4092403584b60182001c01d005e006400484b300061bfc4c2401d80320b0c007834104b600bc00c84e9050a09f400e8035013e29fa01ac2c323ba1174274816b01ea084416181ed1e66049401b8049071e0ae48d58459006a0d62024c2c300910076142825b02d6015c41b801c80af006400f84b3023a21f200ec019058601fc13e801c805f098c04a813b019a13b4275813b003e13942698325087218ec1d490ab073e0e2200ec02f1882015c033820f1b3e3a8c752801d1cde39240ae8299009e1e444a9409580320b0c1fb825b012a007c620800f06ce228c276809b050a018417f80e509ca02c436c86630ca2035c22585c30c2636a42b08ea281630b0c4ab409b80320254161800f07ee096c00f8c4106ce228c17f80e5050a018430989ea80c33a5c03084ac812b006416183f704b6003c2e5807f09da01da03fcc411e6636247058e211c3e378470a856b078101de22b811e8093129c02440679b0637948708dee80c33674723856b0785007600e8e1480af369c72690e11d4101261cd80df069e369c7638df5158a398a01cc171041600e201ace4b00fe1d243a687df0eb63ec47568e171cba00d46f840399f820e6a01bcf331b52387c7278e651bee3afc11d804f01220ec407f401d9bde3a844eb8e5a8033098c04e803705e20b9400e8349003206ec0f5801f188220dc0244037813a0d2400c8037003a1bfc01c883700e204cc3098076806f027401b82f105ca0fdc00e8349003206ec0f5801f18820126084810d013a0bc41728613025d00de04e834900320cf41fb801d0376096c0248ecb1b5639447678e991d8e013c01b8ea5003e02ec6fc4049813a0d2400c83f7003a01240a1809500c1012604e83490032007401cc01f243900de32486e31e2a187c30e87dd006e3b043e18258805b00cc08b86df0a9a158200ec09d06920e4c00cc25b013a0c940f48cfb0072006400f8c41003a019c17282f1020e18e400f88370046180c13f8c410162027411280c31b1a06dc1b4807112fa1ae42f2898900c2184c02b83ab1c9e39d4016804910c9019e04e801f106e096c030809b0242019a059c01100ef3b3c74c86e31d8d007614280198072027400c82ef05e200746fc8dab10aa3a644c680b2803b096c00e8c4102710076259801984b61c8c0698039013a07a419e8325003a002400c8df91b562154076814714360c54528406780e2184c0994019813a0074004803903d20cf419286ff024601c41468211004609ac00c86e70236114c25a8211134e019c14686ff05f6091403b85df055a0834098816901a9007601c809d05c20bb408e8df91b56215471080ed003a286a03dcdf71b52393c03d8e64823b3ccc309811c825f050475140779b52188403b8a2882471b844b4411d9bee387c7668e75023a3b12074cdad0dbe369a025ce230dbe387201cc1e904b602741fb80390276007c620804b05ca0bc409180e9020f043474c40e98c26) (ReplayFast.packedGroup 6 0x19640bb841100d2125a015c285000a09f4037800311b60d3c009810d0d0235042b681630125006e83384948027001c009400589de13a400240139d12072c6f587331cad0016002804b0026000400d826700de005c0b58003010209740428029003200ac0558103188201340e081cb015a03c401b8606805300040118603002e000c142827d04460cd47448e87039639141308deb1cae16c42d783ab078208ec2e387d303a2219a009c4e90052006c042825d01020004133806f000a000c009806b0057054c00b80d90e2a4134254843f0aa6065430682d0802700a400d808504ba0204000826700de001400b8003050a00ac25981bd092e016402684a701b21c54318843f00ae401407b80130c1900ae00d825d04ce01bc0028003005601ae0268e87080a072a026c9d3091601d2015c0010e6a22ba014c18d003700140258001000a05ac00184e9005201e40f780c922a6008c12f84650056010c2ce80010006001400b828502b209f426b83f300361c9c05484070971010e2be913e805711940158e4521c239f2014c0030052000413484d70e82084201bce1105a2072473d402b93a20cd42458a6c805300042748003000a088c19a8001002e0dd2002c13d000900267448e8b0dbe3a12002c0050052000c0028149009a0024040825d010a00ac00180050292040c0648001039a06140c884e900d600dc03d807d0e6a010a03ec003020600043078467211e29fa03dc0db01ca0a3201bc001000600140a480c900120974274806b010200dc047807b016e142a01bc003032a00da035c1cd0345016e1fd8e8e806f000c00080710596494c092851f1d09002600180050292013400180b9005600140a480c9039a3104134816b0002135c25487411a0e028c285808f001100ae001800509660522002c4ef0009009e0b18a7e800b07ec101816b00060004274802700de021412e808100b600dc6c38005000212cc0c881850e5e135c254804307de2bec2a185210055001601b800480b713a40b682850006000402d84e90006056414b81fb02da0a14143800114fe021c229402789d205b414280030002009c0648037094601ac2598d0700b5009e00185e703f613a40b68203004600040ac8297004e01e412f807d01361c7404188fb134211cc6a380878d8a021a054ce111d123a2c72b8e7d1c8a37ac43b8291114e066c399408380e20494301819b17b600348ce407d804e000c101807901ea0562004c2cb0011009e00184e902da0a140008269004e095c26b83570422016e092800d0d49009e898821100230b2c3528124800b0b2c7088e6b0c56072a001c0d104ca000a000c00100220014013807d017d00460548005019213b403e80270b7e01e416681d5010602c406981b9082603fc27284671d32016c00880e08163009c00285bf00fa13b406482cd00f2020c2728a0081070fdc73e89b9010502a600280c900fa009c0a440a5814a02a2041ce7b1d123a2c37088670a9a1cea03ec0050192020c025807c81070a140028079059a214403e80270b7e00d427685bd04be104c0588083088a0c6c2b2821307a20a82058c0fb1cfa37ac37a8e4480fb001406480b1000a009c2df8079059a0fdc428846504fa0a1412f811b0972039c905841301da01f2073c3f702d6073c2098e4a8163001406484ed004e056400285bd0b7e01e416680b101ce097c023811b0106013c024845f07c2176c20984370541046e07d809d9d1239f472b87e91bd5009e132800589d60012007c0271cf50016166800f000a027200cc2c30031044e161868881bf0b0c06f40db81b60272061c0c3013902fe16180be815302a404e409981320272043c087013902de05b809c802f0b0c00b40898112027203ec2c300f900561618014821b0b0c09640ad858602b2055c2c3015501ce039809c805300a404e405b80b60272084c1e30139022e161808a820f0b0c0954101858604d207fd255013903f609f809c817b0b0c05e40f583b60272074c4990139039e35d809c81cb085c04e40d78a56027206ac2070139034e648809c8197049c04e40c785860902060c2c3124d02ee17c809c81730f6c04e40b1a226027204fd1a50139026e19f809c812b0cc404e408f915a027203fc36b013901ee1aa809c80ef487404e4075858642a2033c3b7013901868c7809c80af0b0c84c404f85560272024c2a9013900e6153809c806f0ba404e403585ce0272017c14501390076179809c800b0004276800500060074017814304d2040c01a801f018e030404c83b2806b1c0c17e402f83b200bc13f845704e229dc13b80ed056100be0ec839d0766495409481a309ca119a013cd9d1c2605d405140258602367200ec00306e9006625980aa800b00042758005001f0b0c00184e509da1a241ba400589d60274002800304d2091c1b88393004612cc2768cfb06ea3e9413883a714ee03f43e340058006001427684b507ee13940078fa50a21003e6cd8e891d1639f40168e848013366c73f83631cf90016142800302b209a404e91930796172c26983b312620aac04c8377054a0f7a001c2630032000c00280090586003c0f5801f106d002600480190586003c0028003005e09b479b4009800a00bc00c825b0586002474b832300390026018837f00e1001600c802f0012139c14286af0586003c01388550422)) (q (ReplayFast.packedGroup 6 0x66165807f143a0bac25581b90a163a5c7498e9b1036187444940158002001c018800f00e2000c143801d006a002418d82ca80170044000826700de001c018800f00e2000c00a800b0512003401d400b800203ac00c82cb03963a1c73d8deb1c2215dc005401982a6040c01c80c3095212b47098e9313be188a00ac01100020014133800f00060a1c1ba8fa52305004e22b9182801f003c03c8003000a004c0088001002e04041ba4013801e01e40098211001e004c03c800304d2001c00080648027003c00181d900060014003800f04ba139c000917d00ba0eec03781cb035e00fc872816d0a6a019c0ad866d0e3a011423a8088801f000400780070006005400980bf00410056007804b000e00c400280030002451c1338011002a02ac083855303ca092c2689121003616cc8ec401580220004002806f001e012c00b8003050a09f400c8fa500d9003e0038005000600040088015002600c4268800f019207bc25581d50372009c43f80390a6a44fc73e8e8b1d0a3a0c33b89b90c3a045c74440279b3a12b474a8e9b1d260ff4019861d1d1e045c33b8e9880431344007401584ce00dc00a401b895a016c74b401580260004002826700de000c0a9801503963bcc7438e7b1c22018c254857722da3a0c6f580f9038a05ca00ac0030026040c000800504ce004400380310a6a00e400a8281051201dc43f84ad1bda396474b89df01220cba00ac001000a099c00a80030026054c254800709a20004133828d08ae22bc07782bf03fd00660e58deb1cae3a2435288768027001c2688287050a00440028457021d00462738006801f09a43a08d06800f00140018001000e006c00c800f0182004403c83748023006400280010036003c06080031cfa001c0568011017e0dd2008c003003600140008019001e03040038e89050a09f40578deb00a6395a007c0030022076400880010032006c0098007000a000c27b80ff097a01c453f80f30166032425184b709520d9c00792530a16122c047849b1436038c898814e802300a40b682850032006c0018001004e12d400840198036004c0028003004200ac00c80bf022623ba015c0210036004c002800300020a1413e802b00f2001c025811309663ccc0d58deb1cae1c8c004863c8057001c27b804b02263a2489f8e7d11de37ac72b841f22a6137c3998497069e2baa010c00300420764010801b002600140018001106e07bc064800709ee12ac26f8a011d12366c73e8e8b1d06273c74240218026000c010807904d2006c0028027140244c410040278006001400d8001096612d405d800700f2129c27b801304d20954024804f0d5214b403083cf072e10b2010c285009a004c41b401b80260014001801b0042012c05f826902a20004013802b005e033453f402f8e0602aa015c00100e226140928e1303ee05fc1294027815612cc05f82c71a0d008600d868f0026001c0028003050a09f4010810d1b3637ac72b8091004e01e40648e7d10a215a2013ce571bd602b46cd80071d12012c799826922623a1c73f8573075a1d4402886a50229008613e82850036012c00980030002008403c85bb04be011c39b8a7f043e082c8018d748043009c340801b0006008401580010006001444180710036012c00384b30356184c4bb402b8966129c63180df01ed00860108001000e1d5453f4021850a004c00d804b008e000c13482570d02350413e8005046e001c00086810096318c46d802108e224f41b7802b0d56028427188a080572104447849702c2029c06340278036012c0098003005601e406480550085006e01e801b0002001c065803d050a080c0b681df005e009c0008125000a000c25a86a501760a5c062402f8002000c00984d50d023504551802f0b6e16ec12f873719ee29fc109804f051635d2017c0010006001c00984d50d02350455181df04fa0a1435b8041006a00bc25581970212085453d80a708810106009800304d2000400381df111e09f405d8049009e29fc6ba806100e500f60098005000600ac03c80c900ae00f447d80e903aa054c06a83c9020a16ec2db8079000e08dc052828d008202d202bc02b050a01366a3807902c500f603c805511f500ae001801304d20b1c1084013802600aa01dce891cf61b947424015a2da018c45740138026001412e8003002a00f400dc00102a201c400381df0165005600090e5228e01bc003804b0156040c08386a30966070442c83210076057c254828d06ca024c00a801a807b004c133800303b2077c0a9803782ca22ba009c013005700040028267000e000c085853506e9004e00282850002439412e8003006e13540098111007a12d410f816306e5004e142827b006e1a3c00981fb02da080c0028001228e01bc00181df01760a5c015809f018a185c0e588791d1500de133800700060dd401580050a8d00ae0098001000a43943408067007e00a600080ce802709f4142806f000e0014001802b02263a240e58deb1cae004c0dd8876802700ac0028001017a09f4142825d04ce01bc00380230006042c0148f4d1d12072c0568deb1cae098474380130b8e21dc2d9834f0472046436c80968057001400080bd04fa0a1412e806f000e000c01b802b03760e34045804d021a072c6f588771cad013614280031abe07f201bc25d0002001413380070006) (ReplayFast.packedGroup 4 0x2002c00b80070062003c03880050006002400880c1007500260058001002e001c018800f00e20014001800d002212cc0608008801b09f4142800b0096000400b800f000a000c00880c11cfa37ac72b8e89012215ec00a400b8016000c0ec800b096a05b41b8800b003e01e41dd80230002003c3018003001a072c03782690d4a091c68d8a1a801b000400780110019002e0118001001e180c0038031000a000c00880190026002c73d81b9022201c467d850b0d26279400d8905163a025433986dd0e11006e25b80d28017004c00c8011001606e4000800f0596000c00284b701a6008c3018007006233ec2858d9d095a3a6c00d85ad1d2a00b48d7401b8596034c2858d9d095a00cc74d85711d2d0066008800f000e000c009810303de054c31c80191cfa3a1c73d8e110aee006c0dd81f306063fe4741401b800600040038031001e01c40028cfb0a161a4c0478381159a2c5a00cc00b00060044000801303de09a40818297001e001c01880050596023c00c823301fa035c04c40198a1600940f340138022002c007800500060004142827d050e004c04e8d9a802b1a9406e400b8002001c018800f00e2000c037826704ba0044005805f1936059400a801903963a1c01d85770119))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30190 : (runProg 6 (evenMask 217) (s30190,get4 s30190 0) p30190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h40 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4738 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1825 40),Z5766,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6972,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3903,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4881 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2039 40),(R (R Z6035 u18 18) u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3051 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5053,Z1343,Z1343⟩,⟨Z2303,(R Z6280 u110 110),Z2303,Z2303⟩,⟨(R Z3229 u110 110),(R Z7684 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z593,Z4490,Z593,Z593⟩,⟨(R u32 Z1516 32),(R Z5504 u87 87),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2569 113),Z6713,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4762 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5802 u38 38),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4012 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,Z4911,Z1259,Z1259⟩,⟨(R u106 Z2116 106),Z6122,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R Z482 u42 42),(R Z4330 u87 87),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1392,(R Z5129 u38 38),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),Z6472,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3259 127),Z7785,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4572,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5549,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,Z5855,Z1922,Z1922⟩,⟨Z2980,(R Z7168 u110 110),Z2980,Z2980⟩⟩,⟨⟨(R u86 Z281 86),Z4068,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1287,Z4971,Z1287,Z1287⟩,⟨Z2204,(R (R Z6186 u18 18) u82 82),Z2204,Z2204⟩,⟨(R u63 Z3138 63),(R (R Z7281 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4366 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1428 84),(R Z5164 u38 38),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6556 u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3327⟩,⟨⟨Z682,(R Z4608 u38 38),Z682,Z682⟩,⟨(R Z1735 u38 38),Z5615,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2694 u120 120),Z6836,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R Z4848 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1989,Z5990,Z1989,Z1989⟩,⟨(R u106 Z3007 106),(R (R Z7196 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1315,Z5017,Z1315,Z1315⟩,⟨(R u108 Z2277 108),(R (R Z6212 u18 18) u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3195,Z7585,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4430,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R (R Z5464 u38 38) u87 87),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6622,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3380⟩,⟨⟨Z714,Z4690,Z714,Z714⟩,⟨Z1796,(R Z5676 u38 38),Z1796,Z1796⟩,⟨Z2750,(R (R Z6884 u18 18) u82 82),Z2750,Z2750⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z4743 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R u127 Z2846 127),Z7035,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3974 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4892 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6059,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u127 Z3062 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5100 u87 87),Z1356,Z1356⟩,⟨Z2318,Z6343,Z2318,Z2318⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),Z7694,(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨Z602,Z4498,Z602,Z602⟩,⟨Z1532,Z5511,Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4767 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1897,(R Z5807 u38 38),Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z7107,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4028 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,Z4919,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6134,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3108,(R (R Z7257 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z486,(R Z4338 u87 87),Z486,Z486⟩,⟨Z1397,(R Z5148 u38 38),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6490,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7842,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4582,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R Z5558 u38 38),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2636 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z935,(R Z4821 u72 72),Z935,Z935⟩,⟨Z1960,Z5865,Z1960,Z1960⟩,⟨(R Z2990 u42 42),(R (R Z7178 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z291,Z4076,Z291,Z291⟩,⟨Z1292,(R Z4982 u38 38),Z1292,Z1292⟩,⟨(R u108 Z2217 108),(R (R Z6192 u18 18) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨(R u84 Z1435 84),Z5179,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2514 49),Z6578,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨Z690,(R Z4620 u38 38),Z690,Z690⟩,⟨(R u106 Z1752 106),(R Z5621 u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2712 49),Z6847,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4863 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨(R u106 Z3011 106),(R (R Z7201 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4130 u87 87),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1321,(R Z5023 u38 38),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6222 u18 18) u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3200 u64 64),Z7635,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z562,Z4450,Z562,Z562⟩,⟨Z1495,(R Z5469 u87 87),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z6660 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3415⟩,⟨⟨(R Z721 u110 110),Z4702,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1809,Z5698,Z1809,Z1809⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6904 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4749 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,Z5782,Z1848,Z1848⟩,⟨(R u56 (R u40 Z2865 40) 56),(R (R Z7041 u18 18) u82 82),(R u56 (R u40 Z2865 40) 56),(R u56 (R u40 Z2865 40) 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3990 u72 72) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z4897 u72 72),Z1142,Z1142⟩,⟨Z2095,Z6079,Z2095,Z2095⟩,⟨Z3073,(R (R Z7240 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨Z1369,Z5109,Z1369,Z1369⟩,⟨(R Z2343 u110 110),Z6420,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3251 127),Z7731,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4512,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1536,(R Z5523 u38 38),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R Z6744 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1905,(R Z5813 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2953 113),Z7122,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R Z4036 u72 72),Z247,Z247⟩,⟨Z1271,(R Z4958 u87 87),Z1271,Z1271⟩,⟨(R u106 Z2172 106),Z6164,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3114 108),(R (R Z7263 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4350 u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1404,Z5153,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6511,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨(R u79 Z657 79),Z4587,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5582,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2658 56),Z6818,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z4828 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1973 u104 104),Z5955,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u106 Z2997 106),(R (R Z7186 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,(R Z4088 u38 38),Z300,Z300⟩,⟨Z1300,Z4992,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6198 u18 18) u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3164 127),Z7332,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4400,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,Z5188,Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6588 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨Z694,Z4646,Z694,Z694⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨Z2724,Z6853,Z2724,Z2724⟩,Z3620⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,⟨(R Z1046 u22 22),(R (R Z4868 u38 38) u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u104 104),(R Z6015 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1330,Z5030,Z1330,Z1330⟩,⟨(R u108 Z2285 108),(R (R Z6227 u18 18) u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3214,Z7642,Z3214,Z3214⟩⟩,⟨⟨Z576,Z4462,Z576,Z576⟩,⟨Z1500,(R (R Z5477 u38 38) u87 87),Z1500,Z1500⟩,⟨Z2541,Z6668,Z2541,Z2541⟩,Z3432⟩,⟨⟨(R u15 Z727 15),Z4716,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R Z5755 u38 38),Z1814,Z1814⟩,⟨Z2796,(R (R Z6908 u18 18) u82 82),Z2796,Z2796⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4756 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1858 108),(R Z5790 u38 38),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2914 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4000 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z4906 u87 87),Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R (R Z6102 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3093 u64 64),(R (R Z7246 u18 18) u82 82),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z471,(R Z4316 u87 87),Z471,Z471⟩,⟨Z1382,(R Z5118 u38 38),Z1382,Z1382⟩,⟨Z2351,Z6458,Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z7764 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R u86 Z1546 86),Z5543,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R (R Z4809 u72 72) u87 87),Z811,Z811⟩,⟨Z1913,Z5828,Z1913,Z1913⟩,⟨Z2965,Z7142,Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4048 u72 72),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1282,(R Z4965 u87 87),Z1282,Z1282⟩,⟨(R u106 Z2182 106),(R (R Z6174 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3124,(R (R Z7269 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z499,(R Z4356 u87 87),Z499,Z499⟩,⟨(R u32 Z1413 32),(R Z5159 u38 38),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2454,Z6534,Z2454,Z2454⟩,Z3321⟩,⟨⟨Z669,(R Z4600 u38 38),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),Z6828,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u87 87),(R Z4837 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,(R (R Z5964 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u106 Z3003 106),(R (R Z7191 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4102,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1309 u18 18),(R Z5012 u38 38),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u108 Z2273 108),(R (R Z6203 u18 18) u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3177,Z7568,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),Z4408,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1470 u31 31),(R Z5421 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2528 113),Z6607,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3373⟩,⟨⟨Z705,Z4678,Z705,Z705⟩,⟨Z1785,Z5667,Z1785,Z1785⟩,⟨(R u113 Z2733 113),(R Z6878 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z1059 86),(R (R Z4875 u38 38) u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2035 40),Z6022,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u63 Z3036 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4150,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),Z5043,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2295,(R (R Z6232 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3225,Z7651,Z3225,Z3225⟩⟩,⟨⟨(R Z588 u44 44),Z4474,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R Z5495 u87 87),Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R Z6691 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3445⟩,⟨⟨(R u15 Z734 15),Z4732,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1819 40),(R Z5760 u38 38),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2800 u120 120),(R (R Z6915 u18 18) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4739 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,Z5767,Z1828,Z1828⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6978 u110 110),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3915 u87 87),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u86 Z1111 86),(R Z4882 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u56 (R u40 Z2040 40) 56),(R (R Z6036 u18 18) u82 82),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u127 Z3056 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z5056,Z1349,Z1349⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨(R u63 Z3237 63),Z7686,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4492,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1519,(R Z5505 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2570 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4763 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1893 u38 38),(R Z5803 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2929 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4014 u38 38) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R Z4912 u38 38),Z1260,Z1260⟩,⟨(R u106 Z2119 106),Z6124,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u108 Z3100 108),(R (R Z7254 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4332 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6480 u110 110),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),(R Z7791 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4573,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z5550,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2633 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4817 u38 38) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5856,Z1923,Z1923⟩,⟨Z2983,(R (R Z7173 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z282,Z4070,Z282,Z282⟩,⟨Z1288,Z4975,Z1288,Z1288⟩,⟨(R Z2211 u44 44),(R (R Z6188 u18 18) u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4370,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1429 84),Z5168,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z6559,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨Z686,(R Z4614 u38 38),Z686,Z686⟩,⟨(R Z1736 u42 42),(R Z5617 u38 38),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,Z6838,Z2700,Z2700⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4859 u38 38) u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1990,Z5991,Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4116,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1317,Z5019,Z1317,Z1317⟩,⟨(R u108 Z2278 108),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,Z7586,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4432,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z5465 u87 87),Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6623,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3397⟩,⟨⟨Z718,Z4692,Z718,Z718⟩,⟨Z1797,(R Z5678 u38 38),Z1797,Z1797⟩,⟨Z2753,Z6889,Z2753,Z2753⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4745 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1837 40),Z5778,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2849 127),(R (R Z7037 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3976 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1122 86),(R Z4893 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6066,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u127 Z3063 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,Z5103,Z1361,Z1361⟩,⟨Z2319,Z6404,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7695,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4500,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1533,Z5517,Z1533,Z1533⟩,⟨(R Z2593 u82 82),Z6736,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4799 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1899,(R Z5809 u38 38),Z1899,Z1899⟩,⟨(R u113 Z2943 113),(R Z7114 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4030 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,Z4920,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6139,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3109 108),(R (R Z7259 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z488,(R Z4340 u87 87),Z488,Z488⟩,⟨Z1398,Z5149,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7849 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4584,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5562,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R (R Z6762 u18 18) u82 82),Z2645,Z2645⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z4822 u72 72),Z936,Z936⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨Z2992,(R (R Z7179 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z292 86),Z4082,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1294,Z4983,Z1294,Z1294⟩,⟨(R u108 Z2223 108),(R (R Z6194 u18 18) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4384,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1440 84),Z5181,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),Z6580,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨(R u106 Z1753 106),(R Z5623 u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2717 49),Z6848,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R Z4864 u72 72),Z1023,Z1023⟩,⟨Z2019,Z6000,Z2019,Z2019⟩,⟨Z3013,(R (R Z7215 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z364,(R Z4132 u87 87),Z364,Z364⟩,⟨Z1324,(R Z5024 u38 38),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6223 u18 18) u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3201 u64 64),(R Z7639 u110 110),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨Z1496,(R Z5471 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6662,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨(R Z722 u110 110),Z4704,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1810,Z5704,Z1810,Z1810⟩,⟨Z2787,(R (R Z6905 u18 18) u82 82),Z2787,Z2787⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4750 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1852 108),Z5784,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 (R u40 Z2871 40) 56),(R (R Z7042 u18 18) u82 82),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3994 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4899 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2096,(R Z6087 u110 110),Z2096,Z2096⟩,⟨Z3080,(R (R Z7242 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z460,Z4186,Z460,Z460⟩,⟨Z1370,Z5111,Z1370,Z1370⟩,⟨(R Z2344 u110 110),Z6426,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3252 127),Z7733,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4553 u38 38),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u86 Z1543 86),Z5528,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2598 49),Z6745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z4805 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1906,Z5824,Z1906,Z1906⟩,⟨(R u113 Z2956 113),(R Z7124 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,(R Z4042 u72 72),Z249,Z249⟩,⟨Z1273,(R Z4961 u87 87),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6168,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7264 u18 18) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z496,(R Z4353 u87 87),Z496,Z496⟩,⟨(R u32 Z1406 32),Z5155,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6518 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z658 79),Z4588,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5583,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2664 56),Z6819,(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z943,(R (R Z4829 u38 38) u72 72),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u110 110),Z5960,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2998,(R (R Z7187 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z4092,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R Z4993 u38 38),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6199 u18 18) u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3165 127),Z7344,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4402,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6591,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨Z695,Z4648,Z695,Z695⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6860,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,⟨(R Z1048 u22 22),(R (R Z4870 u38 38) u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6016 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1333,Z5032,Z1333,Z1333⟩,⟨(R u108 Z2286 108),(R (R Z6228 u18 18) u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3216,Z7643,Z3216,Z3216⟩⟩,⟨⟨Z577,Z4464,Z577,Z577⟩,⟨(R u32 Z1501 32),(R (R Z5479 u38 38) u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2542 49),Z6670,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3434⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1815,(R Z5756 u38 38),Z1815,Z1815⟩,⟨(R u86 Z2797 86),(R (R Z6911 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4758 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z1859 108),(R Z5791 u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2917 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z218,(R Z4002 u72 72),Z218,Z218⟩,⟨Z1247,Z4907,Z1247,Z1247⟩,⟨(R u106 Z2110 106),(R (R Z6103 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3094 u44 44) u64 64),(R (R Z7247 u18 18) u82 82),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨Z473,(R Z4318 u87 87),Z473,Z473⟩,⟨Z1388,Z5123,Z1388,Z1388⟩,⟨Z2352,Z6460,Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z7767,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4566,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u96 96),Z5545,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4811 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1918,Z5833,Z1918,Z1918⟩,⟨Z2966,Z7149,Z2966,Z2966⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4052,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1283,Z4966,Z1283,Z1283⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6176 u18 18) u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4361 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1418 u20 20),(R Z5160 u38 38),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u40 Z2469 40),Z6535,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3324⟩,⟨⟨Z671,(R Z4602 u38 38),Z671,Z671⟩,⟨Z1712,(R Z5608 u38 38),Z1712,Z1712⟩,⟨(R u84 Z2688 84),Z6829,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3591⟩⟩,⟨⟨⟨Z113,Z3860,Z113,Z113⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4839 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1978 40),Z5980,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3004,(R (R Z7192 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z318 15),Z4104,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1310 u18 18),Z5013,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u108 Z2274 108),(R (R Z6204 u18 18) u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3182,(R Z7574 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z543 79),Z4418,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1471 u31 31),(R Z5444 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨Z1786,Z5668,Z1786,Z1786⟩,⟨(R u113 Z2738 113),(R Z6879 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,⟨(R Z1075 u87 87),(R Z4877 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6028,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u63 Z3037 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4152,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1339 u82 82),Z5047,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2300,Z6248,Z2300,Z2300⟩,⟨(R Z3226 u110 110),Z7657,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z589 u44 44),Z4476,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R Z5498 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6695 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩,⟨⟨(R u15 Z735 15),(R Z4733 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5762,Z1821,Z1821⟩,⟨Z2806,(R (R Z6916 u18 18) u82 82),Z2806,Z2806⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4741 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1830 40),Z5774,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2820 63),Z6989,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3923,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4889 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6043,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u127 Z3057 127),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5092 u87 87),Z1350,Z1350⟩,⟨Z2313,Z6314,Z2313,Z2313⟩,⟨(R u63 Z3242 63),Z7687,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4494,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1525 u22 22),(R Z5508 u87 87),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2572 113),Z6720,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4764 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z5805 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2930 49),Z7079,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4018 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1261,Z4916,Z1261,Z1261⟩,⟨Z2135,Z6128,Z2135,Z2135⟩,⟨(R u108 Z3105 108),(R (R Z7255 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4333 u38 38) u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R (R Z2373 u38 38) u42 42),Z6482,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),(R Z7838 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z643,Z4574,Z643,Z643⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5553 u38 38),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u113 Z2634 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4818 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,Z5858,Z1956,Z1956⟩,⟨(R Z2986 u42 42),(R (R Z7176 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z283 86),Z4072,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1289,Z4977,Z1289,Z1289⟩,⟨(R Z2212 u44 44),(R (R Z6190 u18 18) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4372,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1430,Z5170,Z1430,Z1430⟩,⟨(R u49 Z2511 49),Z6568,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3342⟩,⟨⟨Z688,(R Z4616 u38 38),Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5619 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6839,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4860 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2003,Z5992,Z2003,Z2003⟩,⟨Z3009,(R (R Z7199 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4118,Z354,Z354⟩,⟨Z1318,Z5020,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3197,Z7633,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4434 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5467 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3412⟩,⟨⟨(R Z719 u110 110),Z4694,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1798,(R Z5679 u38 38),Z1798,Z1798⟩,⟨(R u56 Z2755 56),(R (R Z6901 u18 18) u82 82),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z4746 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z1846 108),Z5779,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7038 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z194,(R Z3978 u72 72),Z194,Z194⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4894 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6067,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3068,(R (R Z7238 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1364 u31 31),Z5105,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z7702,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4506,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u86 Z1534 86),Z5519,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2594,Z6737,Z2594,Z2594⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4801 u72 72) u87 87),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1900,(R Z5810 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2946 113),Z7119,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4032 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,(R Z4952 u87 87),Z1267,Z1267⟩,⟨(R u106 Z2170 106),Z6147,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3111 108),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4346 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u32 Z1400 32),Z5151,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6498,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7850 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4585,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R (R Z6763 u18 18) u82 82),Z2647,Z2647⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z937,(R Z4824 u72 72),Z937,Z937⟩,⟨(R (R Z1971 u104 104) u110 110),Z5871,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u106 Z2994 106),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z293 86),Z4084,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1295,Z4987,Z1295,Z1295⟩,⟨(R u108 Z2224 108),(R (R Z6195 u18 18) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4386 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1443 u96 96),Z5182,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2518 49),(R Z6586 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3353⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨(R u106 Z1755 106),Z5628,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2718 49),Z6850,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1037,(R Z4866 u72 72),Z1037,Z1037⟩,⟨Z2022,Z6007,Z2022,Z2022⟩,⟨Z3018,(R (R Z7216 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u40 Z366 40),Z4134,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1326,(R Z5025 u38 38),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6224 u18 18) u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3208,Z7640,Z3208,Z3208⟩⟩,⟨⟨Z567,Z4454,Z567,Z567⟩,⟨Z1497,(R Z5472 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3418⟩,⟨⟨(R Z723 u110 110),Z4706,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1812,Z5707,Z1812,Z1812⟩,⟨(R u86 Z2788 86),(R (R Z6906 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R (R Z4753 u72 72) u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z1853 108),Z5785,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R Z7043 u18 18) u82 82),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3996 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4900 u72 72),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2104 u42 42),Z6091,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3086,Z3086⟩⟩,⟨⟨Z462,Z4188,Z462,Z462⟩,⟨Z1371,Z5114,Z1371,Z1371⟩,⟨(R Z2345 u110 110),Z6448,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3253 127),Z7738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4556 u38 38),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u86 Z1544 86),Z5531,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2609 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z4807 u72 72) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R u113 Z2958 113),Z7125,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,(R Z4044 u72 72),Z258,Z258⟩,⟨Z1274,(R Z4962 u87 87),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6170 u18 18) u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3117 108),(R (R Z7266 u18 18) u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z497,(R Z4354 u87 87),Z497,Z497⟩,⟨(R u32 Z1407 32),Z5156,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6522,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3319⟩,⟨⟨(R u79 Z659 79),(R Z4592 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u20 20),Z6820,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z951 84),(R Z4834 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1975 u110 110),(R (R Z5962 u18 18) u82 82),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z3001 106),(R (R Z7189 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4098,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,Z5000,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6200 u18 18) u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3166 127),Z7423,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4404,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,Z5192,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6595,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3366⟩,⟨⟨Z702,Z4674,Z702,Z702⟩,⟨Z1770,Z5648,Z1770,Z1770⟩,⟨(R u113 Z2731 113),Z6871,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,⟨(R u86 Z1057 86),(R (R Z4872 u38 38) u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2028 u104 104),Z6018,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3030 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1335 u82 82),Z5034,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2287 108),(R (R Z6230 u18 18) u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3221,Z7649,Z3221,Z3221⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨(R u32 Z1503 32),(R Z5484 u87 87),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2543 49),Z6672,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3437⟩,⟨⟨(R u15 Z731 15),Z4720,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5757 u38 38),Z1817,Z1817⟩,⟨(R u86 Z2798 86),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R (R Z4759 u38 38) u72 72),Z758,Z758⟩,⟨(R u108 Z1864 108),(R Z5792 u38 38),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2920 49),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4004 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z4908,Z1248,Z1248⟩,⟨(R u106 Z2113 106),(R (R Z6104 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3096 u44 44) u64 64),(R (R Z7248 u18 18) u82 82),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z480,(R Z4320 u87 87),Z480,Z480⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7773,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4568,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4812 u72 72) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1919,Z5834,Z1919,Z1919⟩,⟨Z2969,(R Z7159 u110 110),Z2969,Z2969⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4062 u87 87),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1285,Z4969,Z1285,Z1285⟩,⟨Z2189,(R (R Z6182 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R (R Z7279 u18 18) u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4362 u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u84 Z1422 84),(R Z5161 u38 38),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6548,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3325⟩,⟨⟨Z676,(R Z4604 u38 38),Z676,Z676⟩,⟨(R (R Z1733 u38 38) u42 42),Z5611,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2689 84),Z6830,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4840 u38 38) u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 Z1983 40),Z5984,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3005 106),(R (R Z7193 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4106,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,Z5015,Z1311,Z1311⟩,⟨(R u108 Z2275 108),(R (R Z6210 u18 18) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3184,Z7576,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z544 79),Z4420,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,(R (R Z5445 u38 38) u87 87),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6615 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3376⟩,⟨⟨Z709,Z4686,Z709,Z709⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R Z6880 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4878 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2037 40),Z6031,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3045 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4154 u38 38),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1340 u82 82),Z5050,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2301,Z6264,Z2301,Z2301⟩,⟨(R Z3227 u110 110),Z7659,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4478 u38 38),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1512 32),(R Z5499 u87 87),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2549 49),(R Z6700 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3456⟩,⟨⟨(R u15 Z737 15),(R (R Z4736 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,Z5763,Z1822,Z1822⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6960,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4742 u38 38) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1831 40),Z5775,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2826 63),(R Z7031 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3959,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4890 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 Z2048 40),Z6056,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3061 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4170,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5098 u87 87),Z1355,Z1355⟩,⟨Z2314,Z6328,Z2314,Z2314⟩,⟨(R u63 Z3244 63),Z7688,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4496,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u86 Z1531 86),Z5509,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2573 113),(R Z6727 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4766 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R Z5806 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7103 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4026 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,Z4917,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6132,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7256 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4334 u38 38) u87 87),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u32 Z1395 32),Z5137,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7840,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4576,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z5555 u38 38),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2635 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z917,(R Z4820 u72 72),Z917,Z917⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R Z2989 u42 42),(R (R Z7177 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z290 86),Z4074,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1291,Z4981,Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R (R Z6191 u18 18) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z506,Z4374,Z506,Z506⟩,⟨(R u84 Z1434 84),Z5178,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2512 49),Z6572,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3345⟩,⟨⟨Z689,(R Z4618 u38 38),Z689,Z689⟩,⟨(R u106 Z1749 106),(R Z5620 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2707 49),Z6845,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4862 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨(R u106 Z3010 106),(R (R Z7200 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u40 Z357 40),Z4120,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1320,(R Z5021 u38 38),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3199 u64 64),Z7634,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4446,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5468 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R Z6659 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3413⟩,⟨⟨(R Z720 u110 110),Z4696,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u56 Z2764 56),(R (R Z6902 u18 18) u82 82),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4747 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,Z5781,Z1847,Z1847⟩,⟨(R u56 Z2860 56),(R (R Z7040 u18 18) u82 82),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3980 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,(R Z4896 u72 72),Z1141,Z1141⟩,⟨Z2083,Z6071,Z2083,Z2083⟩,⟨Z3071,(R (R Z7239 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z455,Z4182,Z455,Z455⟩,⟨(R Z1366 u31 31),(R Z5106 u38 38),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2342 u110 110),Z6414,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7727 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4510,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u86 Z1535 86),Z5522,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2595 49),Z6738,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4803 u72 72) u87 87),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1901,(R Z5812 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2947 113),Z7120,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R Z4034 u72 72),Z244,Z244⟩,⟨Z1268,(R Z4956 u87 87),Z1268,Z1268⟩,⟨(R u106 Z2171 106),Z6163,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3113 108),(R (R Z7262 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4348 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u32 Z1401 32),Z5152,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6499,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7852,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z656 79),Z4586,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5577,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2652 56),Z6807,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z4825 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5887 u18 18) u82 82),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2995,(R (R Z7185 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z295 u72 72),(R Z4086 u38 38),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1298,Z4989,Z1298,Z1298⟩,⟨Z2241,(R (R Z6196 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4398,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R Z6587 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3355⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨(R u106 Z1756 106),Z5630,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),(R Z6852 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1038,(R Z4867 u72 72),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z6008,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3019 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4136,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1327,(R Z5027 u38 38),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6226 u18 18) u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3210,Z7641,Z3210,Z3210⟩⟩,⟨⟨Z568,Z4456,Z568,Z568⟩,⟨Z1499,(R (R Z5475 u38 38) u87 87),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z6667,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3420⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5753 u38 38),Z1813,Z1813⟩,⟨(R u86 Z2789 86),(R (R Z6907 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4754 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,Z5788,Z1854,Z1854⟩,⟨Z2912,(R (R Z7044 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),(R Z3998 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R Z4903 u72 72),Z1235,Z1235⟩,⟨(R Z2107 u42 42),Z6095,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7245 u18 18) u82 82),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z470,(R Z4314 u87 87),Z470,Z470⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7763 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z612,Z4558,Z612,Z612⟩,⟨Z1545,(R Z5542 u38 38),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4808 u72 72) u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1912,Z5827,Z1912,Z1912⟩,⟨Z2961,Z7134,Z2961,Z2961⟩⟩,⟨⟨(R Z269 u38 38),(R Z4046 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1277,(R Z4964 u87 87),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6172 u18 18) u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3119,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z498 106),(R Z4355 u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1410,(R Z5157 u38 38),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6531,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z660 79),(R Z4598 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5589 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),Z6826,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z952 84),(R Z4836 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5963 u18 18) u82 82),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3002,(R (R Z7190 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z315 15),Z4100,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6202 u18 18) u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3175,Z7567,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4406,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1467,(R Z5419 u87 87),Z1467,Z1467⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩,⟨⟨Z703,Z4676,Z703,Z703⟩,⟨Z1783,(R Z5663 u38 38),Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6872,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨(R u86 Z1058 86),(R (R Z4874 u38 38) u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,Z6019,Z2029,Z2029⟩,⟨(R u63 Z3035 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1336 u82 82),Z5042,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2293 108),(R (R Z6231 u18 18) u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3224 u110 110),Z7650,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1504 32),(R Z5486 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2544 49),(R Z6690 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3439⟩,⟨⟨(R u15 Z732 15),Z4730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z5759 u38 38),Z1818,Z1818⟩,⟨(R u86 Z2799 86),(R (R Z6914 u18 18) u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4760 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1867 u104 104),(R Z5794 u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7050 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4010 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1256,Z4909,Z1256,Z1256⟩,⟨(R u106 Z2115 106),Z6120,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3097 u44 44) u64 64),(R (R Z7251 u18 18) u82 82),(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4322 u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1390,Z5128,Z1390,Z1390⟩,⟨Z2364,Z6470,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7784,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4570,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1920,Z5853,Z1920,Z1920⟩,⟨Z2978,(R Z7167 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4064 u87 87),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1286,(R Z4970 u38 38),Z1286,Z1286⟩,⟨Z2203,(R (R Z6184 u18 18) u82 82),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z502,(R Z4364 u87 87),Z502,Z502⟩,⟨Z1423,(R Z5163 u38 38),Z1423,Z1423⟩,⟨(R u108 Z2499 108),(R Z6555 u110 110),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3326⟩,⟨⟨Z677,(R Z4606 u38 38),Z677,Z677⟩,⟨(R (R Z1734 u38 38) u42 42),Z5613,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2693 84),(R Z6835 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4843 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 Z1984 40),Z5987,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3006,(R (R Z7194 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z341 79),Z4108,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1314 u18 18),Z5016,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2276 108),(R (R Z6211 u18 18) u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3194,Z7577,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R Z5450 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z6616 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨Z711,Z4688,Z711,Z711⟩,⟨Z1789,Z5671,Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6882,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3895 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4879 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R Z6034 u18 18) u82 82),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u127 Z3049 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5052,Z1341,Z1341⟩,⟨Z2302,Z6272,Z2302,Z2302⟩,⟨(R Z3228 u110 110),(R Z7683 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z591 u44 44),Z4482,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1513 32),(R Z5501 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2568 113),Z6703,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3458⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4737 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u40 Z1824 40),Z5764,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6971,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30190 ok30190)
