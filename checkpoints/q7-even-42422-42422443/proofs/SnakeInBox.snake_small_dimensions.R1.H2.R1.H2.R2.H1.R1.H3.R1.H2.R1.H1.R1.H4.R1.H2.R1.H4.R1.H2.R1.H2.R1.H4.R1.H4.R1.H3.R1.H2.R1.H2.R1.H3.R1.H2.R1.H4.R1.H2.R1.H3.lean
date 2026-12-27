import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s27230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 352291) (lf 92365419544616) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 108864469516336) (lf 1663173) (lf 1663173)) (node (lf 16846315699) (lf 1098969576328527910) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 1135012667535654947) (lf 5033517067) (lf 5033517067)) (node (lf 91276186993368266130636814) (lf 1135024762163740716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48934106587207) (lf 990902975072010314) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 7231970451485188653106) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 117655261069328) (lf 86321931657363) (lf 86321931657363)) (node (lf 532535) (lf 119853210615886) (lf 532535) (lf 532535)) (node (lf 778331) (lf 8707709954294892953608) (lf 778331) (lf 778331)) (lf 1958079)) (node (node (lf 51131384569877) (lf 963853889584152600) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1004413776973873164) (lf 532543) (lf 532543)) (node (lf 136904835915945) (lf 8707908114877520871436) (lf 136904835915945) (lf 136904835915945)) (lf 3162419))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 9150449844055423057960) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832672909) (lf 882810542271004722) (lf 14832672909) (lf 14832672909)) (node (lf 138555110105316) (lf 9002812842170206535722) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537246853) (lf 85764859985936) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688749) (lf 8043645202929371578414) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 1062968272133914712) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 8560199080687033729084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 702645111196188696) (lf 10268893331) (lf 10268893331)) (node (lf 8120508441) (lf 1135043453861691504) (lf 8120508441) (lf 8120508441)) (node (lf 1892581) (lf 9003074032256896827400) (lf 1892581) (lf 1892581)) (lf 141304157634752)) (node (node (lf 121506572181645) (lf 783712100156801052) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 105013292957716) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 909808493555744788) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 83568118489112) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 981880382318559276) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 909834883244310596) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 990895278289027120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175837705) (lf 102258474057744) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 1116992771199860790) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 6936606350433440595976) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104127525053) (lf 8117540277710028996676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972893705) (lf 864774695634173976) (lf 5972893705) (lf 5972893705)) (node (lf 9224227824150620029082) (lf 891817738707189768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 8707628891700623392780) (lf 16443580645) (lf 16443580645)) (lf 3195149)) (node (node (lf 188431) (lf 783712104586002460) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1062930883168428052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 8560136008302017871892) (lf 16980484331) (lf 16980484331)) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 119852807774252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344124075) (lf 102262098051116) (lf 128655344124075) (lf 128655344124075)) (node (lf 5570600981) (lf 909835989198389318) (lf 5570600981) (lf 5570600981)) (node (lf 1153058410315284712) (lf 1062958370958917680) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013707411) (lf 864791188308672528) (lf 12013707411) (lf 12013707411)) (node (lf 7852236851) (lf 8043744292016778559552) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057755) (lf 9002776794681489833992) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 9003074068540780544074) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 819738702581776408) (lf 6107144219) (lf 6107144219)) (node (lf 8389140541) (lf 860280996711710732) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 7748479264659274694668) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 8043744272225569259548) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564237449) (lf 122606955397162) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323242032) (lf 8560235087493820203028) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3514795)))) (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1867944) (lf 7084333443002902364200) (lf 1867944) (lf 1867944)) (node (lf 14832722117) (lf 122609640030256) (lf 14832722117) (lf 14832722117)) (node (lf 8389599349) (lf 7969876236634862157862) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 756688302966505488) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 136347495694380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 1062960569982378058) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171))) (node (node (lf 85772108734610) (lf 136347495694352) (lf 85772108734610) (lf 85772108734610)) (node (lf 4362526745) (lf 1135043453861691470) (lf 4362526745) (lf 4362526745)) (node (lf 1827031) (lf 8117450172732132589576) (lf 1827031) (lf 1827031)) (lf 8658067569)) (node (node (lf 85837127663781805736280076) (lf 9150566928849641881624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 990868890211549196) (lf 1581247) (lf 1581247)) (node (lf 15638241449) (lf 6936723450620822208532) (lf 15638241449) (lf 15638241449)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 981877085260431400) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028197556295) (lf 1044957721042681906) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896983) (lf 846774590507466800) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 85769423388688) (lf 1140973575) (lf 1140973575)) (node (lf 35737416622097) (lf 9298023799943902789678) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510288921) (lf 1044957723861254236) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245805) (lf 9002983988851651575868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 756688303235072024) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 630578720997998600) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 7231790286609372577804) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 8117288054694580748428) (lf 85767141818396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1044916484390125588) (lf 16846250155) (lf 16846250155)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 783712100156727324) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 1135002771930857516) (lf 15637749897) (lf 15637749897)) (node (lf 981902380672499858) (lf 1004421477313478724) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131113) (lf 891820483057057840) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035244966473436872712) (lf 119852807585808) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 63225878437907) (lf 864793389479493690) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 6936642379230459625480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 8560280149878373056580) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307817394325) (lf 83569326522392) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575931) (lf 972852292678778888) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 891789696731316236) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 1319063) (lf 7896026204447548293148) (lf 1319063) (lf 1319063)) (node (lf 1630405) (lf 122606686961702) (lf 1630405) (lf 1630405)) (node (lf 7584211051) (lf 7748515297854340235284) (lf 7584211051) (lf 7584211051)) (lf 3490135))) (node (node (node (lf 9740061028098951421956) (lf 13087146028) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538393350187) (lf 963875879145439276) (lf 33538393350187) (lf 33538393350187)) (node (lf 6241853461) (lf 1004421477447696454) (lf 6241853461) (lf 6241853461)) (node (lf 1153058410180968664) (lf 972892974139195440) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12013756563) (lf 864793387331960848) (lf 12013756563) (lf 12013756563)) (node (lf 958485) (lf 9298122889031309770816) (lf 958485) (lf 958485)) (node (lf 68725718605853) (lf 945830694041813000) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 9003002015344788996178) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 837753098809589784) (lf 10537361555) (lf 10537361555)) (node (lf 8389107757) (lf 122604942131212) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642343) (lf 9002857861673805905932) (lf 66528037642343) (lf 66528037642343)) (lf 3227943)) (node (node (lf 4362346525) (lf 981870487116922908) (lf 4362346525) (lf 4362346525)) (node (lf 1908873) (lf 1004418177033715754) (lf 1908873) (lf 1908873)) (node (lf 7852679251) (lf 8560262109091584475156) (lf 7852679251) (lf 7852679251)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 819747497601056808) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 122610311200816) (lf 14832722061) (lf 14832722061)) (node (lf 1024117) (lf 9003056034351061729318) (lf 1024117) (lf 1024117))) (node (node (lf 7453250302387237781643) (lf 837753097467133968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1135043453861691436) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1004423677276291154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019293) (lf 9003056040948131495986) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 6198808653873847435288) (lf 1237015) (lf 1237015)) (node (lf 532521) (lf 1135024762163822678) (lf 532521) (lf 532521)) (node (lf 12987084341976450695200) (lf 9002956938666584981512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785)) (node (node (lf 103914386186389) (lf 1116976278525575192) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 1044957718492545036) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 6936741465019331723284) (lf 8255283307) (lf 8255283307)) (lf 3522881))) (node (node (node (lf 1122437) (lf 13086588944) (lf 1122437) (lf 1122437)) (node (lf 3288670247) (lf 1116985074618597416) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 1044940129527726140) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1044932977064558640) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239495) (lf 837761893560287248) (lf 3154239495) (lf 3154239495)) (node (lf 26941055115281) (lf 1116988373153480750) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711885015) (lf 1062977068226936936) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 9003056046445689634876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 7895963151853741735960) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 860280996443275272) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 8559955859918876213260) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 85769423519772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 945837291984273428) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 7969795161945964691476) (lf 68727060930661) (lf 68727060930661)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 95660598984739) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 981884780365135916) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241853523) (lf 1044942878508122180) (lf 6241853523) (lf 6241853523)) (node (lf 136905775554793) (lf 990899676335603760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570207763) (lf 138546786959376) (lf 5570207763) (lf 5570207763)) (node (lf 102266796662930) (lf 9298122885732774887482) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410684874907) (lf 8117233999950018412552) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 9003056050843736145988) (lf 1056887) (lf 1056887))) (node (node (lf 972865490711134356) (lf 7084333434206809341976) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 1044909887320743944) (lf 4094124077) (lf 4094124077)) (node (lf 7047274567) (lf 1044912086343614476) (lf 7047274567) (lf 7047274567)) (lf 3490067)) (node (node (lf 1269911) (lf 7896071240443822080028) (lf 1269911) (lf 1269911)) (node (lf 1908935) (lf 1004411579695415334) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 8707745989688981749780) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 11342520453) (lf 864786790262095907) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723179) (lf 1116998268757737516) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499013) (lf 1044943972181205062) (lf 7852499013) (lf 7852499013)) (node (lf 8389615707) (lf 990910671452045360) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 963875879145439248) (lf 1220629) (lf 1220629)) (node (lf 3691405351) (lf 9298140903429819285568) (lf 3691405351) (lf 3691405351)) (node (lf 8389369885) (lf 1062924286098276360) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 9003002018643323879512) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 864774698855563288) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 882810539720867852) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642281) (lf 8707745985290935238668) (lf 66528037642281) (lf 66528037642281)) (lf 3244331)) (node (node (lf 6509830169) (lf 1134992876326748188) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 105015306240048) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 9003001981259928535060) (lf 7718199347) (lf 7718199347)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 837761896110571560) (lf 100617059377319) (lf 100617059377319)) (node (lf 1941725) (lf 134148203995184) (lf 1941725) (lf 1941725)) (node (lf 1135043461982863588) (lf 882798990016774186) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740957921293) (lf 83570400100368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 7084387489496965791790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 1099000918718709842) (lf 1777753) (lf 1777753)) (node (lf 68727329235005) (lf 8560172059089269456956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 6862891440528599253016) (lf 5838675991) (lf 5838675991)) (node (lf 991273) (lf 1135026961187209306) (lf 991273) (lf 991273)) (node (lf 876647) (lf 8707854069482969071624) (lf 876647) (lf 876647)) (lf 8657838145)) (node (node (lf 103914654638229) (lf 6862945485923151052828) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115624304800) (lf 1099000914021089292) (lf 106115624304800) (lf 106115624304800)) (node (lf 7181262891) (lf 801722100888240148) (lf 7181262891) (lf 7181262891)) (lf 3227973))) (node (node (node (lf 1613957) (lf 83567380365336) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 837765192095219756) (lf 7046766631) (lf 7046766631)) (node (lf 7718264915) (lf 891820491177246788) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 891816085010481200) (lf 16577880247) (lf 16577880247))) (node (node (lf 95667109314694) (lf 1116985074618007568) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695672337) (lf 9150449851752004452406) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354006220952) (lf 1099005867393450088) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224522429) (lf 7969939303522319876164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677893641) (lf 9297915701458217795608) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 1004400582565707784) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 8707610877302113878028) (lf 7852630117) (lf 7852630117)) (lf 3227913)) (node (node (lf 778273) (lf 7084333436405832597532) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 7231970434992514236436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490127))) (node (node (node (lf 22541129293831) (lf 102259078152236) (lf 22541129293831) (lf 22541129293831)) (node (lf 90068884532267569981440010) (lf 1135007169977434156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241804357) (lf 1062957271447494724) (lf 6241804357) (lf 6241804357)) (node (lf 141303956283609) (lf 909835981346619440) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 95663954444304) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376620322962) (lf 105559559356480) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029609626) (lf 747672308155727880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9003002008747719229510) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 9150368770466037219352) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 860268902083624972) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 8707664920497642422284) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 1237135) (lf 9150449837458353291292) (lf 1237135) (lf 1237135)) (node (lf 1777861) (lf 1062972118746890278) (lf 1777861) (lf 1777861)) (node (lf 62129856946281) (lf 9002902902068126203924) (lf 62129856946281) (lf 62129856946281)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 105559559241763) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416781) (lf 136347495546924) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262711205956) (lf 1062972120894373958) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8255135803) (lf 1098999263142838320) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 1116998268757737488) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974220161190) (lf 1116998268758130752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 9002812823478508863496) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 9003056064037875679324) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 83569326800920) (lf 14698373275) (lf 14698373275)) (node (lf 138551351550138) (lf 891789698409218060) (lf 138551351550138) (lf 138551351550138)) (node (lf 13282196222757368004648) (lf 9002956940865608237068) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457327)) (node (node (lf 10805813401) (lf 837761893560320040) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519691862294538) (lf 107756703440944) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 882796790993518630) (lf 16443662515) (lf 16443662515)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 417827) (lf 92366493286440) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 111063492804656) (lf 1810635) (lf 1810635)) (node (lf 16309182643) (lf 9002812839971183280166) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 1135012667535679552) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 119854284357676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 1044946177043005514) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 8560136024794692288562) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 1117010363385823248) (lf 86321931657349) (lf 86321931657349)) (node (lf 450601) (lf 7516979278) (lf 450601) (lf 450601)) (node (lf 778327) (lf 9002857859474782650376) (lf 778327) (lf 778327)) (lf 9445859000902036996286)) (node (node (lf 51131384569869) (lf 963853890657894424) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 15638257833) (lf 9003056020057410568204) (lf 15638257833) (lf 15638257833)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 9298023796645367906344) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906414733) (lf 1004410480989077554) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 8707709972986590625834) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 783712100156669968) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622121) (lf 864786792409727022) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348761) (lf 1062968266563772504) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 8117513251714218213436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 702645112269930520) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 12818571312) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 6272559594774731063308) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 121508719730837) (lf 819740897712635932) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 122605479002132) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 945837291111579668) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 83568118751256) (lf 4765048839) (lf 4765048839)) (node (lf 7046766601) (lf 95663954444332) (lf 7046766601) (lf 7046766601)) (node (lf 120410953375891) (lf 1004413780731969604) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 1044938474622779440) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 105557411594256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 91882494649641645491191848) (lf 1116992771199991862) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 67626072629275) (lf 8707493781512778776584) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131228) (lf 8560262135479863541828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054144109948558278664) (lf 83568118562840) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150619963546) (lf 1004411577682149384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908965) (lf 801717702841729036) (lf 1908965) (lf 1908965)) (lf 3244301)) (node (node (lf 778255) (lf 9150368772665060474908) (lf 778255) (lf 778255)) (node (lf 15503909063) (lf 1062972117538930708) (lf 15503909063) (lf 15503909063)) (node (lf 16980484325) (lf 8707709960891962720276) (lf 16980484325) (lf 16980484325)) (lf 3359063))) (node (node (node (lf 9740061023700435124228) (lf 13087014956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128654538793098) (lf 1116994970222805036) (lf 128654538793098) (lf 128654538793098)) (node (lf 7852417045) (lf 909835982755938374) (lf 7852417045) (lf 7852417045)) (node (lf 1153058410315284696) (lf 1098987168514752560) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161191059) (lf 963870381587218448) (lf 14161191059) (lf 14161191059)) (node (lf 7852154901) (lf 963875879816708160) (lf 7852154901) (lf 7852154901)) (node (lf 53332555816989) (lf 846751500763267080) (lf 53332555816989) (lf 53332555816989)) (node (lf 909375) (lf 8117540285406610391122) (lf 909375) (lf 909375))) (node (node (lf 3959644179) (lf 9150404799263056248856) (lf 3959644179) (lf 3959644179)) (node (lf 35738221912093) (lf 1004396184787566604) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 7969840193544191967244) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 1318945) (lf 963856088607408156) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 882810541734133802) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323209264) (lf 8707809040083765051412) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15302197380) (lf 783718700582027304) (lf 15302197380) (lf 15302197380)) (node (lf 15906463941) (lf 118760074313776) (lf 15906463941) (lf 15906463941)) (node (lf 8389599349) (lf 7969885243834116915238) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624270987) (lf 83565836697616) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 138546787385388) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1099000918181838922) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 9002920932959310135346) (lf 16846119099) (lf 16846119099))) (node (node (lf 83572884127876) (lf 136347495825424) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120705079) (lf 981902372954128470) (lf 8120705079) (lf 8120705079)) (node (lf 12987084341976450695256) (lf 9002893888271801679880) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8658067553)) (node (node (lf 85837127663780156267462668) (lf 9298140881439586730008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 1004423672578670604) (lf 1564859) (lf 1564859)) (node (lf 16712016041) (lf 7969741118750436147220) (lf 16712016041) (lf 16712016041)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999046) (lf 92366493712424) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 43435743043599) (lf 882810542942093372) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896951) (lf 882803388063301680) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 92361929850896) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446959) (lf 95663954706478) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120901657) (lf 1062970465587028060) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 8560280145480326545468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 6715371531134182948888) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1004379691844468744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 7305577262904345001996) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 963856087935975452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 891794096455729172) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1062930883168043028) (lf 15772246187) (lf 15772246187)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 864776894657355804) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 864791188308672556) (lf 127554691580040) (lf 127554691580040)) (node (lf 1089988771729391762) (lf 990899682979577924) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131097) (lf 909834881834975280) (lf 8121131097) (lf 8121131097))) (node (node (lf 10035244966473436856328) (lf 6442811408) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 92487031319406406267060242) (lf 864793390553235514) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357895706) (lf 7231790284410349322248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 8707854102468317904964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119307280490633) (lf 83570400264216) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738222026797) (lf 1004421473286946824) (lf 35738222026797) (lf 35738222026797)) (node (lf 2007269) (lf 909804095509233676) (lf 2007269) (lf 2007269)) (lf 3457297)) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 14564253893) (lf 860285396503117862) (lf 14564253893) (lf 14564253893)) (node (lf 7584211047) (lf 7969876226739257507860) (lf 7584211047) (lf 7584211047)) (lf 3178841))) (node (node (node (lf 92919001325703) (lf 136352529055788) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 981890277923356716) (lf 26941055131661) (lf 26941055131661)) (node (lf 7852466245) (lf 990900776048754758) (lf 7852466245) (lf 7852466245)) (node (lf 2056315) (lf 990907372917112880) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 102262098051088) (lf 14161240211) (lf 14161240211)) (node (lf 7852236821) (lf 981890278326222912) (lf 7852236821) (lf 7852236821)) (node (lf 8389402717) (lf 972852292208689160) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 9003056058540317540434) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 864774696573861912) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 1004400582834143244) (lf 8389107741) (lf 8389107741)) (node (lf 62129454243881) (lf 7748515293456293724172) (lf 62129454243881) (lf 62129454243881)) (lf 3309863)) (node (node (lf 6509830173) (lf 9298140883638609985564) (lf 6509830173) (lf 6509830173)) (node (lf 15638143113) (lf 1004423674591936554) (lf 15638143113) (lf 15638143113)) (node (lf 7852679219) (lf 8707836061681529323540) (lf 7852679219) (lf 7852679219)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 819747498674798632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1810629) (lf 127556167467056) (lf 1810629) (lf 1810629)) (node (lf 139104933028083) (lf 9003074048749571244070) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 864774695634010128) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 7084369475098456277038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1044957723190165586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019261) (lf 9003074055346641010738) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677910035) (lf 702645107706527768) (lf 1677910035) (lf 1677910035)) (node (lf 532505) (lf 9298276023513268551766) (lf 532505) (lf 532505)) (node (lf 12987084341976450662432) (lf 8707836055084459556872) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658034753)) (node (node (lf 121506572230805) (lf 1134990677303492632) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575921) (lf 1062954524816015372) (lf 4362575921) (lf 4362575921)) (node (lf 7315742795) (lf 7231889370199221420052) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 702645107102547992) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1134999473396514856) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 1044957721713770556) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1062947375842476080) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 864783491727163408) (lf 5301985295) (lf 5301985295)) (node (lf 62125695672361) (lf 9298276001523035996206) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384921) (lf 1062977062656868447) (lf 14564384921) (lf 14564384921)) (node (lf 141304224719069) (lf 9003074060844199149628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 756688306724732952) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 105012487651336) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 270363) (lf 1116978477548273692) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 1004418175557320724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 8560090972305744085012) (lf 68727060930605) (lf 68727060930605)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 95662008287276) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 100062001020972) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973368901) (lf 1044942872669577284) (lf 5973368901) (lf 5973368901)) (node (lf 136905775554777) (lf 1044942872669356080) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422740499) (lf 819750793317302288) (lf 3422740499) (lf 3422740499)) (node (lf 133053390700723) (lf 1135009369001033786) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675210) (lf 8559955857719852957704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 9003074065242245660740) (lf 1056879) (lf 1056879))) (node (node (lf 972861642219094152) (lf 783709903281045528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 1044957718224109576) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 1062926485121531916) (lf 7047274535) (lf 7047274535)) (lf 3424537)) (node (node (lf 1269903) (lf 8043645193033766928412) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 1004418176765280294) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 9002893894868871446548) (lf 16040943791) (lf 16040943791)) (lf 3490139))) (node (node (node (lf 11342651529) (lf 864786790463569966) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964941) (lf 1135012667535654956) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241689621) (lf 1044957722384859206) (lf 6241689621) (lf 6241689621)) (node (lf 8389615675) (lf 1044953867785797680) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677893651) (lf 981890277923356688) (lf 1677893651) (lf 1677893651)) (node (lf 100617327796375) (lf 105560633245760) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1098953083654111240) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 8707908156658962727000) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 9150449835259330035736) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 882782499154460684) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 9002893890470824935436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309867)) (node (node (lf 4362346513) (lf 9298275991627431346204) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 122607492284464) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691)) (lf 3228009)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 837761897184313384) (lf 96218610196615) (lf 96218610196615)) (node (lf 1810573) (lf 134155384815664) (lf 1810573) (lf 1810573)) (node (lf 138555110105330) (lf 972870983906361386) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9887652990688889487364) (lf 1116976278524854288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 837765195719196718) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510288983) (lf 990910671653404760) (lf 6510288983) (lf 6510288983)) (node (lf 68726792364093) (lf 8707746011679214305340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175955) (lf 7084252369413516525592) (lf 3691175955) (lf 3691175955)) (node (lf 991257) (lf 9298276025712291807322) (lf 991257) (lf 991257)) (node (lf 876579) (lf 9003001974662858768392) (lf 876579) (lf 876579)) (lf 17249050873)) (node (node (lf 121506840682645) (lf 756690506821730332) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922748) (lf 860278798225293332) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 846758097833033748) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1105927) (lf 107212584615960) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 864786790262095916) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107586579) (lf 891820484734795844) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 909830483788398640) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 1134999473395925008) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 9298023804341949300790) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 1099008066416705644) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 8117513256112264724548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48929945329673) (lf 783709901133545496) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260109979) (lf 882810539452432392) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 9002758782482003574796) (lf 7315693637) (lf 7315693637)) (lf 3293449)) (node (node (lf 221207) (lf 783712102304301084) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 1004423673115541524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 7305757411287486660628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539279))) (node (node (node (lf 13745036271621) (lf 105557411594275) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 864793387331960876) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499027) (lf 1062972120760156228) (lf 7852499027) (lf 7852499027)) (node (lf 136905641238745) (lf 945864778902454320) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82814444134824463330082835) (lf 95665028186128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499763) (lf 105560633098304) (lf 499763) (lf 499763)) (node (lf 9224371956382669815962) (lf 7969741112153366380552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 9003056051943247773766) (lf 1007711) (lf 1007711))) (node (node (lf 1946378259) (lf 9297942723055982067736) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 666609717040283660) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 9002812825677532119052) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 1908933) (lf 1098983323579875366) (lf 1908933) (lf 1908933)) (node (lf 70926084186217) (lf 9002920916466635718676) (lf 70926084186217) (lf 70926084186217)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 105559559266368) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 117654187327532) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262711205908) (lf 1099000917913403462) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16980599027) (lf 1062977062656868400) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 1135012667535654928) (lf 1677893637) (lf 1677893637)) (node (lf 1107989974220161174) (lf 1135012667536048192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297944732) (lf 7231970428395444469768) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 9003074078436385194076) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 83570400542744) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 1004411577950584844) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044840) (lf 8560262104693537964044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506479)) (node (node (lf 12953329821) (lf 864783491727196200) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 107764957872176) (lf 15772377291) (lf 15772377291)) (node (lf 16577880275) (lf 972868784883105830) (lf 16577880275) (lf 16577880275)) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 15369314437) (lf 1116985074618040360) (lf 15369314437) (lf 15369314437)) (node (lf 1941707) (lf 122609103093808) (lf 1941707) (lf 1941707)) (node (lf 2007157) (lf 8560136018197622521894) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 117655261069347) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1117012562409111596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 1044946171204460618) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315707) (lf 8707709977384637136946) (lf 16846315707) (lf 16846315707))) (node (node (lf 702645114753925252) (lf 119854284357648) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 450585) (lf 136347495694414) (lf 450585) (lf 450585)) (node (lf 778319) (lf 7748515291257270468616) (lf 778319) (lf 778319)) (lf 2105473)) (node (node (lf 85837127537679366701088780) (lf 9298122867041077215256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 1004418175020449804) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 9003074034455920082956) (lf 16712016101) (lf 16712016101)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 92366493564968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906611341) (lf 1004418177570586674) (lf 15906611341) (lf 15906611341)) (node (lf 8121147479) (lf 9002857878166480322602) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 864776894657298448) (lf 1171471) (lf 1171471)) (node (lf 26941189333009) (lf 864786793483468846) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526426882073) (lf 1099000919121363032) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852565098911132447113276) (lf 8560235109484052758588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282175639) (lf 9150287705672744402968) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 122609640030271) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 666609713886167052) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 121508719730829) (lf 837755296490553372) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 882810540257738772) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 972858889278455828) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 85764860043292) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 95665028186156) (lf 11342766217) (lf 11342766217)) (node (lf 133605361344659) (lf 1004418178778546244) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147497) (lf 1062952873400696880) (lf 8121147497) (lf 8121147497))) (node (node (lf 10035244958226898321416) (lf 5234851856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 9298276005921082507318) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 9002641686692668473352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345131196) (lf 8707836088069808390212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119307280507029) (lf 963853888912719896) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227823600260169882) (lf 909832137216704520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 846753699786522636) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 86441664369572614215221262) (lf 9297942725255005323292) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 1098983322371915796) (lf 14430036103) (lf 14430036103)) (node (lf 138554371817700) (lf 9002857866071852417044) (lf 138554371817700) (lf 138554371817700)) (lf 3408215))) (node (node (node (lf 9740061028098481635332) (lf 7516553251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128655344099466) (lf 1135009369000722476) (lf 128655344099466) (lf 128655344099466)) (node (lf 6241853509) (lf 1004418178912763974) (lf 6241853509) (lf 6241853509)) (node (lf 1121531563521933528) (lf 1044946171204288560) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 100063074762768) (lf 12013723795) (lf 12013723795)) (node (lf 499733) (lf 963875880890449984) (lf 499733) (lf 499733)) (node (lf 8389369947) (lf 882780298319101960) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 9002984000946279481426) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 9297978751853001097240) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311901) (lf 105012756086796) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 8560136003903971360780) (lf 15503777959) (lf 15503777959)) (lf 3162407)) (node (node (lf 2214830105) (lf 963856089681149980) (lf 2214830105) (lf 2214830105)) (node (lf 1908953) (lf 1004410480452206634) (lf 1908953) (lf 1908953)) (node (lf 13577380161132188991536) (lf 9002956945263654748180) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 15302197380) (lf 783718701655769128) (lf 15302197380) (lf 15302197380)) (node (lf 13624713357) (lf 118753631862832) (lf 13624713357) (lf 13624713357)) (node (lf 8121131109) (lf 8560262118987189125158) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476885643) (lf 783709901133381648) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 136347495825452) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 1004421478253002834) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 9002983983354093436978) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 138546787516432) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691323417) (lf 9150566962934502342742) (lf 3691323417) (lf 3691323417)) (node (lf 12986944728738600517664) (lf 7969885227341442498568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 8658067521)) (node (node (lf 85837127663781805736230924) (lf 1116976278525444120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1044940126306500620) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425576) (lf 9002758786880050085908) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1116985074618466344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339945998) (lf 1004413780195098684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 945853783786012720) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 783718697226534928) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688721) (lf 1116988373153349678) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769369) (lf 1062972122370768988) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067245757) (lf 9003002003250161090620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 7084306412609045069848) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 860268901815189512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 7748299120674179547148) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 981870486713892892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1004411578487455764) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1098959680723877908) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 92361929850915) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 100060793061420) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 990899676537126980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121032793) (lf 945863679390810160) (lf 8121032793) (lf 8121032793))) (node (node (lf 1543675923) (lf 7516553232) (lf 1543675923) (lf 1543675923)) (node (lf 102816619585683) (lf 9150449853951027707962) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 9003002007648207601732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 720660063086346376) (lf 1116976278525018136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 1004423672310235144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 972854491231944716) (lf 1876165) (lf 1876165)) (lf 3490065)) (node (node (lf 1564833) (lf 837755299040804892) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 860290894061338662) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 8117450179329202356244) (lf 7584211023) (lf 7584211023)) (lf 3277145))) (node (node (node (lf 92919001325701) (lf 138546786959395) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 105559559241772) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973254165) (lf 1004423676470984774) (lf 5973254165) (lf 5973254165)) (node (lf 8389615731) (lf 1062964968028782640) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 1135009369000722448) (lf 14161436819) (lf 14161436819)) (node (lf 1387172460931465236) (lf 981890279399964736) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 6510321693) (lf 990866690986606600) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 8560280160873489334360) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 7896071238244798824472) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 846753702135431180) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642341) (lf 7969876222341210996748) (lf 66528037642341) (lf 66528037642341)) (lf 3326247)) (node (node (lf 2214797329) (lf 85769423945756) (lf 2214797329) (lf 2214797329)) (node (lf 1044953874094915720) (lf 1044940128319766570) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7986896947) (lf 9002983966861419020308) (lf 7986896947) (lf 7986896947)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9150404808059149271080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941701) (lf 129755190755376) (lf 1941701) (lf 1941701)) (node (lf 139104933028069) (lf 801734195516145706) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 963853888912556048) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 819750797209681966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 7969876248729490063420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910023) (lf 6420169582758764707864) (lf 1677910023) (lf 1677910023)) (node (lf 991297) (lf 1117012562409160794) (lf 991297) (lf 991297)) (node (lf 843877) (lf 9002983960264349253640) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 103914386186381) (lf 9298275989428408090648) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 1062926485121916940) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742763) (lf 8560054943508725055508) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 1155205) (lf 702645109250031640) (lf 1155205) (lf 1155205)) (node (lf 57727649128487) (lf 9298275998224501112872) (lf 57727649128487) (lf 57727649128487)) (node (lf 7718232147) (lf 1062972120223285308) (lf 7718232147) (lf 7718232147)) (node (lf 16712130743) (lf 1098976173398310960) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 92365419511824) (lf 11745222795) (lf 11745222795)) (node (lf 35737416605713) (lf 864791190456238134) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762043033) (lf 1062977070374420584) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719037) (lf 7453376426261984362564) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13745439023113) (lf 756688307798474776) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 122604673695752) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 9002677717688710758412) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 270359) (lf 1134992876326191132) (lf 270359) (lf 270359)) (node (lf 1876165) (lf 972858889748545556) (lf 1876165) (lf 1876165)) (node (lf 68726792429613) (lf 8707664924895688933396) (lf 68726792429613) (lf 68726792429613)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 107214597963820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 100063074762796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852466259) (lf 1044957722250641476) (lf 7852466259) (lf 7852466259)) (node (lf 136905775456473) (lf 1062957271447273520) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422773267) (lf 837765192095219728) (lf 3422773267) (lf 3422773267)) (node (lf 133053122240658) (lf 9298276008120105762874) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191345281055680184474) (lf 8707529810309797806088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 8560262136579375169606) (lf 1056863) (lf 1056863))) (node (node (lf 972865490711134344) (lf 783709904489005080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 1062954524547579912) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 1098955282677366796) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 1564827) (lf 864776896805077020) (lf 1564827) (lf 1564827)) (node (lf 14564253833) (lf 1004421475300212774) (lf 14564253833) (lf 14564253833)) (node (lf 16040911023) (lf 7969885233938512265236) (lf 16040911023) (lf 16040911023)) (lf 3318163))) (node (node (node (lf 756688309476966532) (lf 105558351282211) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350157) (lf 119852807864364) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852498965) (lf 1062958376529264710) (lf 7852498965) (lf 7852498965)) (node (lf 8255332443) (lf 1062968266563715120) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946329107) (lf 105559559241744) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418983) (lf 1116998268757999680) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 6936777487219280986120) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 9003056061838852423768) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 9298023787849274884120) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 1004410478438940684) (lf 139101174472861) (lf 139101174472861)) (node (lf 108807751488355205487820840) (lf 9002902897670079692812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359023)) (node (node (lf 6509830161) (lf 783718697226567720) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 105015977410608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 9003056024455457079316) (lf 16846332147) (lf 16846332147)) (lf 3309929)))) (node (node (node (node (lf 873778601320824964) (lf 3391869) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127005338443943) (lf 864783493874843688) (lf 127005338443943) (lf 127005338443943)) (node (lf 1941645) (lf 860290894866645042) (lf 1941645) (lf 1941645)) (node (lf 136355885498596) (lf 1062942977795948586) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9887652997285959254020) (lf 1134990677302771728) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 864786791201767470) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901719) (lf 1004423677678944344) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 9002893916859104002108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659603) (lf 702645109988229144) (lf 5838659603) (lf 5838659603)) (node (lf 8120705065) (lf 138546787516512) (lf 8120705065) (lf 8120705065)) (node (lf 942115) (lf 8707908112678497615880) (lf 942115) (lf 942115)) (lf 17249050817)) (node (node (lf 103914654638221) (lf 9150341751067296202780) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 1004393986301149204) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 882786895388868628) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 864774695634100248) (lf 1543577607) (lf 1543577607)) (node (lf 3288670217) (lf 95662746484780) (lf 3288670217) (lf 3288670217)) (node (lf 63227757748243) (lf 1004411581708681284) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 945859281344233520) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854089) (lf 95660598984720) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446953) (lf 100062001217590) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398278219) (lf 5460866824533992112136) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 8560235113882099269700) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5972893717) (lf 819738698689380376) (lf 5972893717) (lf 5972893717)) (node (lf 7010609527555859234970) (lf 882780300131205128) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 765688905688498188) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 221199) (lf 7895990175650529263644) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 1044916484390510612) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 7969840197942238478356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293523))) (node (node (node (lf 22541129293829) (lf 105557613084716) (lf 22541129293829) (lf 22541129293829)) (node (lf 129205167055019) (lf 963872580610506796) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241804309) (lf 1098986074036666436) (lf 6241804309) (lf 6241804309)) (node (lf 141303956185305) (lf 972886377069330480) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659219) (lf 1116988373152940048) (lf 10134659219) (lf 10134659219)) (node (lf 417813) (lf 1116998268757852224) (lf 417813) (lf 417813)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (node (lf 1007679) (lf 9003074066341757288518) (lf 1007679) (lf 1007679))) (node (node (lf 1946378251) (lf 7084369463003828371480) (lf 1946378251) (lf 1946378251)) (node (lf 4362575917) (lf 1004384090159480844) (lf 4362575917) (lf 4362575917)) (node (lf 16040911047) (lf 7231970430594467725324) (lf 16040911047) (lf 16040911047)) (lf 3408159)) (node (node (lf 1826967) (lf 85768350056476) (lf 1826967) (lf 1826967)) (node (lf 1613961) (lf 1099000915765919782) (lf 1613961) (lf 1613961)) (node (lf 62129722695729) (lf 7969939277134040809492) (lf 62129722695729) (lf 62129722695729)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 1116998268757737507) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 117655261069356) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711091220) (lf 1004418179181199434) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16980599019) (lf 1099005860212703280) (lf 16980599019) (lf 16980599019))) (node (node (lf 204821) (lf 6443089936) (lf 204821) (lf 204821)) (node (lf 1107989974220062870) (lf 9298276011418640646208) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 7969840191345168711688) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 9003074085033454960744) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 1134990677303214104) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551351550108) (lf 909832137485139980) (lf 138551351550108) (lf 138551351550108)) (node (lf 13282196226605860028456) (lf 9002983962463372509196) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522863)) (node (node (lf 12953329817) (lf 92364211585064) (lf 12953329817) (lf 12953329817)) (node (lf 14698504331) (lf 107758515421232) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 1044926379994775590) (lf 16577880243) (lf 16577880243)) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 1376388) (lf 1134999473395957800) (lf 1376388) (lf 1376388)) (node (lf 1663117) (lf 115461539381296) (lf 1663117) (lf 1663117)) (node (lf 8121131123) (lf 8707709970787567370278) (lf 8121131123) (lf 8121131123))) (node (node (lf 11476770955) (lf 702645106632753168) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 7516979244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215151126) (lf 1044957722653294666) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 9002857882564526833714) (lf 16846250203) (lf 16846250203))) (node (node (lf 702645114753925252) (lf 7516979216) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 991287) (lf 138546787385422) (lf 991287) (lf 991287)) (node (lf 1827035) (lf 7969876220142187741192) (lf 1827035) (lf 1827035)) (lf 8658067577)) (node (node (lf 85837127663781805736280084) (lf 981868288093667352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 972854491702034444) (lf 516143) (lf 516143)) (node (lf 136904835899561) (lf 747678905225494548) (lf 136904835899561) (lf 136904835899561)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531660455) (lf 963862686750916648) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062970471896088716) (lf 1044940128856637490) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147447) (lf 9002920928561263624234) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 85768349646864) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688745) (lf 9150449847353957941294) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967257) (lf 1044956066809110620) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792886373586534460) (lf 8560262131081817030716) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429659287) (lf 9297861658262689251352) (lf 14429659287) (lf 14429659287)) (node (lf 67623924883483) (lf 860264503768612872) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 6936642381429482881036) (lf 1876163) (lf 1876163)) (lf 3195139)) (node (node (lf 6936696433977169445004) (lf 864776894657429532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 882786897200971796) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 990873288056373268) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 85766403620892) (lf 10134560903) (lf 10134560903)) (node (lf 15637749927) (lf 1116988373152940076) (lf 15637749927) (lf 15637749927)) (node (lf 1089990970954113218) (lf 972885278027612228) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 1098981670956531760) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035244966473436872716) (lf 117653515894800) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3959873587) (lf 8043645209526441345082) (lf 3959873587) (lf 3959873587)) (node (lf 104575551798932480008470554) (lf 666607514862911496) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345000124) (lf 9002983993249698086980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88520954912905) (lf 981868287690637336) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 1004418174752014344) (lf 1548349) (lf 1548349)) (node (lf 1941733) (lf 882782497342357516) (lf 1941733) (lf 1941733)) (lf 3326221)) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 1099000914557960212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 9740061028098951421958) (lf 7516741676) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053944579064422538) (lf 105558351282220) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852499033) (lf 972886377539240006) (lf 7852499033) (lf 7852499033)) (node (lf 1153058410315186392) (lf 1098989367538040880) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161207443) (lf 1116992771199516688) (lf 14161207443) (lf 14161207443)) (node (lf 958525) (lf 9150548936441364922432) (lf 958525) (lf 958525)) (node (lf 6241869853) (lf 909801896485978120) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8560280157574954451026) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 7084387477402337886232) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 76972189679628) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 8707709956493916209164) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 2214830097) (lf 9150548916650155622428) (lf 2214830097) (lf 2214830097)) (node (lf 1777801) (lf 891817740988891178) (lf 1777801) (lf 1777801)) (node (lf 1990771) (lf 8117540251321749930004) (lf 1990771) (lf 1990771)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 1867908) (lf 9297942731852075089960) (lf 1867908) (lf 1867908)) (node (lf 15906611403) (lf 122610042732592) (lf 15906611403) (lf 15906611403)) (node (lf 991349) (lf 8707836071577133973542) (lf 991349) (lf 991349))) (node (node (lf 13624500363) (lf 819738698689216528) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 138546787516460) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 990907373118521426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 8707908135768241799218) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85772108734596) (lf 1135043453861691408) (lf 85772108734596) (lf 85772108734596)) (node (lf 8120623129) (lf 9298140915524447191126) (lf 8120623129) (lf 8120623129)) (node (lf 106390194929471084095537184) (lf 8117513223126915891208) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658034801)) (node (node (lf 86322065875085) (lf 1134990677303361560) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1044912086343999500) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 765693303735009300) (lf 1925227) (lf 1925227)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1134999473396383784) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339913230) (lf 1004423675799896124) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130803) (lf 972875381952888880) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239499) (lf 819747494782369808) (lf 3154239499) (lf 3154239499)) (node (lf 35737416605737) (lf 1135002771931267118) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449987498008) (lf 1099000919389798492) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139105067180221) (lf 8707908141265799938108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 756688305516773400) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 1004384089891045384) (lf 103916399648939) (lf 103916399648939)) (node (lf 1089999768121016514) (lf 8117234002149041668108) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 85768349777948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1004413777510744084) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 7231925398996240449556) (lf 68727060930667) (lf 68727060930667)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 92363473387560) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 963870381587218476) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 1004423676336767044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 972885277557686320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422724115) (lf 136347495268368) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 102261024473146) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 7969660047360073564168) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8707908145663846449220) (lf 1056891) (lf 1056891))) (node (node (lf 7969714099905612644488) (lf 1134990677302935576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723839311931) (lf 1044940126038065160) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 990868890009862156) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 1826977) (lf 864776895597117468) (lf 1826977) (lf 1826977)) (node (lf 1777863) (lf 1004410480183771174) (lf 1777863) (lf 1777863)) (node (lf 7584210991) (lf 8560172037099036901396) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 10268778629) (lf 138546787147820) (lf 10268778629) (lf 10268778629)) (node (lf 33538124898317) (lf 105560632983596) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852466197) (lf 1044943978019749958) (lf 7852466197) (lf 7852466197)) (node (lf 8389615723) (lf 1098993765584617520) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 105558351282192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150566950839874437184) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 1044909887320358920) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 8707854113463434182744) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 864774697781821464) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 1004406080392364044) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129454227497) (lf 8117450174931155845132) (lf 62129454227497) (lf 62129454227497)) (lf 3162411)) (node (node (lf 4362346521) (lf 1134992876326617116) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 1044957720505810986) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 8560280123490093989908) (lf 8255332403) (lf 8255332403)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 9297978760649094119464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613965) (lf 134153237332016) (lf 1613965) (lf 1613965)) (node (lf 1135043461982863588) (lf 846770192460939306) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559941) (lf 83569326358544) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 9150404811357684154414) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1098993770618060882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 8117450201319434911804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 6715317487938654404632) (lf 3691192343) (lf 3691192343)) (node (lf 335897) (lf 1135026961187078234) (lf 335897) (lf 335897)) (node (lf 876645) (lf 8560280116893024223240) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 88521223348365) (lf 756690502258327580) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728417) (lf 1062972117002059788) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255266891) (lf 9002776801278559600660) (lf 8255266891) (lf 8255266891)) (lf 3195205))) (node (node (node (lf 1220741) (lf 83565836787736) (lf 1220741) (lf 1220741)) (node (lf 2751782921) (lf 819750793317302316) (lf 2751782921) (lf 2751782921)) (node (lf 5839151123) (lf 1099000917242314812) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 882808885621522480) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 92366493253648) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446957) (lf 864791191529979958) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711884953) (lf 1099005865245966440) (lf 16711884953) (lf 16711884953)) (node (lf 141304224653501) (lf 7969885260326791331908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910025) (lf 9150341748868272947224) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393259) (lf 860285394489851912) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 6936723446222775697420) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 270351) (lf 6862972507520915324956) (lf 270351) (lf 270351)) (node (lf 1613957) (lf 1004421474092253204) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 9002812830075578630164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359))) (node (node (node (lf 1122313) (lf 102258474057763) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1116992771199516716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5973368853) (lf 1062957277017636932) (lf 5973368853) (lf 5973368853)) (node (lf 141303956283625) (lf 1098986069003108400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570256915) (lf 864786790262095888) (lf 5570256915) (lf 5570256915)) (node (lf 133053390676114) (lf 981890277923471424) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956933029675162) (lf 9002677715489687502856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8707836089169320017990) (lf 1007735) (lf 1007735))) (node (node (lf 972865490711117960) (lf 783709905562746904) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064438813) (lf 1098983321566609416) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 8560090967907697573900) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 1826971) (lf 864776897878818844) (lf 1826971) (lf 1826971)) (node (lf 15637995657) (lf 1004423674323501094) (lf 15637995657) (lf 15637995657)) (node (lf 131407344877742) (lf 8707754996888236507156) (lf 131407344877742) (lf 131407344877742)) (lf 3375457))) (node (node (node (lf 1138699) (lf 105558351306816) (lf 1138699) (lf 1138699)) (node (lf 59927477755949) (lf 6443089964) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852302357) (lf 1062958370959122502) (lf 7852302357) (lf 7852302357)) (node (lf 8255332411) (lf 1098997064119550000) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946361877) (lf 105560632983568) (lf 1946361877) (lf 1946361877)) (node (lf 855784546461073558) (lf 1135012667535917120) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766813) (lf 8560090965708674318344) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 9003074076237361938520) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 963853888912998424) (lf 14698111115) (lf 14698111115)) (node (lf 105565801365660) (lf 891817738975625228) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282160193960349040680) (lf 7969939272735994298380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440943)) (node (node (lf 6510092321) (lf 819747494782402600) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 122608163455024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 9003074038853966594068) (lf 16443662547) (lf 16443662547)) (lf 3342697)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 864783494948585512) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611397) (lf 1004406082942500914) (lf 15906611397) (lf 15906611397)) (node (lf 138554908754148) (lf 1098971775351783466) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246859) (lf 756690501989793808) (lf 10537246859) (lf 10537246859)) (node (lf 26941189365777) (lf 7896071250339426730030) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973401625) (lf 1044957723592818776) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 8560181066288524214332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 8043483061248158040088) (lf 5838921751) (lf 5838921751)) (node (lf 8120705049) (lf 1135043453861691488) (lf 8120705049) (lf 8120705049)) (node (lf 106994141370981130044981282) (lf 9003056017858387312648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018049)) (node (node (lf 103914386137229) (lf 9297915703657241051164) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922720) (lf 1004396185324437524) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726091) (lf 891794094777827348) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 7046832169) (lf 963865983540641836) (lf 7046832169) (lf 7046832169)) (node (lf 102158438020456222074355730) (lf 909834889686761540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 972880879511109680) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 100059182366736) (lf 18143082815497) (lf 18143082815497)) (node (lf 62125695639569) (lf 9150548930943806783542) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072694859) (lf 630578717843881992) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 9002956971651933814852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797321) (lf 837753097467297816) (lf 2214797321) (lf 2214797321)) (node (lf 9224227824150620029098) (lf 1004410478170505224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 6936741460621285212172) (lf 15906709733) (lf 15906709733)) (lf 3178765)) (node (node (lf 778267) (lf 783712103512260636) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 1044957719029415956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 8117414150532183326740) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 107215269134380) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266259726474) (lf 102261024309292) (lf 102266259726474) (lf 102266259726474)) (node (lf 7852417093) (lf 1099000917779185732) (lf 7852417093) (lf 7852417093)) (node (lf 9445854497302812360920) (lf 990900775847247920) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 1135002771930857488) (lf 10403094675) (lf 10403094675)) (node (lf 958515) (lf 1135012667535769664) (lf 958515) (lf 958515)) (node (lf 6510321755) (lf 6936741458422261956616) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 9002983996548232970314) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 819738701508034584) (lf 3959660571) (lf 3959660571)) (node (lf 4362575901) (lf 1004393985764278284) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 7305757406889440149516) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 1826959) (lf 1116978477548552220) (lf 1826959) (lf 1826959)) (node (lf 15638143173) (lf 105014769352746) (lf 15638143173) (lf 15638143173)) (node (lf 13577312605488510992432) (lf 8117513229723985657876) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3490145))) (node (node (node (lf 2885902347) (lf 1116998268757762112) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 1117010363385823276) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 972888576562495562) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1099008059235991600) (lf 16980599003) (lf 16980599003))) (node (node (lf 237589) (lf 117654187327504) (lf 237589) (lf 237589)) (node (lf 9076653868811560468630) (lf 117654187327566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 8560136001704948105224) (lf 794719) (lf 794719)) (lf 1958111)) (node (node (lf 51129237020685) (lf 8043744270026546003992) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 909804096918732812) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 9003001976861882023948) (lf 16712016103) (lf 16712016103)) (lf 3326257)) (node (node (lf 319523) (lf 981877083783659560) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 122608700391472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 1062940778772693030) (lf 16846315731) (lf 16846315731)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p27230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112e1d7844aa0170d8c2768fe084171484105500983d20d34803c15f030d40162318ebaa00711dc2318ebc836b1c442818ffb08661f3c3e88829103e1f5c3e28771036a121a800c711094e13b47f78fff83d61f8c3ac81869ffb1c442538fef03d61f8c7fe87598f261d627fec18704f606127f0c1f71fc13fee0b38679086613227fcc681067d3d867b081848a2713fc2894ff7871a049417b4ff583d613b47f9c4ff0e221dc43278ff18fb6204e40a88129fdf13fc0f584ed0a1d3fb6572843315d916362ad858c9fd7374c76384571d7d3fa66f88ecd08c23ba27f3c6e90de21b0a225c60308953f965e38c9908c2317a7f1ce571b5a1184737444b81da112a6b0cd611a4e11846ae4fe189fe1c642878f5d0729131e0b08433098d3f7e1d685ab0a5d0d061c583409fbb071c0e8814c9fb700c402480749fb3073c0ee814c9faf3f2c0fc81d103553f56071844c9fa700bc083801700e93f4628484b89f9f01241154fcd8a0e142422345638ac6157c3814fcb83f205327e4c2ad154d3f1e1d780e308953f1634083409f870ebc2254fc18aa201042bc80651f7f1fd439dc7d50e753d362ad82268eeb3d343ba4fbd81560a1a1a1c38b06853eee1c5868106853ee60b681ac9f6f16ac04782649f6b1c1c30586a085330e3c14c4d53871207ec1cc4d3f8a96083a69ecd3d1a8234fc1368d669a833bfc1348d409a7b34f46a282711aa5388e13a8e229f6714dc2bc4fb18baa174c2974faf840201ec12b4fad878e0fb24f3c9e714fe02644814fab85f608b27d4c03702093e9e37886e70ccd3e9638486a09f47049c2494fa1871617d42fc83449f3f071c0e8814e8f371f543cd4f9d838e07440aa4f938a9a3e4a7cdc54b0c313e6601a82069f2f00d41074f958d7e186a7c9c0390415343e6878d1b08be342278cc5651e313e4607f81868ee3129c287474b8e3a1b22315c1f50e2a13fc2e7838701560c8c3eb87dd1052202c3ad8775104e1d2c4048f8f050e031c06485e10bc609342a9803f00f600842ca853304ae1dcc3b887d510221cb43f487690016147c10b811b0c56071437281590cd60d0a7c7c5cf070e0ab405582849f1b0dd438e839c9f17173c2d985e09f1313fc38a85109f0f0e8429d83b284b314e412c4f859ece1c6c3814f83875614241e34f81810209523c0c8170f01055e01b820c82a7054c0e481569eff03b42274f7d8e6e1e5a7bdc54304153de601283b29eef150c7bac03504153dce41487749ee313fc28881851edf1f647b6c81f0ea93dae0fe8f69824e05527b3c67d0cf614ba7b2c5a30bad0e7e1c4871f073d3d8e1c4839e9ec306f40634f5f8b9e0a9c2f14f5d8f1e1f7e3f087de9eb700cc05e801c9eb304940fe81549eaf141c1c5868b0e0506c630180ed05a906be0d781c703613d4628f8f510b7920662aa804307811cde40c87368cd3014c1f646658cd21ba43324f558d2a16f27a9c7250f293d463fc88170fc93d3e2ee85b89e8f164c2dc4f418062081a79dc5dd0aed3ce6051818f032e078279ac3b30b7a3cce3cc87fd90221ff2797c63f02620bea3d5c7ab102e1e526a5c6010d160b5a3d8c63f0262124a3d0c1eb038a143c3ad88290fad1db63d588170e7d1d9e32886570e0519760e581c905321be417e410f8a860822084c10f0022042232ac087014516fe32a865d0e0516ee027822a8a2f16fc28b85ba8d9b164c2de40bd81be03740f0401b817a006c3668417004a107472a47658af21ca67a387648d9b3cec20a80211aa5006e05e80ab00ba02b4052801b0f610a5e1c782968d971b2c37386cc8037352c3b680250046367400f820f004a007c00380030a42149c5fd8bff080e392c2c983f70f5a1ca43b387a11e963d046fc801b1c92063c0cb809f00a60f1c09781e09a97352c3b6c54d0ed9352e0128e531e5e352c799476d803e083a399c7330ed9352e00380050002155410a83bf0ed61e9e3ea87a68f6302f40568f3b1e7200840038003000210041e48d4b0f6235223b7cf350edd3d3641488048f3f205c3d547258e4a1e7a7a5c0050002154c10a4f498f3e3d1e40b87ee9e8b205c3b747b18b260fdc2a883bf0e5f3cf43d6401b804a006c6fc42598d2e16f200dc02517fe008c6ce8bfb003e001c00280030146101c20e80150032006c04280871c96395470c859907ee1eb43d887290e5e1e843b98f4104b20954724832304e215941e38e3706ee04140fe8f43824e07827a0c00700023cfe2a883be8fe31ca43f84f2f804a3cbc00f8e531bf2091c1064f3d8e521e8279dc0250042351a79cc021004a351c1ed8d509e6f16f43d58f35902e1fe2799c3d11c910a4e1c782929e631cbc3d84f2f8a8615347294f2d902e1d92795c8110ee13ca62a985789e4f038c0864f2581963c8e3ee8f2190161d2a097c12b025e007278fc12d0252007278ec123024200721cec38907393c6e05582a901913c66029822a9e2f0dbc0fd839c9e2b1e14414881a872b0e041ca462181c20b5230dc6210a4a186a789cf131e2a0c6c183895c9e2b3c4c55c830512e53c4e18a83010626258a711c27904d6388a788c0e10bf20b52787c1c903a206b2786c1f9024a0552785c1cb03a606b2784c52b059e08b246ac2ab05822352783c6ef0dda3c16025804f03c13c0e15582c111b93c06019810c9dff09ec13b82711a79) (q (ReplayFast.packedGroup 6 0x1e5a860c02f008a007274acea91b7a11dc74a4075808a01d285fcffb0a1d42f62a0861ca17704940a8504783ee411a85cc5230a5a187285bc54b041142d62a18f96a16700c4858c547041d42be3e387daa15b1f443ec50ab80be0322854c7570f1d429e05680c6a14b02b43a747c38f861f5c28950a3859a00720b4c16902d60072850c2f305a9427e0b68fba8a93152430e508f8b9e02ac3eb87dd1ee63c844018f8f211e031a84ec7471001426e7af9028a133091c81350978c6e1c0a84ac5d1085917f62fe8702a1271b2c848c0371a7d423e13985e0a11b00dc107508b8dd60a62844cf310ebd421e014809ca10b17cc30e508386ca1c341ca508189de41fe3858510a0fb1c7480d4f5f8fba200c79087d71ee60afc05585cf1ebe202411d80c88c570ab4315507b8b4209827a1c5091e851e3638683950d461fb43c650798206040400e50778fe21d02196c0a5037a0cb283ad0410bc13ff638a8ffd205141ce14982990ba60992838cf230a2541be7b98748a0db07640a6506b816610ba834c4ef1009419e34584daa0cb056c0c3480583d60ae404c9029100a1f740de8f21018d418e316811f091141861609046a0bf049417d50458b9a4112828c52505a9209615480ab072a414406347598eb2209282ec2cd05ed416e0e581d9029d416609282fca0af012411450558a8e0822825c16f09b140fe2e6842c902f05842748671099520160f5904a849f19cc40b85cf049e20147b98785207e0a12369c1790d1613622f2c0f9030d0cb6196824d052d177e2f286d30bbd414e38b8394a0a31d343c7504f8e320e52826c0310419412e8148f6f031141263ef877aa08f1c641ca8f5d0a214116056842c901f1e44407504380623dea820d0350a2540fe0de832ca07b0584338903b8866132281cc5cd0bc540de28890358fbe2032819c7b50e9140c62e88286a05f33ac672846b19e540b633884c8a05707640aa500f8a1e3ff63518ffb8fda1f627fad0291fe73c8c0644feb8f361d7a7dec0ab0191011e0fd8f62808b011402381e09f171cb43af4f8183fa3d8a792cf25205107160e287e88e9f031c2f0874f101d3de605680c89ee31c2c277850e9eab117c6ce4f3f8caa028c05a82929e73200c2f047878f0e1f8a79ac0ed0c060b5a78dc00d002e0432315c38b0c550a461c782909a8300cc79c43ad875a3eb23d0c4ff0f4120be1d08f34836b18940da482d89da3ff2415c4a71fe520a60f58f70904f129c7fa481fa01a3faa263c501098d207613a8d408ee31c443b848178e123e2a40ac5391ea92046157900e901714047fd4809870e3ef23f0c3a11ef11f562cc8f808cbb073432e47d387463cfa142c3870509095e100825684ab080412a479383e63c6a288c4ff0a210eee1d183ba87830e8c1e0421783fe085a109c1ff042508560ff8214850f0e1c1434281870e0a021fbc3a507ed0a261c3828885070e1c14142cb84060b2a1d9c3a107650ef61d183bc877f0e8c1df443f874e10fa265c501099510b6282842c898b140426247518f261d423c8c7930f211e1e3c987868efb1e4c3be474f8f261d3a0e2c7e10389036e3f080da8eaf1f843ab47b98fc21ee23c4c7e10fa51d363f0874c80171e24005477f8f121dfa3a3c7890e8d1cf63c4873c8e5b1f5439647458faa1d123dec7d50f79200e40588088f6f202c3db477990161de23e0c8150f811e0e40a87828f8f20543e347ed903e20723e8c81f0fa11efe40f87be8fcf20a43f3473190521cc23e7c8290f9d1f0e41487c28f6b20a43da478590521e123e6c8030f991ebe40887ae8e8720443a14763902e1d8a391c8170e451b9641786e48fd720ac37247e9905a1b923f3c8270dc9147e3f4851e8fcb1f9c28f47638fca147a3b0c7ed0a3d1d7e3f5851e838b1d840e2475b8ebe07123a8c76303891cc63ad81c481b71d4406d400b8e62002a396c72d00151cae395800a8e4f1c9c00547238e46002a3aac1eb09fe14443ec881f0eaa057c0c3881d0ce61a843eb88290f0a0b8c195432987060ca2195c38306550cb61c1832c8993140426444838a06120a243c503090d121628184848913140c244442f8a0a10ba1fac3a507e90fe61d283f887e70e941f9450f89fe143a285c4ff0a15143627f850ca02707dc8094ff987163fe27edc2451fb53e8e2848fa29f8b0e2c7e24fd5875e3f52814c1f51f113dfe3018f7e90330e8c40c4295871e0a52269c50709a50ffe1d683fe85f30e3417c42fd871a0bf217fc38d05fd111e1d78446868b0e2c1a2433f87160cfa19ec38b0679113e1d7844e88930ebc22444978a12125a24ac5090929124e284849285ef0e3417b42fb871a0bea78bc38b1e2d0f1e1d583c6889b0ebc226448f8a12123a248c50909210e6e1c4839a87330e241cc44db8a0e136a26bc50709ad135628384d489b3141c26c5019875640627e6c3af1f99409e2a581569f1b07ec7c647b18a121ec2797c38d1e5d40963ed8753902a1d4a3aec75d0389408e0c881e0a04314ac30c47c98fc21f2280fc225044e0034105501d83f60e7280dc1fd073919a6024866885231c0c14881e0a033014c2b283c6a02f02dc05a801ca02b0e3431a812505f5404e27f87190a1d40466d38e4102fa353a807c2b1056623da806d00d08aa11bc2358dc8a01b4034231845f1b9540366ee84771d71) (ReplayFast.packedGroup 6 0x2e6c89c822f22d20dfc03d827322a2095404d8faf02be01246008b2316660e8c2a8804123021d8c39187d30aee0f0409c81370cee18a421e82c901b617442ed87e8809314cc117838d0712177415480c1156e01241838574984f02046138bcd082a2f8a613c20b01023d34613841518a1309e20a8b9b22723d3459d8bfb16ae2dc4060826b0fea1d148b94bed91ee2cc618088e48fab1cbc1fb4325864a16663b9874522a1082e1058b9a81032e6c89c83b11e9a2e6c61387d5169e2ccc02483b30f2a1e743cb8f450e8e1fc48c785770bba2d545e68405083a2cc45a28b270b320204135809b055a09523eacb9b071a0e3c80f87d517360ec47a68c270fc245a45f6913f18012fb63ea8b9b07623d3461387e10f2e1fc43ce87470e7a45a45f6919122ba2f9a8c8ccb7173545765cd838d071e0e248ae85770afa153c116803b174a01928aecb9b22d2177463a8405083a31845bb8081018209ac04d4bed8faa2e6c1d88f4d184e1f843cb87f10f3a1cf4020855122864604031857702660ab4160915c8fab2e6c1d88f4d184e1f843cc87fd0f3a1cf43ca8f4522d231bc6098cb717da0104100919100c603045c6841d080e32c4641859504da1f5415685b8a3232e6c8c7c38d071e407e117901e9e9b2e6c1c6838f048e3d328c6c5f71f85462e18488bea31317dc29751858a5a099a8bbcbe322e230fa8b2c7a70ebd455e12180250f3a1e5c39e87f100ca0c3c7d9513f8aa200941c683890f3a1e5c39e87f123023ecc5d2c1330c863c4a5abd169187215441178c270af2192462e854b1749089637786fd0082460403182251a7e1982112c133071a0e241129157166f0c3c18f8a4a844b0e3c1c482b5053e4574553420b871a0e3c112800d04152cb65ab854b041e44e401b8b2d22ee0b7459b4b57a272076c37781cd071a1bf41c4866116ae44fc01b814d1e2544fe89c8477165a083c292918505be2cda105c38d071e082c1134cb787160e341c78c3184c2459412f4c27a312314429d8cb10a7a32dc1c5838922ee309c16d913f1861462629885370a6a2e961079175006e0b745d25139848a44e28c3c0d90e4546161c5838d01c20b623bac2ad21fe1dd44045183899a111a8c0c04100c945fe2968618a2fb003400b810aa2f701048bcc13900c945de1c5838d071e0b4c168852b002e08b28bac38b071a31748aa8c20a2e701ec04d4049a2d20e341c7854f0aa208b40248b408f9300942a880410746080c2c983b30f2a1e743cb87250ec61cf43e4517187160e3c2d5808f04cd1f263f887d3078217c42f785ed00ca15dc2bc85cd22561c3c3e487e8a2df16543b149039206226c2518908a2db14d43238fc08e4f3cf4393516b911e0c2c4495169871a0e3c8b3c56500a608b28b2c52922c7005411650a9a152061a8b0c14100c90eee2a883baa2bf01f404e515d871a0e3c1c48a93061e254230bc5f70c2d456e1c5838d01da180c16c51598ffa16f23becaf9061e2ada372c77d0dc945261c5838f2291455e1c6838920f729c41848a56979b0e2c1c7907a979701cc7894b9b979a2f2c5cd4bdb8a663d3a5e5c38b071a0b741748bdb179645562fc82d2a2a7151c7cb4bcda1222f6c1c6838b21ea2f2c5e6915307160e241bb5153a1220e341c590f5179600dc37b86ef0712083c2a3915303461b0c1bc515397b62f361708bcca2a301ec04e514f8d1a187a192c3250b2a3eba8a6c79b0765452e35d861aa293021c12f51478aa2451602083c0a28715447d9514181c6042a89fc6bd06f144f62fb8fd4a27700c4106c54b041944e61c6838f0092089287fc5cf21fd44ae252912aa26f0e0c33987e68bfb18042fe50958166425289ac4e10ce21c2c0f5908106d6439a87bc1f5015a43dc289513383fa0e62898c1790d16135a874c70b21d10cae0af8673065544be38584e10a213c1e3758f070531429e0fa90a6a25b0db41ad8a60a25704643128486a2533fec3534b13895a128c5894f5b810e3d6a893c64d0c963bf281cc571207144962d986a6a24704c424b512189c2249a073c0eb01ce07827dcc1ad1f7205ac132511f871605b40f0511d82da0d0a88dc16f07f613624c4c99509c2262288cc4eb09523f82850cf09214101c6038820e876f0edc1075117833202f2862d0c5076544562d08262a13f0dcc84f504f83ee413a889c30111cd44462fc861ca21f05842738f90a137079c38a84ed2135443605681e72102442e79180c6a21302dc1118298805b00b405151078a8a1862882c03f042d440e2d48264a20303dc0f28186a1ff0ab42f050fd8de2352c17d50fb82520bda87cc29304b63c7a166c2cd202d43de21687b78f6e1f72875c4eb03e243aa87ac0e105a143ce0988494a1e3049c24a50ef89d63ce2876c2bf05722812875c4a921d3143c873cffb0d41439680b8298a1c70ff40bb84d88f771d443dd5033a0660322870cf630dd21bac8694ffd8b9e08444044f398b660ae438590291ffa1f7436c8f38a1bf0ab452350dd8066028a3aac4ef0ea9436e1c187850e620cac08890d9858a0bea86bc1610991434610c829505261be486850d580e63daa844c42f085a154484483f8a1a7086414c90d183b20bf2867c163065543361d990cb81361d1c3ce50c98f3a0eca832c257007e1cb43b940f581ea4192863c7af0e5543162bc90c38fe2))) (q (q (ReplayFast.packedGroup 6 0x117c62a4bef8a0e13ea192ccb5192e1bd40eb8c3306863cec64b8bef04e601ec2ca850709f610240bd810118aa00a404e83250e8e30a440082d704b217e465c4f3b8dea1bb484886c4992f141c5e2c08f0b560ffa587c0e1081f17e416b440b8816103c586cc5508b232a2585c46118aa102422e8ca893c71afc27d49e18d1a13ea4c1c0150145247e48f8983190d247e201891e930722544f08c9313c631544c18b91123e2c2c20c8cb4961701f4014853b0b260ecc3ca879f08660fe24f1c413123d260e4f08c930a0e247c4c1868d09f610840d08c5508c22efa4f0cfcd0a1230fc5df85f71972112c4c5c2e31851262661f8c929307260c5df891f1906104c62a4983912a141c61f8c93130610cc4c54983923e13e408449818a963e5a4bfd0910d8525de070810a923f247c4bf8cb905d225dc5df497f8dda1bec48f8661197232a4283897f1312182c37681cf062a3d8c4ba497f931e182c4c6491f9952247c4c0854b12fd26062838bc50a963e5c5c8817f1305247e6548981123d260e0848bbe923f141c2a58f97172204245df817f1242137c48f49818dea1bb40e781d7130206b48a986c8930322541ba89810c2a25fe848897e9303077428486fb09723c4c64f82fb05fa112c80c8c93090231ca4bfc1cf03ae3e5c0d448ff8a12278c04c88fe92ef1bd4376860517da1b0a44ac5090a0e2254654897712fe2c2c4c08c3f192612f422c8c87080231524c0c1dd039e2efc0a88fd908e60f8462a497f99521bd437685090a0e13ac26f84ed161e27844bf8417083a31543648c83033e2efa4bfc5091952137c28384ed13c213ac58781cf03ae06a40d68c3f06ea324c5708451062a327c25b8b0c92ef1424283897f09be260244ac4dd082631546418bbf187e324c2298c9f192e106c5c88509130225dc4c185cd07ce22545a980c118dd325e2098c5519062efc61f8c9308be32e42838403083610646438b91196a164c014853b192e13ec34686bf186609ec4174cb1896e186a650cc610a21325e0818d3e961f142428384df161d320e23b8461197231d660a8c9298df1c548148c61a06a178a62ec7430e5530063ce873d18024602625c22f204d309e6258c2716b9312e6258545211931468a687f4989730fc5c2845f173130fe2848507181530e60708fa8984f11dc2308b99170a30562fb8fcc9817038c2244c038a8e4132600c7970fe21e7439e87950e4a15445aa80410aee018c2e682b903da42925afcb7b20322d7a5f6c54721192f9e38586a697bf1a2c0bc8342978b247c8908920974b430c2bb4b9b8c9a08e42bc4b9384823cea5c6c04304292dde33f84d281af01f404d4079874e035c03c872296c305bc26d4b5980fa01043914b5780fa0fda5aac55100820efa1fbc59307ed2d3e2ca82731f5d2d1634086c49683154c8824b3b8aa215e2596c63f224513362668fd4964f151430f4903a2922f8a09dc13b00c9101e39d84068fa716542de47338a4645fa314c7330f3915d68ad84230b6e18a42ba8bc508c2325a314c38b071a0b4c29284230c523e5c5ac462987160e34169852508ee3e5c5b845b787160e348aa4061807e04e40304575858a45d2211c38b071a43d2203c03f00c9089603e84bd07f1082e00c82d8810301f41fb40499e9a2e6c024820b01022e3489c8021169d02065cd91390092082c1128081173645a4203802116ee15441218b650c521fcc3fe8be70b2a164c5b04407973601241058225164e45a45a083b101022ccc8c785dd0fa61fcc3fe8be70b262d12105c049041600947a68b2d1735082e2ba8407173645a4211820b082e30e2211c417187d082e04085930aa2082c024801f082e106c59d8c4b17f614cc12085dd0aee1fcc3fe85b70d2a34fc62e420ba2722e6a040c049173644e4040820b082a0896112802500422dc2112cb3b00522c9a105cb9300422d52040c41717363d3404080251659020620e8c5680933d345cd91690102082c1178049120644e401a8423082e2cec61c8c5116ae1fd439d822488472fec2118c14920701240408903082e2fea481c049041602042ba89030b2a164c20b917692072e6c7a685330bba240c5d285b90ff61fc420b8b56974b0e3c1c48b7d853e0ad455245759e9a105c6284049841608bc0408f4d173645a46139139009231446378b4f182632c45c68041018209e42008c8300fa026c3a0873700c501265cd9139045e15d402485950b262d845be8bdf22e2300a5bec5dd16892d865b0917116f92d165cd91391206030459d84011689240e1c6838917d915d65cd916918ae305463a8b551726154402080c100c61cd439283c108fe3d340ed86ef039a1bf41ec81550cce3284326890286ff0c2c4724049973644e4117804906fe1fd439d8745174a2f9c5fd8b33008201940a0857497cf14cc5cd85dd0b7209b413c8cb716c12e965cd913922d22d04600919116ee030413c917317cd0dfe2998b9b045e3d348b48b5706fe1f4c6008b238bba09e42dc47d38aa218a629985770af21774326857587b2302a024c533173644e41179169071a0e243ff87fb0e761d143f8837f009215d46008b330aa246045d285788aeb14cc2ee827901b62e6c8b48b4117ce03048b8809b00fa31821bfc53316ca2ddc2ee80db8aa215da024c2010ff61fc43ff87450e761fe43928f450a66) (ReplayFast.packedGroup 6 0x221464b82b51702164c4328762883f30fc21a8b848813309c20f8b7480770804299916e800b1bd43768005007625fc01d80050006102484886990dda073c5cc8cbb195e1a6c61b819f1ec60df234cc6ed039e3d8c47f86950d322e5c4178c3491ff2e2c6568697185e20be0cf837c8bd30384828908c8a3f0b541a24409807600143768037064a1bec2838d3f0cc2102428f8c1b0c922c7c26f8b1a8a3f073c3768f630a3e177465d864915220adc57e451f8812141c58c84df163910266568c11195e17743248b2080772eec0028bc300762f1c34a86f50dda1b0c5e183250dda073c5d185dd151e243415a8f6315f500ee001898116b900160018bed22a62d72001c003080a000c192803b000a147c64b8b9f0a6610245d480290bd1147e00280031776147c5e38471105d147e192803b000a000c64b8b9f1776147c417c4011751147e2a5859504e62eb429980290a3e20bc2f3914e800b00ec0018403000917a61d9859504e601ec0148904800f430c7d94005905a325c0028beb17ca30fc22c8be8800b09cc100882d064a14cc64b8c3f0bd2262c47f8c45074e001c3fc800517fd23fe192882d187e17a447f909108b232624c5c3250aa615448488bee8a3f00a41d0859504e6080428f8f510e8613c48a848ffa12232ba2f4c5e908e22efa2f4c59504e608042998c451896313c1d386950bd23d42395c0211f8100ee1928bc3007614d4395403b800600ec014840118b500ee1928003178600ec1d98c5b105b1534846403b880200ea21cc22f1f2500ee3cb87f1178600ec62d84390af2192439547458032043221ccc3f192a08bc813845f197500ee28485530aa220b2003c5951e8a1d8c5a785f10bd20c8c6118b0f18bd001662d8be50b2a3d3a001c98b164600ec20c8325005230fc3a2800308263112001c4130a6600a40038003000a310c5ff8c4b0b2609e47a787f90f3e1d8c21c83f8910b142428388fe8e8b104c62d403b964600ec3a28885006e30fc64a820f0a9a117c62d488597da2c8a3a2cb2300762fb4395d091197513f629b80c1219900ee591898b064a13f461f89c90e5600ec2ee909118351cae2c9807d0a663264604902704f23d3c3ff874501ae0274060817b168e01cc084403b806e00ec69f8c1a8077164c03e83a50a66141c13c8f4f0ff21ffc3fe879f0e8a0fe406b809d018205ec27d868d0a661424219843b087222143958f510076153c2a985511f062fbc5a18bd1048a409a4e4cc3f0dda14240e7850718fa301464585dd0f920e7461683931fd913f64c58b23187e13f44e48c7d0826117c62149c9864a14cc61f89c90826164c03e83a5064a14cc28483b3188a312c5ff85e90bba3d3c3fc879f0ec60fe421988849393164c03e89058a0e1e743cc8747120913f63028b2313161bfc0ef827904f609cc6028bf717c200dc0d1810d041e081c00c85230a9a08bc1318299048a086427e49058ffa02742de817b13c124062a9803f0476085247fc90508662402416cc7920322f623e4c1a30a0e278a27ec6ed0df619842c9807d064a14cc4c58b23187e13740ee81cf02120434099815501c212641e787c9164a0fe426084bf0a1213f421989e711fe1c44416850b13ca27243eb85d9070a189c3f34b258f661e7c39e8795076630f48c08b3e8f9314cc27e8b25188a31945a387c918492ebe2d082649647262c5d78413175200a4192853707661e643fe84191786164c5918ba297af1e547969157042d262e4c58bd7177631d65e38c5598aa11c45d44bad8a12154c2a88b9d20322eb262acbc707b2119c5db4bd793162f5c62a83d9187e31d42288467193131d6652845b191931565eb898b18aa30fc63a8471193131d65eb898b08b231523ddc7bb085931ce007826498d302b40fa90710191315661f8c5f08b63112625c5090aa61544619cbcf203230f2614d01907d92f562848bd5203231a25f7c50917ba406463d4bd7931632bc61f8c9101262f5c21383d908aa32725ebcbd7082a313a5ebcc3f177f117c6484b918a12154c2a88b5397ae4064636498ba122262a586c029013a1d1c8644b0b8b4217124c5cc1517762ecc4c4c45908a22ea41ec8bb6923f038416b48958a961046018820e864b225464f832518aa104c2084895864a0f6462a44119952104460a845119250c962088c1519260c9409984591952320c5df80370216042407081a318520b6c61944119312315465c8411177e11bc4c54411997230fc5858c92881b068c08443cd8a460992192c40d079a315429d8325190e164c48f8895190610445df8cb9187e324c2198453193e052c5a980250fc2312c3ca879d0f3e1cf41fc800900c9262665c841188ee117c4c48bbe879b104464983cd19722c2e22a898b87b2327a208c5070a120f3465c8c3f177e0ea44c543cd98ea247c1e68c9f07c242447ec43cd923e22540ee81cf0932120463983cd2122053a206ccb5081a1064654841518aa305422c8c92881b32d42068ca917da32e42088bbe93173dfc4c5441188ee107c62a440d997210442068bbe882332e461f845b1925103623b8c55076f15341db43258a12141c1928c93081a0ffc00c8448881b0c94649852d1f990c961928b91081a1044586432596162efc1928ca92122116c65c440b8a7620ba192c91f16162efc205832503462fbc35f8cb90812)) (q (ReplayFast.packedGroup 6 0xaac4614e8594760b0445e4c79996a29ca34bc2bf0ae2233a1a7c34f18f21a5c13b86eb07361bcc37c854b0a861b143308eb11e763c947424f3b87360adc15c85b311f51a5e1a7869718f138960988ca584320bf234bc6eb07361bcc37c854b0a861b1433086970d3727c453746978a961be437585430cc20e6c6528697072629ca34bc6eb0a961be42a18661194a0e6c34d86971df20e4c5388f3b1e9e347c18d8307048a250482c8a4a994b0e6c6528a73062a2a42652c54b0a863ac42a685250b5e38941608ca49c4b3ac434a8eab083635942018ea100fa3a640148e2501ae1cfc3cf83f90976117c7ea8ea49fb30afc4504fd18e861da27d9c0251f653f3e15a82b1143d3f367e688c3057a22aa7e6c2bf058227ea7d9c0631f073df43f04f7f9fe2144a7a7c41b1b0603044614f4d940e0afc4684f3b94de27ec15f88c29c4b3ac474c84771b8131e61a78c790a96150c1738efc994b18245384c798a863aba1a7c54b069e329437986eb0d8a159c37c86eb0cc209b413b82790bba0e6c63c82051c4a3c9615a831512153c1e2be87f50f362fa2712c5270a462be4742831b060e35a47128971156e021c592905f025a428a742cafb0c162be263cc5670df21bac330826d04ee17741cd823f143e28c4185831f0c92284c49a8e25024a31e417e4ca58a96329265dc8cd19730aa45224ca58bba1bac1cd8a6f0ace1be4645c66113e30c54546434f8a960d3c37586f30d8a0e6c64589f1056e0ae41b488fa9917159c37c86eb0cc20e6c29385250de63acc324823f1916081416f82e91d0a370c070891f05aa04b400e81750686096c64acc9515f20a745584c95856e0a845534c8b94620adc510434f8ace1be4375854b0cc21bcc362839b191632541a78c97194a2f446548361196b0b044684ca98ace29cc53891270c160f9c77b4ca58de632941b082ab06be29244da828d2239329629185210de629cc1b589a7223a327e14685d6992f325c1b0834914c9325e52d835514e532567598649151a29c415583130602291c4a68a571927086482c4c8b8ace1be4375854b0cc20e6c645823f072627ea645ceb30c9208fc5024c878c22183c5484c8381ca0b5220fc025007e240420f806293e30da41b3835d13e2407457d4c7d80522e965d283b2869f1bcc375854b0d8a0d3a314c629076531ee2a9857698f3148c2908c7898cb00dc10344fd80fa13f215dc2bb14dd0d3e547834f06c20dac5378f1713610d3e5478a6118ca0d3c80e8a6e98f30a34114801504c531964d8912d151d13f601484fc98b714dc8624c4b8572423a030c23700c1310e01483b28eeb173c3ba4c3d809e428261bc709224930d638590ea849f0d64127482583e620920dac4a103691d561aa8754972f155c5cb4b4383ea2d0a3e1c4a10f8530ce29d86cc985f02dc7834c2d86da41a2613c1f520c12e46273903c898f139c263477189fe1dc2096c12d17212d0611d8b4086570d6c1954c2589ea446a602c1e921052ffe0f5908097df0de45f5c37d02da0d125f4c5370fc12f962ee8a0297b300dc0d1810c97ab02f40864bd38c7e43ca2acc5570ab21c0a5e8c54304952f3e0438083052d2f0e28887b7085d2efe0b784d6973f1a0c5cf4bad83a207240d44b9f82de110427a84d69733168c1ff4b978b3614fc2974b93809a07825c8c21f05f92e0623884771bdd2dee2a98214849309248214b758bfa0b5a5b7c4a909da379a5b1c0ff01fa246a5afc43309ce377a5a1c2ad0156442c8144b3f8b661c242f04b2b815a17342174b25810e0992591c6eb0de61b0a58ec71b0cbd2c6e38f8f809633173463749e783d6061a0c4c1eb031123fe15b82c111951f0e38881f10f8644aa442c2bf019118662fc86188d33159c2108004886b152c30e4421876e159c58c842101e2077428486fb0a0e10d45e78c5f188a11bc1d78f7f08923f3462482fb002e14ac47f8698886b03c40ee85090df6141c23b846d1fca2f7465283af1efe3f3434c82fb0a562212210cb19076e10d460a8c4517a614dc015846d191a108407889e7168d2c661db843508c211742318457179e317c6278c4908422c64299841918b52c6659f802301e2279e7ec8fd1048604e43218fc093cb11d42348ca4939311a422e8c8c920b008c8bd46998dda142437d8fd90d3110d62b38005086a24144e44435800a10d41ec8bd493c70dcc36349c98a1230ca4c5c0e1021910d62378457086925fe078800491ff09141154421848a44ea1e5c421079520be7c983ec8797159c00285510aa6262c5f78bd50796312c60a846111fd0f2e2a885530796262c5f7882f12fd262e2b382e9000925fe2b38004920b11dc230843597de305447f44218aa2154c21a8bef182a108447f8453189510d62b3846f000910862a885530ace305447f845708a2000c5c88421086923fe2848bd320323192442c2451f9d20be2a88c1518ca11841ec8c4a8d33198425c44358a122d7a20fcf2d0e6900ee0438262800b00ec20d8004807700140018b5d03ba1bec01d82fd083e1f247888b6f05b62daa20fcb99187e2e1422f841316e910260fa8f248077142480c8b7b08122e5c19286ed039e1bec7b18b69047e177401d8245204e19845cc8649146100ee5b485dd0aa214cc61f8b85074e14242838b2b00822e4c3f787250782107c01d8b631fda) (ReplayFast.packedGroup 6 0xa8415c88dc9a3f347c8c7c2a10572234a5c6cb8d05720ab45214b8d91b20a8446547a78f4e2e328bdc70b09d6143a8bbc899056a25c28bac433090d2b0e18f8309158545c65be8e84a2df04ac226516989b2134c0b98fc2a2bb239415a8ab699731c542894c798e2a142a157cb7d1d0a2334151ccb914dd06ce0d982af18f229bc1518a448253151c094515786ce275a8aac69701b505c60bc81710899453e09882fca27f299c16088c4a1f31bcc37583730d9141ce18288e081873c8c0614b8d8aaa2e32800ca4b058222fa7ecd07320c10cc6074833083670abc63c8a028317062c0d9818c9f9b181461a4c3782be03fc80048db8346109a3aac4ef17fe3fec61b458989de2ffc7b7818c854f0a9c1598fd8854f227c15c8996854b0a6c1538a03119a0a9452242bb90223f3450182bb119906763858754825306742c490f902521bac7b181c91f021be42a58543048a19841a7c2fd059b44e415c90ec825306741a7858921f2150c37c86eb0a961984122803116fa236c59885270a4a1be432e82fd059a04a417c5125856e0ae447c50f99e8216260ce86eb0b123d8c0fe91250a862f4437586f90a96198489f90ed043243e28a6cab1053e242a89fc2b9054244e410c88dd0636223289cd13906360c1c447513991ce0c1444d51258a8644942c4512d91720ae451851258dd63d8c0fe86f90a961984891d123224a0ac4895c935063628c2892c8b712160c8444c512385720acc45c831b11111626408858917a21bac37c854b0cc22df410c8b31a246449415a8b30a24b2be41838ab6a2470adc890c2b92237238418388f8a1f3432487c829f0636242a87cc31b156143ce45180f7111943b6876831b060e2582876cac3060a26425becb7d056e0ae415088d6a1d70c6c4a84195810a0652866cb2506de19527e7c90b056a2be2459c935095228aa14dc29b05720a8415988ac90233f3c40882b7057222ca504c4f30d850abe15782b705420acc5044f7d92e612a457a4a0d82f20d12157c2af143e0a745064e8f9efa01a2480c0b51d1d1ca62a989010e5215da645cdf704f234d246dc1d319160a4a14dd0cd116e0a6c46d50cd853e0ac450650c991320a7c4ab433186620b5a166c2cd03b243e2166c7010dfe1be40f082cd05fd2df65be88f7053a236a157c2af05362a927e7cfcf102222da862c1612001430e6e78b811be9429638881f1095a144a4c1c00d130504a609482d6a1473f9418d8f4c9e4b3c9452b830114e1428618d83151281423e18989faa10725242508944a1030c141898a4aa0e712b42528a7aa0c3253454484a314fd414639d8772832b065405142a7a0a20a9c15f88bc8f4f1dac3d38818a0a322ac15689f49e9b222c156893a9a3f28dc15688be994b0c2c49e4c8b866a02348394c83866a09920cec6eb0df2152c2a1819d190619847b18a8d03fa3fc2641c19d19150b8e6c180c11a3d06760ce85430a960d3c29286eb0df219847a68f63039207f41718c830636222c156893b060e329449e4c839fca25341828ca514ad0b8e1038f991a3a004401b803105c6320c826c319115540f644582bf12513d3e1898a709e9b150c2a586f90dd6198479f8f4d06363c9482c8cf69e9b3a1437c86eb0cc23cfc7e682191e4b0c1c18a8a4a9d1f021c1494cf792820b0444542e39a3e334c30582e31e9a33dc6abc37105ad320e15f80c11b06320c30582d706e2281a68ed0ed119d320e6c18d3105c6355a63ccc7905560af44fa4c7993f60a9c51d419d833a150c2a586eb0df217743308c82833b150c2a5834f0dd61be40ce866118f2320e81e8a8c98f3150c2a58efd0df21bac3309051040a149463c8d811e4a3d8c7c081c919060bf4122904d1a3a030418d888a99070b7c1748e8f0c4237ca63cc6f90dd6198477e8c791f023d3c6414c799dfa31e479f5051840e00dc641c2e91be531e637986eb0c16320c63c419d833a4142645ca6f0a96150c37c86eb191541462a1854b0df21bac3309043951a1bac81ed03d062a29ba81ecf811fe30c6c4a546979f7e018a0cec34f0a86152c37c86eb0cc21a5c7f88f631f0207240ce824505fa1534893903c8a9b410c4a644fd8aa6316a0cec6eb0a9a152c2a1819d0d2e3fc47c086f90cc22f44828904d080613f2828c54d0a96150c0ce869717a23fc43758f6303f6071c29285230a422c8c1bd90510bad13f632484fca0a31bcc10c828d068a109c16a81b1003244c45cc504d9fca253410c9043860a295a7f8c54b0a861be437586611e7e449c7f8903d87ce407e3248ef69fe3152c2a186f90dd6198479f819d0c92361469080c11dc30c5446144fd9da6361469084fd1dc13cfe5388ca98582233a34bc6f90dd6198434b8a051f9a3d8c0fe851f863624a20cec5430a961be437586610a46148401a8f990a3e09146548f630396067432a82930bad32a637986eb1d0a32a436181a51e7d32a665482c1062a233a28fc6eb0a963e6401a85250a4614845e8851f1ec6071c0ce80a300323fc416a82190bad3fc601a86550a961bcc375834506f6320e20d86c28a3f1bcc3758e8504320a3464186c3034a028c1bb8019010a147a641c28d0de61bfc37586f906f20df40b6819d19060a427f2d0df119d3d3e0cf81051e7700640514f259e4a0b0430788ce9e4b183c5384c8399060d12742ce85055a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c7c08b7d0df2324c57c830722b916260f585889fcb12cc7b4486b8c4a21aa7e7c22d001a083a712c0ff12410416071810495e736543248d9686b319cc1ac8c348d3701c4579869b053e0a8444c469b8d362bcc038888d0572255a14ec29d053e0ad44a84af395e61a6c18d919c9c473d8c0e482fa95e71a6c18d8fe48f0f2bcc15a8906865307ac0af8cb90f0e0ca2486c0350ca91c067118d3c8cbb0a3432e469b80e21a6c3808fcf232e22a687082cc8e031c0434d80710636226415882b5126a43844b8469b80e20acc15c869b224a44b4870913890d30c3c470469b8d361c0616680708d3701c415c82b7063640f48708892854f0a9c45442a3a336465a0c6c90d05660ae445d40718d3601c40c68b1b098206ca0c6c18d12961a6c03881290dd60a9446682a3073e071c0e481fb07361c041828a548e031c0437986ff0dd61be417e82fb0ac6252c4d880f910d21bcc37586f90b1638943308a7d089617e4297861f0212168c35f8b5f23893e8e2598fa29a3f07d4289469b9a3e06343758f810d35410e295852d0bad40961bb86c8a0030d7c1a489a49e9b28e41a48a3a9a3f063468f8a8c9e7f13c48d94d1f831a3fc259bd1cb129a12a45444a4f82be0d4c7c84a4d8b36171247fc3cf0f6121ae89b867306b6206c350485f855626820c6c0710dd645c47c08f4d0df2217c1cf81e3039207ec1cd8b8d068e1c5425488ff09da03e47f787db0fb21d4c7b689e7031a057c43581bb0286030446083051a3e0b3c17d486b80e245c43758f811e9a21ac1828d1e91ff268415688a090d704a40389171054a217c1cf81c90df20bec375839b0b16198430f8d5710c70044107485f80e21bac8b88f81214515364d88365151d01c68e1807120861534260894a8a9b04a48e1807120862a1c4348fb10dd61be42c5854d151e184c330454d80e21c2c2a6831314dd215627680f90a1a40940a144c386d6269a25ecdeb0bba37a202ac21b00a91106189894880e301c425e88ff14d901c625e91c300e2130c22044c18dd61be4260483b860224f23e1c2190495130e37586f919ee13062c591c0888301c425e844123861be479f913f19ee324c80084c1094229a416088c68983189c18583850e2a13fc37985c7118629a40fa80ad21ee047c65c83ef0fb61f5c3e387e70e62121c0ac84c30862136c5354441897a01c438a91c30ba6175409485c70df23cfc89f8cf70f8612cc64990f11f4640041dc84410616230c53581f5015a137c5e14071897a1304038908090630c1452547c390620b0442f852e875f0ebc1d5848e80e3470c09482190b1601c412545e5966e41ea260c4bd1e7e04cc85044bd8dd6470c2e985d502521be425e839f038e07ec1cd84c110c6162c8c886670c260dec7d083e7051a092a260d1c3073e07ec0e386eb1f02174c2ea81290de6171c37c87150a9a250c41d888b1226162c8c886670c0a184c2fb8499129e43dc89a83ef098115368e186eb0df2153424c886a8a9b470c87086eb07360d1c1cf81fb038e078c2e985d50252144c3ec8f6d060a1bcc2e38855149a22fc4d1858b0a5e43dc8c883ef0bee136c8878a50897b470c87086eb1f0243142a691c321c21bac7c085c709fe1c5425e8a7f129a29e48308a57023207c41c2862d0a261f6c3eb87c70fce121c21888cf09fe1bcc2e380ad21ee1cc41f784c302b2136c54244bd8e2a15348e190e10dd63e0425e84ff0de6171c4a1893d111625141c2811f0c4e07d405684a10a2643dc3ed87d707de1f1c3f38731090e130c0ac84310983136c4a344bd8e2a15348e190e10dd63e047ec839b1ec6071c0fd830f068e07c428987d91eda1bcc2e38a4d149e22fc4d187c321ee10c41f784db14a212f426085e4a1c343848c9c2190cb915368e1854d1c4b1bac37c84b110d7162c333454d90d61be48e18e250dd63e042a6486b8c86470c37c8e250dd63e04862886b23861be471286eb1f021c3c8e5919f1286222c8c991c6a33f1c3c0f885130fae1ed418788bf16562932435d1c30df238943758f8110d643168cf894890d7470c094886b07721bac7c091cb0e1e1be48e18e250dd63e041cd8f63068e078c0e481fb0a26125c3ec84411eda4314489910f128d431618789a314a203e4862486b8df238943758f810ba617548e7886a907720ec297486b90d614ba431c8630a5d473e7d8883b061e21528e6c0fd01fe244a097c12f0929472e25584a7129147262fb861ca38f32e463c8fef03e213ac4898f8d129d471626d8a82906320c429751c38252082268ecd1d1519470625b8666a37f05bc0d451bd824a417c0a680e117b146ee05c81e0a37307ac45251b789e613628dac61101fe11ea0c4c1890a1945be24a916f091d46ce35087598eb2061a14ec88d053a224a8d8c0f9031546be0b784f509b1412e27b904a98bb317404e51ad81ee16228d5c7110a2546a63ed87c108f5469e7b7850ca17f04c417f458986d616225f3d0bf17cd4696388860b225140f681e82b3057222228d1c11f090d46861b391a0a25313bc5ff836b225146863058754915322a44cd490d94660ac4486519f95120c3c5294fff9ffe14428ced14d151922a64d882b11151466e68e82b3225946663888a3083133dbc0c4519794620ac4485519591520a7c4e051938f6e2caa8c8c6eb0df219827f2cfe511bb) (ReplayFast.packedGroup 6 0x1cc0a949038182026a105cbbb18ae2fec105827904da240c5b8420b97f6082c1c783891d0a32ea105c04907160e341c783891476292c5c582f104c2097c610852d04152eee5fd838b071e0e245dd8bcd17c62e2c1348f4c977730ac1c581cd03aa0e245f6837906ee454c8f64b8b809209fc5f141ef872232920c1c1ef03e6225a0c0c1831a4a06046a24b4d969a00145c58c4f246611846088cae96a701ec3914b4d9716313c5a6853d195e3054648845318d92d361248b4d004a1f843ce873d04922d342a18209211a2eec5a9822f22f132762a1908c98db0f9464e4c11982a32425c5cb8b07b60c925c5cb8b07ba2d325c5cb8b079231b25c5c4171716159c0028027082a32b4608915581824552919c47708be2eec61f8c90a197432c3f04b538a1200fc0208b52a46312048a34be78e162f9a917c4ef03d643a286bc4e721ad48b60e48f628f8b18cc24746d18da21b3c219848709921f443e2522b871e1754381522989e6186a871c4f321c505ce0bb8172a44f25e4258921ea44b049c911c1f9029d48860bc906708961a2c1a0417382e6007290fc30f1609419e0bc9066a43b1a0c343852ea43700d4051521988e2326a90bcf3d0775485601483f50f560eca909cb7916520f545c343f58a0a14041fa43f38a0a14042c983f28777141428183ba87eb01f41fa416380820ef203fcf4500fe095c0b18722a42319342be520f8e3a0e6a906c59307f1482e010806297af154c01f8bd6a41309242a1908d02a5481e2e684ed194142be25a8068891332e48578488a40b13bc1b28c26a4070e3431a87029e0b3c1411652018c761252881c337220517ee2ff85fb0e0547fe7a480da8be717d42f98702a3fb152c30f51fb8d020d128fcc67109ca1a72873c70b09d6184433990e70a1540c60599030a3ef18c4317852ea3eb17342f051f381ae1db45ab51ef8afe47ba8b7c67f0cf61bc42588b1d0c2a45bc1e18f66a3e31c5468f51ef8b0a3d9a36fc70f1a3e1f6c3ee88131006193c36f85e2a3db1b040d440698c661252033c0690002019a8f5ce771cf2119472b51e98ac21c0a801c60f23d13e7e7cf81a89dd711642388eea82d7040c080838f202e07840b590789fc73f8c80190c2a3d3184451a405580d601528f3c1f307291b9628283870ba21b9414351e5824a05328eccec908ba3af28bfc54522fe1712485c5f7088d0ad648582b515193f8e7f18ed0a36729c48928af8a27f47648d9913ea06f40dc7288e7908ee369a8f1c4731c9914a629085290b8947867288e6b08c2369a8eec59d0b89465e3dc877a8d331a64192515580821774299824122a9328638a81eb1941060e0bf81831b35453e1d591dca1071c543858afa93a713b426f89d280c3008c0304c438a76310a61ec0e51879093e150824e836b137c0da43578b4a0d5a835c711232d41862e8906aa09719fc8254fad8c7e453a612c68718491eee28287ba87530ea47d64fd9a0c23f6484151dd8aba14ba83ad0750c96193473e51d9a27e11ac2368daca147126c2548944a0a7207c806846d08a637927f1ceeb08c237d27aad0a31eaa3f8a81bd0371b5a11c46ce503788ea11cc72b42278abe089a64fc715206e17821abc55f193d0d2e1a58356901f414c40791d8a3af115c2348ee89bbf11bc23384551bbd344623884591a21107e11d841e999b475c6658ccd08be335a8ebd1d708ee118468851d79a16118c68251b39cee11dc6d2513f9cae393c2378d9ca1473f8c23184771c9940d638a8ca09dff0a3481a4e8f9e3a055270ec7e1004a3a3a301c60323650d5e1ab89d49c2f385c1398e4484df09bc77f8e1c8893475c22445e58bca25020c4c1eb03110d5e564835714d932962f28ca512993df67be84ab23b9112689f90a281cf039c22451df9bbe117c6e649e782c2138c4f351dd894e25ba8ecc7170bc13d567aa8da2a0eb39cc3248e76a09f1c5483a4b6f81f22dba7aec1f70e32144c7ae904e869747644e6834b135d476e4079052a3b30d8c1a68a5e87530eac1d483eca3af44fc0f781e912411d66339815f0eb14756338816109d213223acc7590d45474e039824aa3a307440ec80911e39473e33991cb8c12129c27590e89ff73fec7da51c79e6a2cb288dc043042d239e88d88e6a32f1c4c8cb4ad386d62b4a8e2c30715752b1e3388ac6a38713844e9519d8fda1a7288dd11b05824672061c0c30a2146ce076844ca337466c47c831b1125466e189831511352a5e1808a96a23746cc55b5113a2360c54889468f8fce1a3c327516b855a26e2473c8e123362392434c8e722d60c7c43448e791f2226c18488e6a3670ab4549519f8e162f0a8cec2a91529466e15588d29f9304246f64f03a3363c0c57c82a915613c0e7818fc8a337466c48548e38c4a238a8cdcf0311f106260af8188a32f1c1c57b517186860b5a566c3531599457612282fc9587258418589708efb2b0c3be4e0b808200fc705513f83ee07ac0f8891aa26b006416b512d9f56092a1d7c9db09c62bc2097c3af025d44862a98e0aa14725bc0f289d4a10314ec7d9507b86be0d844e24f9b8bf23e6a81ec085010607821bfc37f238540d62d28262992702340f04c79a06a31e234dc4b321e10dfe03886eb0d363e045be86f9192640f415a82b706fe242a81ec0710dd61a6c7c08b7d0df2324c89080710dd6)) (q (ReplayFast.packedGroup 6 0x242c63a4ba989ba075c0e7897f03522ea423a8473082e317a5d4c005178e11c41ef8ba8a0af0aac407497fa11a150c4bf455b894e3fba114c6352066199c2ad90570452054c7868f1a9043184427886a08f13208c3c488210f8e4a428d1c62d23454ade2e085c323a112ae25584a7095224da255c933095628b2788d11101c23c44819810a9e93451c1218f48a56b19fc50452b38e7e4542274c16109d14ac60fa80c68d071c542f144458d0611145df50a38a82187a5c9d0a31292127c53d405180a22e4a957c5850afe14ba1a0c1790d1644c42258340a55b0adc407408f811e16ac131529f83f23f740d352538422158c2ad8698a2cb07d48e54ff58d7e17dc0b88fc48f7b07d47fa43bfa2ca0efa2bec7bd0ffd15ee33884e10fce1f5c94b45158afa14542bd413b804604ea8f4c55d23d148761b48fb48027004c929501f8026407a872c01321c92f8e0098be2a3ef004c90e4173802605ca5c5c013171505a60098168a3df004c8f7516f802645ba8e8c01323ed05ae009816a9d1f004c747514d802647425cbc013172d41e600990789eb7004c7ad4fb180263ec2860c01321813e160098f849ecf004c7b34f1f80263c7a78ec0131e390076009801c8a5f004c29748dd91ba4532941c61109d61a8242ac4a910a949ae0f5929e9d77119c75d4bd78b9e4a0a2ffc1fd24d502de11b8bd680ab02dc02a44cf8bfe133a8dbc67f236d060e0fb8182a1071c6484150178026405a3acc35b0eb13ffe0f58ffe818707d4061485583ca21528d6c1e5235944a638591288eab0db43aa51d788de475a955cf73101113a62749100a217442c28850af824e42ba954c2930dd6072c7b15271894e45ea829d1fb06ed1a9e2779046839b07cc0e642f785f20bdc374922c8d3f1c242d9869e8d4b1a9c36786a4a01b194c32c8702903f403440f905324e13aee23584551d754046233846508a23afa58bc4e709e213b458b418183024042953c1eb03d2079c47a52a5827204f467552a387ce4a72950d0fd09a54a2e316928aa53f13b4527529d8b16092a837c79320de202294dc6f30d8d40c61549030a53318d417e52978e16143a94ac1fd25271c746484f83804a3e0a948c433090f121c0dd902c9d471c442854e979d2e117c751528f8de21b1a435c50310d54a360f584ed1fde1f647b68a4ea51710cc8d14f499e922cea944c71d1f0130860fa8c209fe707d47f9500786b6401a943c165205946768ce87d8839b17340e6528588d63932941c7170556178a940c371203542a685491e6a4ff18d43314d6d84da35b293ec16d0679089639f879f044949ee7af862aa4f31c7c1cd52778aa2001a93ac53b0fc13e0e7c18064a4e71bc43738662a237155488d52719bda1184772526f8cc21bc436250538932414a936c1f5193d1a8e26e86a2a4cb057c93250ad89de07ac385849b172242b4287526ba4aa0cbc1cc526989f2109a442c1ed00be2212933c2d724a94996339835b24b549560fe812524aa0bea931c0f913cd49860fd839e8a4f173482740138a4e004c1074d7f9afe346c0608e78a4bf1c8c39a8064a4bb049c248525b81fe184479f44378e46047421b8486a4b33b9c2308deea4af3b8c760845f1de1332e22e8459199549468a981aea48318d417d81c9073d447e0fc911ea37f07e48df5189860e294a1e1c1eb09c63ffa1d5c3ab07864624920459d8b36167438151bba07a46ea79cc6110952494268ec5451e710a8e1518d1ca4ab1ba47b152539f6214bc2d08296a4a313ac5f3524f81fa03fc491524d8e36199a076c0ed0f61492e00c810a825704ac92052498cce1c6c30f51b38bee1132892c6f90dd6199a80fc6130c2a14ba779c1cb052d3a5680f8ef299534924182830112e10ad68d982b5224a32a26e2ce95249636e42358dc4a49711b42378e9c968b1c745a2524992c20c4c55b4dcd9ba6119c6e65247a48e37ac2358df6a48f11b423b8ef69aef0bc410b426d977635dc22f8d7c84ab09b413f859516f6002412a52458252083a921d0910cc949063198492a47b168491e523f8a6e154c5d2523d975e09840448298a4773cd47975239824e18cc25a8492a46f07ac2718510a3571684592481d83ea46aa137c3471a7a207413750bf8c7e42fa003c00717d116662cc8b4ea46b39fc6aa82731c3d48ce68180c11c8d47b60fe91e49737154c5cd51c78282460279ec03f22c110f602083a70e4a1c8c21e91468fcb01042a883a7004214cc100807b0b2a1f943af8f3d0e5a10dc8a35161846e45828aac02122a945e610c8298a1af10cc36c90d6a12f12dc5b850338c6a4162811c36b0c161a9a80dc71f20353d368e38f2e9ddf148c296861e9ddb3bb42ee8eee9e7317dc30f4e858d7e47f265dc509212d32be275902883b7042481b41cd8582203a0dbc0bd021604340a2902281971df44c840c5818a06dc0654117870a045c3a8414f839a076c0a74cad8a1e11f43dfc7bf0fb1329605690331655132e28890ad099520161b3880499270a7c05580c68e971a043a54c9186e20e72636c5210a56187a630c3691e71315e38f901c989f097c0448c9298970ab42e78c2b8e2a31848f84c218e2a312c8f844cf899e111a608c60316592fee6c086491b092f8e2c085870a5d07be0f785e4979b14ec29b853d1df92eee229846b1af12e2e0b481a696e3) (ReplayFast.packedGroup 6 0x44545f5929f05392b0e5ee8325043a0db42cd8297181e13e45f681ae86db074c0e58bed034d0c96192829b064a2f745f982a7241e44cc1cc839b031a3f6c0e586eb0e3e0db414b82a3181e30fc85b8ac2987f0db413c80991a023abc11e8649116e1d5445a4c0f8a8e2c2a5fdc52104552fce408832597ba09141db832517f630fc907913307320e6c0e486e90e3e23745f98c0f04f2340475780c10c9244e46228eb2981f2f741088c0e97e72fcc60a90ed188b3e6c17d4c3f855e2fee10c8bfb22660e6c38f82cc97f72f741928219048a2fec60fcc01183e09e468080c12226308e84b84b72485307e1db8c1f2122152c84b861d0bee358260fcac3183d305613a827705ce36125fdcc01182a42445fd8c1f856a306e25b8664864b08440248547041e00340088325241e0e641cd8a4d161617148ee8529038e07240e586e90a5a0d0c14b82d71f550c9660d82ae84d32f745f68547041e003c88a8269042201241928d2702720a7484b837f192a2b0c30e8bc70c3509a6134827505ca348a60dcc1b043a166c10c8bed0a8e09145ee8211009230042c29097052e004c15a911316162f1c561860f2465306e10c8bed182b30041c9909722260ae48ab4bfb84ee09d45fd4c0f845e35946b383251aba14cc2ee9275004a2e943cb85510fe2357c90883cf1ac52b0e5618d649813158c2e24bdd9f322f746048d53055d30267cb8523007614942908035042201240518015003202145be839b07321ba437381c922e23eaa5eec245006a086410d8bdd179e028c6a9841b180241e47eb4c01995221a415b82b920e521a643482b722ed21a644982b912e1032e06582b910d12fde09c8dbc97e70ae415088a306da237a5f5ccdf027236425f0c71b0d892f760948f9697ab074c0e581aa97931bc437386608ddb009429b8be90aa23004003870f1749190625b86408cb7021c32d90dc8b371be4375812906fe166c526901f0cc1107e34b82b9083d196e043865b032e013c3764563a3a2158a5e3c6b10be52ede38e861a976717cc2974ba58a6e2e9234bc03f0aa6090401285370d2d2ea629b8c7c8d2f1ca42bb829f0d2d2b0e3248d68890b05a40f0448381c200720ddc7db0fae1f1c3e78483090a1b5c0dd84c8956b03f407f88868efb0c1c55a40cb8efa2b0c0654ba3803243922fec5fd05a92e762d383fe970b47dc26c417582ea00725bac139047a3872481c021120516160e5906c8aff0e3409281e082ef00640bb8d4b09b50cfe5f5833e845318d425b871b249a198c2bf85850b16407c2b185d304512dae1978f348d4b182427886a496d3013c02581e096bb14d47944b53831e07825a6cb4d16a637942388dc896a7116422d8dd2969b477c6f84b4b811a07825a3c6350cc12ce6339835b245d2cd60fd816d06de069a028c6330962199a001c00300a101d60018074965f000c8f44b17800640324f5c00323751676001859c93d3000c88f41b7800606da2dfc0030b7d27260018c4e92ff000c91540e78006039a4b6c00316e905ae001816a8f93000c81e45fb800617ea2f9c0030be51d9e0018f048e07000c90146ff80062f522acc0030ab117f600185fc8df7000c88b46ed80063d6a34cc0032181011600180448523000c148465b800635022b1c0031f0914260018766817b000c05e442180061c0a0f0c00303c10f2e4b7849b12d90f0e00186a90d6217042b1852e864b34dc1228cc085fb05841e141ff8a463e5a0efc52b0c3907762fc91fc83af0b540e7c0111a7d00162c5810e8007000c5a681df182a00142a18249039e2cd460483a703ae2fcc2fc83cb17460b9401180d1064a2fdc5b486bf1f36196c607842103ba1bec17e8bc905a607fc01f9161065e1cd45a98be08797150c01b90991e21075e0e781df00062d3416e82db17461f245fb41cf8dda073c7b181df000a09240ee86fb12fe053419283cb05f63c4c32d8509176e2cbc5ae81d702820304180888e8a13077437d82fb03be001412482dd0d322ce40608139111e0c0444943cb800a150c1e58421848e08221e5c9e903bd0c964c081de83af2cbc0e781dd029a1bb47b1850916ba03048cd88f511e2224c32d84a303ad077e37d81dd03be084417e80050a86092437681cf021e42340a68f630b163c4a0efc0050a86043c846824717ba0ba45ce4005864a0014210800505d20f2c37682110dfe077c0e78f6318360a6415743cb800a0b74172854b064a08e410889c90c8627a41e5820f076e00c46118007167127a62a586fb03ba0bf42fc89e590c60b524e4c003169a3e5430e85f9183d1bd63268c5a8d3326045b545078a86091c0ab43e3860a2ad21efc5a10d7a17120ebcb4b02722eda001c1d70006117422885070d320f7c1f181dd039e2edc0aa81088d33000c22e80048a0f000c22c845108ba31241f280048007141c60a81d700063114239846517663234084814b168e0f941928699016f02dc5f440038a0e305437a83db082e000c5c246f58a0e30541ec89c88a0f141c26e86f50dda2794361450783ae141c58b89e909be13944f749e98a0e2c5c4f584eb13d1279662f89e5187e2ea423a8c5497532f1c2398ba898bf116c22c8ba9882a317a4f2cc9908e2105462249898a46083a0ebc4dd03ae073c4bf81a9130226245d489e498eb00f492f498992fe142428389891766))) (q (q (ReplayFast.packedGroup 6 0x822598cb3105720c145094b31860a22ba444c889057224d2579c0410aa23e2a561cc3f1df52ade2398b4c92032d3423b8fe887c70f8c4b7463b997618ec297477d8efa2bd246dc52d04c921a60fa8be687970f2c254849f15c51e1e0f88f388d731394575456389be13ac57842b783e2224a065c0cb0ac60adc35c90e124c2092c10d878706fe0a5c2c282cc8f0f0dfc14b80b520f20b3235cc0cb0ac60adc01690d10496087410d8b310d720a5c379812923223ec420f85f917dd1ae635c858518011ae605a90791801158e0188245248a0a5215bc0cb005a0adc870824b043a158c1cf81c703960a5c09491911f62107c7d0837a8ac700b41bf829703a6072c7b186e70e3a0dec1a282cd0b0a123601b898a856f0edc06582b7071e00b41bb837d0d024344125821d083e0a5c0e980b5068a06c490d848d16621c6c2fe80e10b0a3054434448d9f42075a20fc37f0ba6407c8c843378c923d22146c6890a5d032e01680cb051a0dbc19b8031048a240219bc0cb051a4984016836f1f1a107c5618fb703f6438415b822f066d107e2a5873318e6083a19bc3b7066e0b34099814d02420b445f9848d04f23b4c6908bcd0182387219bc3b711b600b219acaf3066e09e419a8efc866f35cc6c1841f19890a3606590e1051a092c35c81cb073e092c03982cc851b0a3410d821d048a032c1db90e1071e00b419b854b041e003c88185630e3e2c5c02883a88ac70b345db8f80866f032c12283b7056e08bc2b18279066e1e1c3218b1b0cca2f741e78c088f0f09e41db80cb21c20adc1668f810e3a2fcc7698d211bee2f340608b748ac7032c122890d076e0adc11785630c862c6c5ee81091a6a34c46998cbd1a5214e42ee8f068ac70cdc065890d21c200b41668f810e3a0dec5f9832f091b356c16e8d34866f032c145838f006e0cda1b6c71d06f50cde08481fd0dfd0cd67098ed3083e3482033c0c100cd0a3e8938e9481df34c465e8d2b24ee34a2065c2b7005a0edc07780cb06e63edc56192688197032c016837923a6096c07780cb0432086c83c9097166103be06583b7056e00b41bb837d121a0cbc12d8335066e158c1258ff700621ae4035820f1e3a0074147854b17463fdc1c7814b01de12341b68bc5056a1c6c95a4563805a0ddc12e837d071e087410c828d0f0e08142b18b308f0f0a34145821b04320adc065802d06ee0cdc19a825b065e24341be83b7071e083c3c38f1d003a14942a58ab7174719945984ab7829203bc246836d056a12d438d91830d850db61838315156d032e1db82b7005a032c1b683731f6e2e8c7cb9268974700b41b98fb70a462c949344901841e148c0948ba304c90db6622836d0062092a1b6cc45005a0de412e836d041d032e0658031189d032e016837704ba083c2a58129188a313c48080ca989f092c622c21918012b0e6228f968d7300c41228ac3041d032e1f386650195123601684270d7210842fd848c982b333409c8c1504f237446f1845f1bed30566948d3508be34b2246c48d256a111a604ccd51be6375c93b8dd095e7384c13c8d3a93a70f64213432583f206a215bc2b72166151c016820f001e274c57986b7064a2ebe7798f6295e700b42a3820f001e274c8708bed149a0a5c0e58585073e0b324e9cc0f06e22eba31ec63d1b2a09ac698463d95e619241358d3487bf11dc23a8ec0867f11b423784691d990ade8599153005a2fb42a3838f064a092c10e8219076e083c0078011056e0a5c0e981cb07be06a436085c506f2477429682d5067d0f7e1bb837d0d6e17f48fd42b7864a00b45f68547181e0f7c6048baf0d822fac15a8373226218f415b831513a518f67f186491fd118e631e86390a5d1e1e1c7825b066a3c740f0417382e613622d3c5a708410ade3c382b7182931269238ec4988b148c5924c3f88ee11d47654c1fa47a0a5255bc8e105722ada60ac2b911e930261c785a1051a30225fbc8e5061e22625f9c6110c1e243c15c8b2097d70e3c35b85c10b8617ec2974bdd956a0ae49274ba58d5e1adc2104ac382520a62380c24117491a5e0a08bf68b37166c758864b1d4d166e324864d1d510d3e8e8866084eb05140a481e0805b00b47c98f9904123d04087854704e909a61cc839b0396422a016c269005a354c5be42698b3600b46a982690a8609242c5908d253e2042134c59b005a354c134824b069e00c40398701041e148c1b6c12906d9166e0168d5316fa09a47cb8bd100e604a42918035005a354c14a836d920230021a7c36d064a0a6213bc1f10b663ce213ac26904ea1a5c2cd827704f23abc20f8e9a805b00b4899826907320e6c0e486e90e3e0d3a016c269005a150c124858b06fe0abc14c81cb03b242340a6881190d20c6c15a402d84d220440188073041e148c2a38129005a1c046008b7d12030a6487281d901124174132402d805a2df2408c26904951a5e6808279198109de6b2841f1ab909d613b82751986360469c8d71083f107c15086968b3734dc13c8e06810b021405143258baa166a016c901005909a6134829d848e043a134c269064a2f7414e8701040e082400780370a46099459a8810853b4154134c3251aa60abc5ee83251aa6091410c8269253e3002134cbdd04d208641928d53048a424460a8c1e84d32b0c2a383251aa609145ee826917da083c1358275001e) (ReplayFast.packedGroup 6 0xa4692465da11e24a22ffc65d0bfe0c4c18d8a2098fb3bbc2e24b81939e42544dc478da1862e042398ef8869f1b643c643398e360d3a186c38d06190b6619c918505b1197e37886e70cbd31ce7238d9b08ee38da62fce3f04f6353262ac4591dc9313e8f58c4f1c9e11c47384c4f88d6119c7284c458a4a171261fcd47004e367261eced108ea3b22618c1e501f21d66278875885d738fc73b82eb1b49196e65b865a84530e3411443c38b860f0a410c4f123691e261b5882089cb13943c44c158e164a0a0b5c1f902d5130e1ae9000883f107c26143df88de0f7a604d1ef22dd2cfe0168b3e97b700b45ed4c01805a402a161c02d05852fee0f58f708ab71c442ad4055824601525fbc32f0a4a148c89a82648eab08443aa4bf383ce42a21d5c3ab00d12fbe01290ca8a3b0dac92d443d8a3a10f203fc20100fd2f763879038976f0aa4837459984e616625d7c70720452df6121921096eb0d548734b4783f23e7a394c23b0e5101c60168070859b1194166433f968e0cfc6e64b479d823b1c23a8dca859b11ac1664b319b4a0ba473b4ab782be440253fd06b0e162bf2508cf1f05f5257e22e8ab71d7d0f8e1f183130602257a506c0e903c127ae06b909d1e8d262650883071459099e046826692033fa44809005169924b6385919d0a2112d618a8a0487af0c044fb4155a15e049c25a83d702a9234e8508f4f129918ee31d84208987234c2618a7291cb0c641888a7091bb17cc85e48d386c20d7c4da48a9929a03e44d9488d911a2a2424e8a7a911b129c24d8a7e9113414c1be4811a262112c06547558092494a372c68b0ca91a2605986e48d0b1c2c80742cb89de2f9a06cc0d90595197618b8311063225ca32acfc309b518f629090208bff24b418a89368bfb24e418d8a3484df09bc0168e171a7912360168d5104f639ea20fc35d06ce0da44ed43cd9c32351c1398e5486ff14dc2998e5486db00b491a434583da229a150c63920bd097e0ec81cb0b0a0fac0a840ef811a320a016c02d021e00b42c580ee84430e3c14c82950b7e02d488140ef86fe03bc01685430492091c84682990b0a22a401682490a864234077837f048e0a642c2881081df0abc0778b1b05420e7c0e4802d048e097a077c2af04423e04374802d048e4164077830711b90cd65e88f9685eb03f407f8914851b0d14342828c859b0cfc6f842b9860e245a14fc6f90dd6198a14dc6850d122f8a076c0ed1e5d09ae27791c2845716742e240cb8d162832016c0cb054a08ac01680cb16fa0e7c0e480730542091412fc305253203ba115c0cb054a00b403980cb04430a8418d88dc82531c7c02840e181c217f2090c25f04c2003c4c440efa31e0a7a016c129005a03bc1b78121044247b492a908d0a4a247a110c0cb025203bc090829b005a0edc125926106de0b347a684b907d90486065829b025203bc93088dd005a3e341b781fb04420e241258c3106da2fcc30d822b029a18f409082dd05a2356c1358e20845742340c885210ecd03be0658129005a08ac38e83711f0203bc150831b11ba49042ea81cf839e103a150d0c905720a8444642cd879e406491d87b081df04a4115822101960a6c16683b70e3a3e0417a822f0496459c1b680ee85eb0cd417a42cd825208ac38e802d0d7a170c2e0834f025208ac38e8f8105990bd686480f7232909e66bd86491af908ae016837b025208ac17a8279248217541cbc2cf23f90bd68f6848d24a909e606588dd04f20ae415083970c16237a13cc31b219108ae1db80cb053608bc110812904560bd41e6864316362f74077c109181209e407743cd819623745f98397060e0a7e472829f15290e5e15c82a11146237c3aa88d8866b0ae415090f285eb032c14d85290496151c7e7422b81960cd414d4221819604a41e6802d053600d40ca824b043e0e2411081fb013e3c7c4f5422182520f3401680cb053626042ea837f006a0654125821f04420e2432a921b0032107420d8f970a4a08ac1bd82d70e3a3f9c9168faa84570e2411586e7072e107a115c3891ec60724115842105ea0d122eac71f168d107e3e48c3d06890f3601a802d032a032c14d812907123e5c29083cd059a07f43b3824a879b498494e916324350db61b68bf7053e2a54187895686db0ae4150888d061e234a19ad16704950ac611e823119b5063600c80b88253032c5be40e185ea092a065c2b10196107c5db80cb0e3a06345d740cb976e04a40c680cb24aa2c6c8f6837f01c20a5c01b901681972edc09480cb0e3e49040ee8b468197032c891430d8c721082115c6f106660bea094c18d0196082410385210252003411582948563032c7a0418d81963d045db802d05622c6c0fe837f031a17fc8f6812522123d8c0b5836c831b2edc1588b1b01962dd42ea82a3005a3e4c598818d040e0824305800d0a42152c1158334856712cc91242b1805a2edc18682b10e3e49045a3839f0cba0cbc0fd86ad06f50ac65db85d516ea032c01682a316620f340c682a711120ac41598bef11312226153818d11122fbe63282090c1603dc2a58c8a861b032c18643cd86de0f32598c371079b081c104800f07990c361868b3111110c3615882b311ca0c3444c465d8e3e0e7c32e8702978b1c6c3814bb781960aea5d1c207041200345fd45d581963e6220fc5d5083d2dd660780cb0b86)) (q (ReplayFast.packedGroup 6 0xb486f8a8c9cf30abc81b4d8fa3122a2215bc1f5056d2cbe2ce8b2e9b0311c422c8e6e933f3afc1b4899e93e702644f94999861e222a1a8c36706a2266257fc3a107463ad255dc4ff0a06141457f497fa03e47444bf4707860a2aea31ec7070d39185e3eb8f732061136e31e861709b52d16735845f1cf1218e6c08d8e85b3162c3324255846a0952166c4990599023604682d88e030dc45a246e58e2a49ea347c7070d1d038637480e08af714042bd43bf87460efa1d5c4b10755124e0bc86e4889b009438042eb83ea32b216bc3b708320b5c1758547241e0e642268c450b8a47740e3859f09b2111c5b0444d8a8e483c1cc839b188a17148ee81c703921ba42cf849309b2218c2264c299852092a175c2d70832151c84682cd1d760baa763d14116c114ae29585251f8d32d65398cb5151d3b160168a4911a20ab45474ec18a5231140094ebf86d60d9c5034ebd86a627e216bd05517da0b5a4e5c36709860d444e54c0f805a268415689b085af3af41c4920f07360e6437486e7038e07240e58c450a52151c10790b3181e004c006801106860b5c1f2912c9d7b386475dc02d21420ad224bc49706ce0d7c5364497935e0d744ea40dd81ba125a75ccd530211115622a8e569d5b01c414a82ae9d37232c54382c114d926160f8898481d30b5416980e91f7513de27b844c9d2f08647d64e95855a23a26b8c6e91ae12afe24d8abe9a1f07d48dc4c5598aa343a37fc0370dfd386670c8dad05ca391a70cc2e705d2366a70bc2c122d5118e7358da708c639e2605cde71de2118c771452b981605bc2954d2f89d632b222ac455250922be18388ae809b013405c4c9f88a639ba569c6d9193d0a4e80b8292939b27341a98ad299a333446d3418d9e361bfc0c6810c99a333440608d2e9c27393472b845b1ca1381e8f0845d23c52fbe0048bee9be7169c30e452b9f8e302c2958b849be32d040108de59fa245420d3c1d30396069a6f1c669045911462288e4c9baf0ee45954dcd80fa2fba6d8c5cf0fd135be506904e8baf175c2104d6b8dd64a6a694c6e9251d066e6b78d2908ba35aa0c9c19b032607826cac00f2495175e3aa85d6995343d431086018c02447219dc1e1067632a26c0ceeb1b292d865b08d809b2b3af422d8ed09b1f3be4764845f1dcd344674b8eac98ab3444682845b1a152d868088c5508e22d8262ad01118aa3b1a4f7c6e913dd360692b8ebb1d9a114c7744d7b8ae2177a35cc6b915ed27be37886f90c7527364f78355139935c637886f90dfa18ea5b0c45b1d712cbe597852e91cb43f45b04223844635c225ac8e5096935c6092816b1f9535a683c8fca9a6743ac5534cb7996e16e252bcd33060a0c6c52b44dba3ee136a6b3c08b20f1358e8e28afc89cb13948fc464b8c9619346c14d61810609d25cfcc25173e14ba6afc0c123e5242647a8315121135763888f7f0e22193a6a5c08904e912d625a89fa958329b4544830b14a51b167b386c4957f2afc1808ae68efb1df418083151581350678e8fca969702245a5498d80223cea499c93313190286050809f1e3934f60a287c921b934e669c888a9a771c2c8ce92969a73462c4614d2d805a34b269bc1f5252d34ce49e8307129934b66d58d8f04e6349268ac88b119e0c3c45f4cb79e660eca4c7d093035d225e0f38896930b07d40f58886925732dc4954639930a263c2508994827b04f431c4ccd81323512588d09102a528560fe8e8e9323437400c8f00931b281418389f692c7072c81540ed81da31940a9493784861232499c3190606295a44dcceb046e37ea31cd2a51b4917fe5008a0313fa481c4cb44ab8c720be2252c02d1caa38dc13d8d46827b050409e8cc680d333340344277963e129458840ed9a5a147c13b8d2d01da0c5c18c899081db09dc69685ff062e0c64181898d12c63e4c10390b70412319400885250a8e207c44d84ab132a03b47e144ab86d243ba13bcd2d225634b42558277126e24cc85b85ff1f1a244449b80ff142a31946f64a158c92081c08780371bd124ce2fe85b30c1642dc82a8ef684ef34b449985ff09560c6c13b8f8d133a0d9c07b8a15133a04246998b6e942b0c6c2ff8f8d133a03dc1b38a150636267407b8fc8942b34542ff82df040e082400880370a4a1a5c6ab8db084ef24cc2fe836904ed12ae69684aa926728b418d89329257285449b83071255285618d8a1481db3cbc07682d71aae2d12699c6bf1b7916ee2fb90a280d33c642dd80689a5b42dc08786649a5700b41ae8fe08d3f0da459f86d90d3d348e2e7904e9a2b34541748c65199d147e28f831706322532690cd21062e0c0c49e4d2192520c144fb4ca981ca0b5a32ecca90cb904ae16a81b1025532de18b8319196d0b36166833e988b14b46224cdf95f613845764075805e066c0c98074999b12c45e94b4d895225aa506c5cf0b9a26ea4afc4551ad503960728a0c920324045a6847512bd198637e86ef0cc1330e2a2859d0d521712660c5dd1d8932f605e810a973b1aac33f8b9d084d32ee6ce84591b4532de1818962942b0c5c1828a1499530c5c188894098fb151463e4c9988da114c6d1451f8a3e281264ac79d1885323638d866098a314dc8a1802918a1322e35e920e987b1af468e478da1861e3461e4c838a96199261fc61f0b4f410c2f945a38b46169a510cc3f0056) (ReplayFast.packedGroup 6 0x53e89d815280df425c7c984b700de097c9129223029e07e40508bad09ea039c40f406f80de425c7bd49af9dd612dc4d68665112a054a4d6c4b72412490a4d5c6991d1d0cf60b68ca9067926a61c283811495269e0f584ef09422f9a4d2c4a92519268635f8c8c932f1c7c93f4959847e08f467f491393de123a3a1c1cb03b205422bbc041241508860a48d3c813718d4646406782022632030c3b71d1201846ad91531f3242d47498bcd045e3a440338cf9048a38d4701802d0bba154c91f85770fde1fcc7a28f2d0ffa3d2c12a8f4704fa244a033c3b71d1201846ad91531d2642d44cb8e9080c30edc74489a10052019c1248543021e32741238cf9041e36dc701800f1c6a00b403880c100c211b439c8e8d0e86026c8b9807d1c423a2c2d582630956088414c85852271019e1db8e8900523a444d28cf9048625645f48db70f3a04e439e80671c69269674883b71d1200a47a090b3048a08bc71a8e931c06177491f4959876e3a245f689591d25268e4458305117d26864d08e35005a0e6493c839b2266072437482fb14ad268671a8e87005a0e4c1728db7193a2fb47488e930bba29ba4cbc02512b3113471a45198a7632da226c5dd0a6600b42268519196d244e745808f1c41027603d8f2b0e861ff45a7809d06b61f4a450c5950b26389a423c02d17c921164fc81f5239d202e2108b1721091e4601b91408ed301f4619909d210d1b1669983150626256233ed0491f1d161e38d85810b0e1b12063c0c725620eba0efc1df0a962eca261cb25098519ee361838b0cfa19ec5f144c381de06a2256d13d1faa19ec36144379c2636045a2438b97921b0a18fc07d161909b61368d6c858f01ac83c42a782c240ea08dc243008214dc7c1405b935e016c48988a103ea046c253849b136626ac85783b9135202b415389b504ea467c2e689b0854f016c48992390c6610dc38d8c090e0610840d889a307120e2c4d389a509860ddc1638c1c823726c408d89b3054e0c544d342a7854e016c9448912854f046c4d988a1136a0c7c4d1860b062a269c25690e1132e0a9c2b886de895b22840fa8cb9063e1f7479087d71ee626846078ef30b9e3e3c0558c4b101237c4063431f82360c1c4d9411b914207d465c87e30f221f5c3e7811b13460c7c18089a6863f016c58d891282371c5402d891302362c6c45089a70582107c8f3411b80b6244c80a8437178a1a0433f89a5135a180c26f880b247226aa02dc4371dce016c4d9831f0c6a12b4869811a895b12a44d7431f860a268a08dc9af03e226c44508cb90fba200c79087d71ee61f8c02d8ee7045e1da44da870b108e21144d08c0f0b9e046c625405b9a2e26bc77389b11142429418f89a70fba3c843eb8f73095a07c417790e11342303c77985cf1f1e20240558c4b00b62d046f280c68ed33b8c7778997114226bc254868d03e226c438a91f10fae1f747b98f2110060c144d190e11342303c77985cf21fe20246258f8f0a662d042ca91590ed13bce4d08c0f1f793bbe450805f135e12a40f889b123e21f6c3ee87531e4222140e080fd02853b4616c87499e8203b221bc9af1da226a445080ad00e207d43a48437018d3b464d98eef13661bac37c91c11da13bbe7758ed19da2244a775c4b72411046e08d90fe9da326bc7758ed113653bae4d789b1095a01c445091f10fba26a47908437214d3ba638a904117b910de253807103ea1d247bc8021015a1c442e3881d21ee1f5c03e8f730f6a10bc1dc8041086e244c18f805f134e027439f8f2d061e265c03885c71346446c8708809134110de40e87db0f8e01f401086f9108e211434d89ab0c4a027421b873e8e9302b42e386f90e923c843da87dd085e207485283b90942244c34d89aa9da326c425486431da22282773c317132d3b8e18989a69da307c438a80710b8e47c482787d70fba1ed479088030bc614cc76889a918d243dc59590a700b601f459d90770139046e29981f109fe0e1c05588091f1e4ac4064803f0aa61654010807b0af21fbc796872300fe441408d87509da31f74790807100be3de44d441bb886606ea6a5c2d901d9345e18789a293d3098c44448db91b61c548cc48db94561c3c51642d385a20b4c00c88da8cb7165412b42ab8556476c5eb40bd8516196a00ec103020200740b48d4a81130514081810103f227a400a808902d602f24f4c26504c6405c4f44bbb9da2448476a426d977609b46b946af8b52098a31dc6b70d5e18ea2aec55d1ec915362a68a6e9397177468b4351805a0d444d342b78986272c15b4ed18aa215547064ecf8042009c6634ecd8a7214cc73e4abf8aa6085a4afc77d094e2afa136c26d12bd3af69248664982301f490649c98d7a45fa42fcc111e5d0d4642f89b084eb09d427684eb1369014e029801c84eb2a2c27889ae82eb0d4475e8996817b051405e827502ea2722181c3110606292a0efc52103bd3b0e33f9168998713b47ff4cc1979a330476885391d9d330629985351da5296e6608ec2856f296c1a989a683c31bc43738cc281cb44c47db82650d0e134a046c1e101ca02320c1c183056d0ebe0c183af03da23d2471c62711c5225e50384ef140107960f288969d7f3afc4cb43af83060adc4b7426b84d60eba765c07122f20aba75aceb5119d18ee2e0863a9d9301c4157838f08413aee5f690369d6b))))) (q (q (q (ReplayFast.packedGroup 6 0x1243e445fb809217ea2f9c0490be51bde02487668d3301247a145598092156234bc0490df519de02486988cc301247d5450980921422210c0490841195e1608f5c8b6f01047c1458d85ba01822c0c4730b1915ce1a980008a7f0d9c07f800081d303a47fc4485801e1d121e1c4b724990e5e02483c2839f08a42429015039e0e5c242cc1b053a40ca1cbc397202902e6024917d017232f2211c58b00a10ed602481f909090cf60248c3e84ab01242ac8755049508f6672845919d108de6a3817d1c6d08d620d9036846712cc2254231876a084a106c20d045708bc7a0420d841a08f4106822b04623372115c23f041b083412182371bf9083666c823919dd06ce024853f0cae19442c0859d203e08aa01dd05f1b29000600083b71b7100060008d27036633241f38dbd08ca106c6df40018466370419e8dc31b3617740d98cc90002091401883d31b7615441f38dbd0a76310c3cb87f10ae6083432382128003366c19e8dc3046637042ee8d89046a14ec0008d9118f61fbc7a28f2d04a900061198dc11b3636242a9833d1b86177411a853b18f62ea491f87ef0fe6349c0008f2d0ffa2dec5ed827d0b1e00ea119c1b3049233220d9c33d1b86366c0d9844d1b8106ce6cd85b7067a370c29d87e10f3a1d1c0d98d270182240c004823d210106ce19e8dc30a761f843ce873d004a366c0d98d89046600fc21180648b6f00b46cd458d88e2084a2bac2470b19108e1f28696867b10546dc8d9b005a107469380290846332411e80c1067a37041f281530d2e222a211c24907a60f9c6018dc11b7636f4117838f8aa21bd2131c04904c50536035814c871b0b04602438993360264501420b870e36c20f7c5530ced075641689b48367091c7bb40bd855a02ac95840b781fe2442024c3b70cc201242ba8b6517e207540f7404983660124330820b017a02dc59940bd8cc202f460b838f204e082c01481b3009208e42a9838d071201cc789864318b50e3e33080bd182e16dc1c740bd8416198416f8bf122b6108c05e46ef86a623a20d9c1b30cc31bdc37786fd07123b220d9c1b317420e3c2db82e9182d0e3e5f881ef85ba2e820d9cc9d182600b40248211071a0e3c1c481b304962254330807303dd122e245918c93d719241218b3a932300fc323920b1f7e08ec5ae4863805a338a342c27b1c5109fe13f91d708ea117477243df867e0f7c16684731de1090601682410d090a1e2e782868fef436417643b59b4a0ed4273c46b1b390e9e7f38b1c80cf0e9c033422183aa0882153c4e7054d1d2e2c58c22858f13ac16346e586e21d2a1d7c183075d07960f581e4832f0e9457f40338066028c0cb81d516a51ae60fb8d0e8af707d437240e18df20382270c6a917391316385857a884b158c35c433b8ce2138426242f38e2a0bf2163c1f109524a5a131cb4b04c50b0e38d897f0671031e0fa9071018d069e5ea8425034d09fe8eb8c0a84270cec1098df71b5a0b0c6fa82f304fd0b0e1248cd71b5a08f41248cd71b5a00b41798dd3042637dc29d82c71a6a030416142c78a861fdc1798dd3042637dc29d83b30f3a1cf47ba824919ae0b1c6f687f7048e3cf46c647f785e6374c012833a8eff00fc29d8be90476154c3ca8f83000e3cb41878b40858f0f9c66b82f31ba6084c6fb83e5058e37d2393c31b1f050b1e2268dac842741541638df50426335c6d6823d005a0bcc6e9841d1a6a1a16060833d8a6e0b0a179c3db05e60cee1098cd686132e6c7df8f3c85f3090c32681411f810bce6d682f3082e34d2179cdf505e610546fb42f38bba14cc0608021005a27ac2008dda85872fbc7d9427f889a374a109cf411b5a01c401682451b1a084c6cb829504fe29141248df50bba37dc1ee83e708320b346f64213849237d41228d8d0aa608bc6d6802d00e642cc6fb85330bba31ec4a587ef0fee1fcc796877f0ffa3d1c6ed808f04fa084c18482c2858f0f941f48cd71bda015c24c81530b1608bc1ed83d11ba6376401291c70e6a1c941238dad1b1a00b440c847f1fb1063e0208727228d02f65d08461180d022633884e10d09021e3798bbf1731019e1019186808b406417c400380064234291890d03420edc8488045168a42342918003007602f47cc83e717a101160cb818f010e07540198067011226aa001c991033e354c02280031322065c0c7908d1f3207545e88b69058e358483c42c7a1220edc8a98c9d211a14944c881a1033e01147cc8bd1058e247c3658033228210dc0168c9705c231544318d1108e2113475942c783aa063c0cb8b69033e00cc93e833d223a120c1798083067501161f380039322065c0cf818f193a3e6484881d50066000c12280451aa6199404f82c70d32120c87d8f128007264404f8197031e32741db81d5169e41e400183ec969f264484881a1076e2d160198ec688a32d142288e4e968b11642328e68964b38f471f84531c6d27be29d8f82936b38a416f8e46889b0094226482d85b60b9c03047658dd21bc437c880a85c33a0416f8e9c83ab024c416857521220e3c1c481d5055e305c5f882e117e90756049882d0aea45240ea8389033e222233bc23b0eca2d02164c6770592433a4d9c0370a9625dc4d79110936314cc7e0425f84be11cc2368e7084bf36942328da6829f425c85b406fa12e12dc037814f0cc901be25b909700de) (q (ReplayFast.packedGroup 6 0x13fc282850116022aec0d7825908e611b42308c8f1936110c2458c6b07ca07846534147805e06bc5e08473195504be28084ff0a0a2c040b781af0762096482584f509aa3474213402f85fe09640a385f71f8e04bc01780f1035e0ec428284ff160e05c40df86d3084e136456785ad0a8a30f488386870372277478783aa837306e436a8758837f13fc282812f0db606fc0dc86d509ea14744ee417189fe141412c85f70c0a1b6c0df81b90daa05bc0b889dd082e2b3a17fc259028e17dc7e3812f005e06bc1d8850509fe19fc8db84f303a205c42138b0f0a8a1ac42e083971ae214bc17f896d24020eec55e4147805e04bc0d783b104b2051c5bb84d3084e17d45934147825e00bc83384f5077a04bc27984dd01e2096430286db0a0a06fc0dc86d509fe051c0c3875710461a845834147825e13d427984ff139904be28084ff0a0a2c02017c02f09fe14142808b0107fa2aec0b183c511fa04bc83c89dd013229da097c50509fe0cdc55e830512f100be27f8505066e2af42808b0108060fec1fe8abb035e0ec412c83bb08ce17dc07184d1028e25e42478633255e04bc01783ec828f43c46b8854107da051c33b448f89fe141490f43bb8a0a13fc2599226866f2aec19b83bb17a50cde55d8337217e11d4071850109fe141458083fd006e014a23ac8ff1659119e28084ff091e1f14248925d0de2074426b8b15061e261a20bc35b1e7d0eee28284ff096212cc582831b12f10cde4d9825883c3058c0d780290dc1070e0f08a4d0e8a45fa0d7c337076e0eec5d385050a0206e40e186d509fe2c040b788fd09ea06bc8df81a916060d1c4bc81fb15b20b048f3878f0e9a04e406443bb974e141427f83ba87e71db48af43bd8a0a13fc4ee43bb81fe277219bd09104b1058e0b18b73082a2e5420083c907b62dfc5bc8b8f0a7a0fca0b1c3bb02c60cdc5ad825908ca114c5c48b83227a13d408443bb82c60eec2328b888777058c1dd87cb0f3e0ef42298b82877b0cdc5ad82590bee13345bf83f308322e521ddc259066e2d6c09981630a0613fc25784530c862e0c914913c82c72e1c1de8b950a760f945c7816316523d045b3822f0bba105c8ff83ba882f484c0b1cb8707ca2e3c5f487950e4a058c1e78b78877b0cdc5f68b5a866f105c1de83371712119c5bc847508e62dca23ac50507ba2ca420a840116aa2e545bf87a30f5e0fca233c3cf082f0cdc5c48469170d0cde19b841316e50cde015846d170e0cdc1dec3e5171d0cde29b841908062e543d58b7e84b30cdc12c83bd165e104c1ec8b8908ce2e1a19bc41704b30ef45978259066e2dcc626847500062e9a19bc259077a2cbc238874f00062e2212cc3bd066e2cbc20d8403172a2dcc5bf859307e61e7c3fc847716b60ef419b8b95165e117c5c180e317b22db45a582588a7b485c3d6453981c62f621dec3370a7a0ef41ec83e5079e0f9c62c8c3b18a62cf48aa8bfc877b14f419b8b2f077a328c62c83c907b631dc65983bb0a6a191c39287ef08722cea1dec53d0a0a140c29c85fb0f4a0f6c1ee8c7116a201041de87a30f5e2d5c2008c848f4b17ec28285031876314c1f48b3d004201041de87a90e7a2cf462380ed045e471a2fdc3c907a2314a29cc53d165e17ec29c83c907a62cf42338c4d080600846208505163a2ff229ccb2f0a7a17ec29c8c3b165e119c2098c6a8a7317ec32385390a0613fc1dd85510f4a1c943e687ef095e15e42378467026608bc41783dd174e313403a8fd2905f08bc2b3882e8bf7311c1e483dd18ce2d248aa8c0c8a7b14f42fd46e196663e1a29ec6e1165e14f490a8337168a3224238840319552d1629e921500523e1c3ca87250776318c201847118d517ee3708029066e17ec1f283e718e232cc5a88f871ea6058a2fdcb2f0a7a48542fd46e1965e14f490a83cf165e17ee2358b45080631fa19bcb2f082a0cdc29e85ad0a0a13fc202841914ee00b4370921508e232021fac5fb0a5d0cde20e85050a062dcc19b83e907a22cf461d8041077a1e8c3d7840507ea310219bc337188e2cbc62986470a0a13fc3328b04866f2cbc28183e5079e0f9c6298c3b167a14d419b4b4b805a2d9a5a2c46b24312cce7a983ba8e9f11c423b8bb88dc31b8428281b903861b5427f88fd0e9e2c0a597c50509fe30640168a76963b00b46af4b1780563e1a0b1c5050a06058a3d5c3b30f560fca563c7b50f9e10bc36c84c8811b19cc563404f809e087c0464ab78a762fbc84049cb82da0dbc0d5406b80da01ac1da46ef8dde22923e9cd19139633b234dc35f06ba016a231c353156d117659b869b1119116e231845d1b46116c109455f80e20a5c157427f962e09fc6ef8212861b0c342eb855f06ae3ec4167828c8edf1dbc3e941e980b607a40f388c2962f09fc605821308b6377222ec46308ba11d47374aff842619246d44869821200023b2c4eb10d101260248764935701244d541df8092077a405c0491015244e02489128c77012431d401d809200724dac0491be51bfe02486fe92db0124597408d809202322ebc0490bad064e0248192831b01240c648dd8092237203ac04900e9078602481e08b4701242d145a78092169a3e4c0491749038602480e08ecf01245e3475580922da23a2c049162d1676024859c836f01240db45bf809216fa073c04901cd1bf6024896c8df7) (ReplayFast.packedGroup 6 0x3db493544d18c2a25fa267c02d1d6911be62492471ba211bc76944cd8e364adc21044c3a06e133c7aa407980f21eea012c0250a7618a2152d1cd054912d60168467117d12be0168cf7129512460168e9a891f104c1f6448b8bba3352241c7130e1e29ba233ca4b0582295222dc02d1969110e018803702a5093e07185f7049d0436086810b007632c2103c2070ef20a120d9c6bb036645fa21ac6b9254e2752211c61b0545105e2bd91f0881f1ba437886f9223a1bf21fec2e705ca084a1efc40107d90f5e07e8868878f0aa48f342d9896e0b621e2cbad1f950b46168860105a90a6e14d85be86670d94353432d8faa2d52194c58b01d90b0e2598640857707ec4e542a58212084a111c02d0576088c1e28a0105860aec11183c50e3e0f5c038802d065a27dc1cf924124f21c0c15281cb03f60b141a38333052e016c4fc824d06510cb601682bb04462c6c1778d2085873d0424c80ec85471844109429182c219c428e4223805a0a8c1e38a01094e0f1c15d802d052227e4111832d140d088e016851f078e00b450083d70546182c16182bb2266088c1a3922f00b50b0e01683c7052227e41eb8a0105460aec161832d140e469428f822300b50cb61b8920e85871b7436c86d7005a0f1c14889f907ae22ac50091f10fb6204c3eb82a30576211c1618a07252a147a148c3d7005a0f1c4558a0123e21f647b682910ce6281c01d926b00b50a46148838307ae00b41e388ab140247c43eb82a30e1e06fc2e689fc85230f7c1eb802d078e22ac50091f10fae1e1415280710dae0cb4148815f00b600ec5ba8a0687bf0c8c1e3802d02ea0d541ef4291878e00b41eb82a30c4e27dc36b8623115628048f887d703ea0ff401d8a0706aa0a421fec3230fae07d40ba829087f7188c0df43df8076281a1ebc02d140600b415d83c506322a321e3c31905450af6016894112520af44a543c5845e0ef6087822f041a42dc2ea8ba2877711dc72940459e5e0f1c2b08044876b04648ba43ab8d561acc210439785363e9a1b9c4a123e105560fe815502510cfe0fe90ba849f00dc8fe803b0219088e1b981fd1ec61c74899834716360dbc1118a01140e2114502422383fa3d8c38e8b1b049e0cfc0fe8f630e3a093c5178b1b146a00b41b986e920b2186c80184a7184239dc50783e70445093e899836f03fa3d8c3748b1b0756262450c9059049e0e5c50543aba2660dcc1a390ee86e707f47b1871d0dd22c6c89988b9116a22ec1b988af116241640ce889f1156093c45683979e82088a1b9c36f1156468444f433f946a0c1c50b433798f21a0a198ca871eba29ba05bc0fd016d088612f8d9d08d2393a025c57d0b7100ce0a281490df60884019804b20f1013e025804e861b180c7fa43039eda09620ebcf9704dd03862fc84350d6a1ab42fc80e10e06075a070c0e1224a17e404390b685ff187431a80871d790bee6848ccb1a09038635e8d3f00221afc4c083b7084e0bec2a58411216e0f9420785f906621ad435680e10b460c3412542fb8bf2075a105c925062a246a043c58b2179005e79191f0802b003400a8017135645f201dc087216e00ea043c03b010e1aec35e909124a100be017820a838b00bc0e242c3805e1a3a08bc02f022d0a4e0179136852300bc86d4259805e1d72103c02f0eb50816017873083ff00bc3a841d9805e1faa0e9c02f0fd106fe01787e683331ad43568420810f13e4043803b1302152c1db8411041e263c00686b50d5a17cc05a880b084218743188633075103be2118b92810f06fc2ab803b0a8201c437586f901de13e40cc83db084e168c29785f7010e36540d741bf8076260427c803b0a96424437986eb0df203bc7c690f9175a225469f825504960034008840f05f619842e982c31e2506664c0803a81df00ec4c084f9007642440d440b58a12237201dc4f9007602d47c683b71cf100ee05a81bf1f1a2fb43658fe704fe0dcc84682050a4a247c0cc812d007603ba0ccd08d0a4206640c886f717962f42077c483142102d60e9820709f206fc0778b2303b202d414a41d9837e081c27c81d301de1b2c7db81d9035207e40ff84c283b3067c1db842683a7081c0fc84f902da427c1b9825b060606ac617907881df03bc0ec80ef040e07e427c86f90dd61bcc6b581d3033e0644080810305260a44202914c83a713e410381bf22a606a60fc81a9175a074c0358fdc83b3081c0df8c1f016b0a5c10d81d9016a01cc6b440ef840e07e427c85a123563ee40778bed0351081e27c81bf040e1bac59185d31ad60c0c12c90d123262fb42614259840e06fc12c858b2321081e17f820686071a044f142ff89f206fc86982191fce34a41b98c1e840f13e40df820704b209fe38d867a84b33e347894207840e0dcc27c81bf183e087412c8bed0b8618ec5f584b904fd096610392b70f91081e27c81bf0d9634a416b858b1919078632e84b5039e0c0c1eb89fa837f31947c682bb037e0edc1038209206e004429284f6837f13e422d41b9824a0ed20d7ce07197647820b8c2cd067e0f7c2c08de682c7266445f41478e3e0d1c1ce412f805a240a017c02f13020962017c12f005e058c28284ff13ba026447e412f8a0a13fc53b402f89fe14142808b01005e04bc2018405157606bc12c814702e22ee422c846517622ed4221848b175607841f28bbc82e3))) (q (q (ReplayFast.packedGroup 6 0x2a3c2758a8f04c2016c466847f04e22a34253804a84e30984028894b036e0554537854d208d012e38581f50a261f643f68f6d0fb61f041b5878901fe184441080f517ce0bf4336866f195a10fc29d804a84c301444a581f9002a049c259815080a3014418d8a8c80a301442c58f4100a2162c25880ec80a32a1c0db80510e361c7c5478a6f06c244620ecca6f06c20cc20dcc4b10f6106de5438223036e06e40ec871f24f20e7c58d926101de0d1c46681e31296016c2c5805114fa046442a80c1234e46c210fccd3018234c20ecc1b9035629bc189894a83732a340dc8a4503b229bc10f8ff11519087e0db822300e644cc0fe8f81119a3f941a386e90e3a07d40558a7d151e1dc4312860923961f5c41586d90ce219cc7b98567150629848e9821105120c1c1268a55237a20420ecc391055d06e65468315044629bc870830714a906de27684eb0322016a0d5c74b0445067e1b0819180762a3a0c2c69b14dd05de1b78c5682d7474433341698b4e3a120a6c01503f206aa048c09109e622ac04884bb00b628040f5884d109e088c26e8a070e162ffc3eb87d90fba1ed47b687ed1e420dac07a87890c2203fc7c886d9225216240de815d012e03244fe842d1786483402090c6820320248328284812322ac20c81e109ba280402d89ff02c213ec5018101068e41f45008a0320521f647b6805b02c207ac07f81850fae1f3c3da87db0f8e088c4948103029602ec4fe814d207e10ec04884c8829b016c04a8097140621344fe8271031e2caa0a5c85503821ef2096c1c110a9040e15386d70299040638a80ff1ffd024607f81eb0d9e19e425f851113f21f6c38087c10c0a11ec94a84a9125102368ae8f40811734946aa84771a8d01de73e83bb1b5101563da8dd6806719c490e401d86322bd200acc650202040c0fc801d002a405c8998f630346067c1b786eb052e3edc1db90b1084d0056019801d193a040408181f9000642341db85210a4601540c8836f002a26ac130807312c63da41d6809080ab44cc00e4033803a44cc0198101003a0dbc846852524cd00ce0fc81910296327484685210065013e2f887e4803b26b400e40338dee092a00ec03b006641ac0b582eb028a015427480770422007402788fb15521dd457d404f862a00ca00ec1f900e600cc7f2860b009e0c54175803b006641ac0b5814500aa01dc274810102062a8c57186250efa087c0dc816920f200740458ad90ba2023440d91f915d6239487e8655089614b429282a0811b2a8c1c381bf052619c45648aeb01963c24249404f8066182c0fc8073007613a403b82eb02d6051402a8fe520d60c54275804f11e2189488988d7070e0404081821f037205a483c801d011623bc2e8808d0d3a1fb40ec408d8cd619c433988f3036e23a2027c03b09d201dc175849902d6051402a8033062a13ac305861b0202040c07881f51a6e2f9c69d87db068e19ac3e0847b05b610c4030804f05a204b488e81b920f202340458176836f195478480ca80672fb4019404f83f2013c00e403382d60bac0a2805509d201dc01d861b07b23c0c0198e4505ce39fa019c033020607e40d18191036e109c3aa8d6685d705ac0398c9d05030edc1f6407789d205ac039803b0c363274117813305023c3410c803305d60f1c2688077084a243c57e8ab30aae0b9c41244258c1e155a1e3caf7062a2c7a03bc2eb050213a40398f0d09320864108803b09a201dc584890f15fa2acc30b8d1e80ef00ec274828100e63c3424c81010206087c0dc82eb09a241e40458077003a00cc092861b193a03c40fc817b062a183c47d85a11fca07d42ba8cad09ba109429592a085d713a4140821f20f201dc0398f0d003a00cc24c816b0076186c64e80f102f615841e384d105d618442d085751a5e07de0fb81f511f115d62d6857485d70c54305821f003a00cc24c85a1043e41e403b8c9d01e205ec2be88c309d60baa2d0c5ad06d915f62d68bcd06da2c322bacbcd16190f1e3088909007601cc0b584e904220a0478682190066087c00e907900ee040c0dc808b0ac2029430d81f902f63f942ba8b0515ea2ab481883610e1a3dcc3c583c68aeb41ac18a887b10f22a8c56c8ae30c4a15d42da8a6c8aeb228424c857519c209cc58683d91a1515d62e880c110121a243bb877b0ce219b440987b92112193a2b0c61b193a08bc09986110aaf35d46c18cc5008214cc7c183d91ae50a06274816b00e600ec64e80f103f2444c3be8fe503ea13444af85570c2213ac8bd8cad0fae1f741d88f731e420fb40a2805509ee0a046498f248503444c05582111e4a00b413982808aaf358c1808315158905ae03981f91fca05aa274c073193a092a0b5c073193a4064125405580aa05aa268c71914fd127e38d84d0876b0dac274414d893e0ed2091c123029914d629a89ea8a7b150c2ba440f805a02640f38f6084e3088c2ff418f8746063a04ec27101390e2e38d838a825b0b44207812c8a3b14746f78dcf08b2378228ed1d908e64962282c8cf060e22fa281c50314590d3e1a7880e8a072814281899d09da28c4281899d100a22e2281ca310a0622e42758c6114090d6630883588a0700ec51a437786f200ec1bb445188a239ac73884531ca114061dc8b2b12f913fe315902889ef13dc18a8a9689ef2a4c1838aa689ab249418989d889a7) (ReplayFast.packedGroup 6 0x26346ab4295a5520a52105c20b12360c0448b420b86260c144e3417784160c6c26a402587ca0fa458883e9004a0f9419440258a7a0fa4158817700490ac61f280ec804b15041f283d107d20f6c1aa830305de0ac4012835905ee336c1738e0e86b33b5c68682e78a76382c17342f7a2361dac39d879b120a2c5c68940258a820d5417b83e507a20fa41ed830305de0ac46c58ccf1bd63754012911a86070bbc1588d071d6e382488d876b0e7624146e582f785ee186401d8c3885ef0bdc87d830300763ea21aac3e507d20f6c1e8892b02ee0ac48488a57005a397473a8dfb19d604f4727804313dd0ac6158889a868b128461043038c321ccc18143418cfe438a198c0fd1c490c0e2558f1285d71b5c6ae40c7815a031a173c1391f050b6e0f78808853f0a7c3319273099a3f9a168c1f5221504a62c58128859b00547e542b38d9e1b642f142a98d1a108a152c1e5130a0d12091c6a9093d01b600a81f902464a7c0368b8a85131c6c2c3926e84e301cc0c44261824e067a12fc015168d08fe00a82b28457321c152416b8e3e05aa110c6e7073506ce12f82211ca1062600a815282ef06cc1db909102ee2e5c03885f7035d05de2c5917f0d6223720b7c99f1d7d05565008929140e05344fc4033945600cc501414d8c2219cc1aa8c34806700cc49a814d058e0c4c50f87d91eda22dc1b483590636055450d850302ee266a0aac4f1013246c20a6c033126a05341898a1e829b28cc0a6803b133628ac2768033116622dc1a3837114360e240c4414d946600ec4cd8033126a0f5c1b38a02806705544cd823f045628ac0a68a29116e00cc50f816f146619c4130850306c24592130c15500de266a0b7c15504c100ce019907d146500ce515814d1452137c45b81f52036140c3b887d90fda00cc025414d82aa266c0b7827109ea0532138c155133600ec519822b868e09c450f8223045509c61a38155133628ac45b836f143619cc8b2806f0a0508ae0aa899b145600ec51984eb208d055645b81e70456140c0aa8a1b145613b43b884d30fb1055611585030c1e03fc0aa8a27093a22dc0f38a2b11b613b43b883150fb61f6450f87c10fda11ec94a8431086628cc51482a90f1108ae1158155144e28ac24d88b704e228cc385836b215a18441448a29245e10c4154d0670db20fbc87b8a2484e308ac0aa8a271456126c94082cc845705545138a2b093613b450d80ff04562c6c50f4155916e079c51584ed04e228cc0aa85030ee20c543ec8a1f1eda1c740fe8a4f1922286a0aac8b703ce28ac276827114660aa40aa82cd89da287c6958a02855328ac45b84a70a060554604871b0c6642bc5128a1f08420ee405687190b8e2f0a138ca2b0e1613b409388b703ce0dac1388503215e0ee451280ad17862ffc36c87d90fda3052144cbfb0f7e2082138c61101fe0dac27688b703ce1dc418387db14261e0c31f87f680df005403742618076266a11fc03b146508ae8048f6f202507662e6871521ed073e46a8a9b055223aa0dac037131600544bb419f802a488a0a7c015029d0236374808c828f0f9c0a3819f032239dc1ee83d31cae398c2a881b51aaa00a411586f4836b0f74001841b0599067e12486651dea39f40168223036e08bc03982451fb2384423f8fad07a6345476d82ad0f4d06462ee8185805a06da0a3c147076e3b4a0a3c249028e39fc0018d8500523bf411f83e707a63bdc1c78edc828f0f9c1db846e81eb173c82b40519ede401a025c05112960c6c0258a7d00a2252c54384a302322a340c2871f028e016c07a8a8f032229841b8819f09ba13cc54181610da23fbc3ed87d70f8e1f3c081419f8d02016c028894b009629f4363861301fa04241a0844716be2a0a0c8ca8d028e016c0af8383030a012c53e805112962a1c0f8811906a60c1418b8a55140643844668a45015613b41818f9082bb07c42878f6f08c503d6546814700b606140258a7d00a2252c54384a317f613bc3ec8f6d08c629840258a7d00a2252c2518bfb0fb23db43eb8f730fb61d4c277871f03e204640db886710ca03dc1da836b2202050c0c58a8301ea0c1418b81bd02ba00843458a5514061c0c870858b0b8e46444668a45050a1814080859517cd051e0c2871f028e3c5c5304147830a01444a58a8703222a3c0a38673060a0c5c52a8a030b163f342ea41919f1a06120a3c18503f6051a0c2c191030a067c537419194de012c53e805112962a1c25181b71fc2061401d84eb151d0616543805b09da29bc0258a7d00a2252c25181b7030a3f82028c05100b60644543804b14fa126c0db81d9009629f4028805b150e126c0da836f06ea29845ba8a8e836b012c53e805100b62a1c24d88cd20362a34312881d0fb61f5c3e387cf036a13d454181cf09f22a3a0e7c433093613ac24341b5a0362a345438015009629f415d814d14c205bc0da8a8280a3014454788cd03ce012c53e8a8709da126c28687d91eda073c0fe8a4f252629820e7c04b14fa2a1c24d817b036e06141984051950e2ffc3ec87ed0fb61f04385804b14fa126c27888cd01fe18443c491290b1211f433780970a31012e543804b00b6098453789f100a2252c0e7830114a90986028894b04c22c6c546426180a2252c07f826109da156c253860f0fb61f0423d84311f45098631f863314aa0c1c546404b8076)) (q (ReplayFast.packedGroup 6 0x4a741158ec10432072c1cf8491075e116c5348a67096a29ac4d485cd0c5a1312115c02d036e0ab42d682af171a2904524927903ea0d1c04441a78a5231142a3852f0b3e05c48fb81a7096210648b441a78a5231142a3852f184a00b4009917f0455032e0b883e7005a232c009888b03e206dc38a8071044605c424c8547034e016c07c84ed1fde1f647b680cb05860d1c0c389e711910b0e016920f17da00041c988c2830f19fc2a383470d6e1b040c3825502b22e1426b859f07e9032e0b88499005a06dc46587150026222c0f881a700b63fbc3ec87ed0b5a171458588d10b3e30c446082c31192032c5ef9067068e112c35284b1119d0b0e0b88499005a06dc46587151fde1f643f687d70f9e004c44580f90b5a2e4417991f9118e0d1c30284b105ad069e01685ad0076171458588d1184a232404483471aa62fb40d3855e802700b40db822302e212642d684b7096601cc2a382c3119e232c463870f0c4a0cd42948c450b8a23443048013184a13944644013805a16b402d8013134e0d1c8994335a51200b4178cee1119d0b0e111807302e212dc01682f1055e124415a82c30076016c27683350b060874125433580e2004c3b384190c1e10746bf401380260aba161c547096e14a462285c516161c842ce90d105850bc60168171096e44cc7c0871d190e31142948347005a06dc24c85ad05e23b143b28b8c85e3088c03980138a8e004c5f6858482e30edc19a822302e22fb45b8417185e2106419c803702e10ce6763817085e30cd45f6841918fa088c178802d0076322c02d849116de12ba19ac419082a313c84881b285e342445b841238b86048c19c41d78ca600ec25b81090c2a184c1ec83e707ca1c6c34689a10d5610641d58fb103ae4a8c10682f083af175c1ab858f0836075c15791cd14420ed46d542f1844602dc6d58da9198e36743bf8d86829b05344df418d806e06320ffc387015607fa158c1f3114d051e0a3812e839f0d440e780ff0ae5093e0248cfb05aa1054680404985e20004127833505e2000443182b10a960b740248cf50bf2077430e803b078647321c1c07d22be05ec1a0c5930f2a1e643cf87fd07f230cc25d89e0866b0bc4000846d19f90bc65f68d0105ab0ac4097819119c50ac61f28c9d000233f41ed846d19f50a561788043157d093e1748d02846b0e847f58c42832b310c3cb87f1028e065467e864d0a2a17746714195826614cc0a981471c3a11340ca422d88d6391a0cace3f076211ac919824f1649051e121856712b2338a051cffb20fd027e72b86951ca1020e7cb85251f320edc01a81950006260404f8245045a00ec051898d121a0d04041814711120b547d6844f1ea9051e041822d013e3e5c2929153000626040a382b10601020e04f8035045a00ec0518083121a3e5c29290b522a6000c4c0855f028e0ac417482df1b6606446da422d9f32027c1228f970a46454c01a8981045a08d419a8147219a0a541aacec50c16133a19ac09f045a08d4038802d1f32091401a8ead055e3c941eb90fb21c908d685a898107ce1992116c98100060edc11a409f9f2e14847cc83b7216a00d400189810706027c11a41a58dce011c1bb409f866a00b411681a5013e35041aa82af095e086418284671a710d56016926106de011c3748a5714223cd4480422d80e200b40db809306fa028c4c1805b179e2e34762822d09de17548f684cf06360d521c1cf970a4a14847cc83b722a600d400189810076028c01d808313060cd420d8b231fce2f3c11683831d9640da1c1c71d0562388a184c3830e7d08962998021061104be112800107fa3a64097846d1d4d04be21183fd1d3210946b28401192a1d1c2128d6508063a8403e8e43025e0f9c67f44258836108e75583fd1d320894239800088030894757841900023aac1fe84731d310ff61ec82251d4e000420984691d550896212842307fa3abc67f80031aca00841178e43005a030421e8eab044a3a842008ab71d3108960018d650b26035c11287471d4a200412788151d6110f60018d65087a104c74c443d99fe0304016853b0806373475043fd884608bc2128cff087a000c6b28e430182105474c84051d4201f409787410e6e15dc1fe83cf1d3d10962128423a04e108c7584425884a42cc7574425884a091470280031aca08bc1db8e9907a601cc6218e9f18721e5402185551d063cb46bb443d88323aaa212c3e71c86354c1db8e991d4e109412784531d491096332859b0569108e21182e90001108e16f81b51d050ff62328ea687af2fdc10743d1805a38cc6a182731c290f3601683cc878b01cc11141dfa172077a103c387040d02e66ca80b8822b00541e241138226045439643c78c4e074a1ddcad312590bde25482f6876b102c6ce43ad807627621d1c8d3060a2f14525438f94e60c4c4a7423b84762642112c593044a035a1c4c4bd1b4909de69185271539041e31c8b1304ed041638b848314e10376083810501ba12e21c1c5930aa20e8c299876300820e8c3cf8723087a4a1c90643698a4242321acc14113290d5649d8b4311150ca682287b720510c0e05582ad0f790c0617482df1b310bde275861123520b1a0e7c1cf15323a540e78aca835300540d442a381fa0a8a14fc71b053d0b9e89983b71d720ff46e241638096133c0b182ad12760c3c51b42b18076) (ReplayFast.packedGroup 6 0xd7c1b38353037214343ed87d70f8e1f043da87cf062e0c1423e847b0862073c5528a9915262a741948b2b07de0ee48338b2d1542040c54f41cf886214343eb87b5021202ac0eb82ad039e239c56d842f212a0ee41f78b2d20ce3fb20ebc0ab0a1a1f7479087d71ee62024958809709fa40d402541b98d1a181401d84dd023e18543098fb101d2074405980f906be0d2c07e810909e60c341f181d703722b8a0ebc4f315d610cc0eb8ddc81f3069c105835101fa14343ed87d70fba1f043da8f2108fa0c4c4e789d7137209dc5c090a718421da2059c1d101d2184c30a811f1f62171c26e803b0c0a05440598313114902ce0d380fd06be23d447b86ef11ae23bc38a850d060a02cc3ed87d711c22f0c3e087b5077211ec216843107de419c59680f911e5074601d81d1110e0d9c44541d181d2184c30a811f1f62171c26e803b0c8607444908923122a24740fa850d0e2a0c0c5a18c4b01560ab45e18f5f00423f04299904e83a303a43098615023e3ec435f835303a225e4420884312a625a40cf897a83a30d9c02583670c26185408f8fb11276137408f836701d2171c3218949055a02b40f3871518de0c0c5a1909b209e2f0c299872a8257088c855803281d307941a9836706be00ec0a884490c26185408f8fb10d7e1374074820712e103a60f2835f02a20f2c24c803b0c26185408f86bf09520d2c0e88a1d05fe03a409585a51fea453c489420792de224c4a8883d107e259c38a823283cb054424c803b0c26185408f8fb10d561afc26e835103a2081c11c891b106620d44438921122a0d7427f81e4847312a4105c31313a9081e49184a913d90746117874882a31afc93c411f8d7e047c38d839a823f00ec34d86150d561c6c21091d10c661d1438186bf0c2600ec15b80e9049a16ac12e9221055e047c1b389e51f8a082c0e881c72122054208fc05b147626a446181e9149629a453580ab023e058412c82070fa2435a119c57b0a21079601d839100261c6c0f284a90466411c26e902484670d241af891883cb00ec7ae834906be0c4c48c41db84720a520e6c0fd05ed070e25990d4836f12dc13841ab824612ba03ac01500e9069e09982a4833f308420b40e784be07e427a801520b648940738187876e207a0b8c0a1033d048e0d5802d030e05c494482230246474c10c8f2482e305c4899845b056a182c0c38223005a124425381a7002a07e403980ca834f116c016805b083e07a41658191025d05c60b88499034d05c60168123044605c42488a8921c246220b8c171034f048c038822300e62dc44b18037002a0a5c1be837b04b628520b8c1a702e20d1c0918187044600b40398cb123a6321c10c80830a0a07d45f3819105c5069e01681230446116c54890e1060e29620b8c4dd044600b4277805b010606a2091c2af005a088c0258b8d251244cc1a38b1b034e1264039817100b6048c7628bfb0fb21fb427784cf06aa2ebc7da819105d505c61578b1b099e00b4025801523da05c20d3c1a703fa0aba0d3c18704460f144b18f9d02a6092c2bf83690ded061e1f2920882e300b42828307055a28da09bc385078d048e0f581e71195005e00b92b082374a9c35c82b1086903e621988f08197234c8f28f2481333fcc8f840898c9609e2009c171002602241db809908323aea04cc5450385022608d80f90832004c1db808902e216b420e83e507ce0f3c0918099120e23f42e680cb254e23d41b192ac824716b46a38d51197e352412186ec823703e401d85ad114e27b408d89d513ba125c0e640f981f2046c0098089007605c424c812313ae0d747ae4123802605c41f2803b01f2046c35c85c1093216b42938d6f139e048c18a89de8237106400983b7019503e620e8013011205c420c83b7007612642768c011a9e026408d8137112603e40848da6823707ac24c85ad251223dc29388ee81971c747c08136811302240b884990096232c01d805b0b5a07ac00985271189022601d805b0096004c0b884990b5a022409980cb23e21f74401841507ce0f3c2ef841909da33b4728811b1cbd032e0258171011212dc544870f096629ec00984990b5a0edc20c85c10b8629dc8fa88070f8e032c21b84310466468c1508a52819705c425b8c8b158244441504089802610540448419019604de01d8c8b03b5032e2208a6c811305c424c804b0076016c0f385ad0026413c37185270e2a022407c84ed0296032c05d8187026e1e820c3c03b00b605640b08a75080a46da065c829037a0b42044c05b03ce12644a485271285004e0b88499005a088c03881b70026032c16082ad011200ec02d81e5058647c427681a70fb23db416b84af239a061a16bc499005a06dc8f887d91eda069c33f803b00b613b41608071044603e40c38071005a0e8a0c3d20f07ce061a161ca6d14862524870822b860a294a0d3c02d036e0ab41608223034e251c5208a6b21c20c1452841a7893200b40db91f10fae1f3c3ed87c70076016c1608223034e483c15784af020629a42588e970bc9069e01681b70e2a016c1a391cd05f9022601681b701960ab40098171093216b485981a7045612e48bf82d7068e0b0c5c68a41149207d404442c3805a088c2d68e97218a00b40fa82c305e60c3c528808914b10bce542808915210b0e4a78089128d08ae1118547005a06dc16084990962)))) (q (q (q (ReplayFast.packedGroup 6 0x8c41044045805a1264008902f020e004401684990026008c117813b006e0fb41dc8ecd0282395c6a384a5079a394c323827307ae03e428a87ef0f3e01146fc823b0e5202ec13e8157011e2d5c725404587da19a46a5804481f300b424c80130046395c32380e10b66352c4ca80f902fd0506008802d028211ac73e4045808a43b20a0c011005a004c0118ecd0fc21e5c3f88b7d005a004c01185b3093203840168d4b20ea0d6209dc02d023f139c1094011820e1264070802d212242dc2a58d250026008c44a83b71a7e3b3c6638d9d002214ec1d9879d0e7a04ec1f6811f049630a42b28b9f2366326208fd09104f6000444a90b7023e0df209dc02d048e3cf46c3411f8c3604a46144107820e03c424c83b7005a44fa083c0e108ae11b42a5802d076e187c2fb8e4c81d303c4070802d076e16ec0ee82dd0275038607480f1005a0384072c2e9005503860748895076e42dc4c0854b041e003c08386bf0d6a038435686bd084e095407282dd07a103967ef85f30bee03945cc410793020034074803b005a483c172919b199a05da074c03b0212047c006803b005a2604074914b1392322c0c0817681d3047c2a5820f001e260485b8895020e34b400091030d6a095435a854b041e003c00690b903be099477f837101d23c4a08fc02d005638641808083002604846964113879e44fa083c02d004609ec4c08d24817b047c143409d8e2a48dc3ee88031e421f5c3c28f730fc6058427181f5070e173c05581ff050e3e3c05e83031ebe43fc637803d0aa601ec04b85330226027207cc1cf026600ec0e8831315fa2a4418b85fd060a2b148708ab3163e2c840f68133184212640838141161203e45e941d1807649840e8831315ed074693081cf00760c4c0e883170952288c2c58afb23e21f5c3ee8f731e42075c02b83dd07ce0f4c0628e4f1ce6314472e41d78b162bec3e1929d1ffa2aa20e8c3130076498438341cf8076243c930803b062623ea0dccbff0fba200c79084ef0e121734056910d16322f0c7bc91f5012e26c20d8ccf30d2a33b20cdce630d2a397a0ccc69b00b629c41a9836b14c61c04548417f952227cc487410f860200ae70c817d03620b140cc8347076e395c0878e7d0a6e084c0418e1f0b2a16b472b802b1aaa0db40cd807b08161464586867302fe0cac78a8fa483631634109419b9cae00ac6aa80ff0b31066610981210b19043e087824919e60edc72b8213045e091c7008139007e004c4f7802282fb004c011413b9c5638b42308d9881d7087429740dd84f632fa034d13301b9008e0118069036a38ca034c06905be39fa034d0910047066c67880691cea008c12183e51cf5008e0348e75076e36ac0cd8cf10272008c0cc879d0e7a46041e78e6080d306c403483c91cc101a66d5817d087203ac73d819b19e201041dc849902a636ac09c813b0e6a1c940dc91451032153c6ff82470a7a01a449841b988fe12047368dab08960b7471940eb877212646d5819b19e204e4011856705f2090c8c0916d0a620dfc39a8e7f0e4a451c918847f1cda17dc8c6890b08260f7c07584d91d863e9c26d419b876e36ac0cd817d1ce9066e1f0819a836339542368daa83373d041178e551b560fac73d82451bfe0f54730819b0ed61e6c0cc419b83b6446c71982ef0362118473641999caa36ac01583e51cf60dfc1d9417d88da39520b9c00d074d032605480c882b7003414f41578ba241848cb828482a30df420f824e81bb49e41cd86e901b9048619782d302422fdc10490e106ed045e00686648203162c140407f80fe04049594113822e08145a081130ed504060558100823f00fc04e410182be056c080409d8b2a01ec010806524be1cd439c8f450ec60274164865a8207003416c40f987723292074c52f059e12aa059c0a50131021e006871b1411013e1e68d2d08ee0db201cc00d0e361b0c8f7838a803f007c00680130511007e00f803b0446003400984b709622f840848f930985007e006801317c247bc32f400d8e36021c0068013003e47bc364401f801a0f9404380390446007c7c981b2803f00341f28039044619440cc86130c2a3ec438d86ad0ab23d94009808700763c6c01b83b702e6007a01cc58b0019007e2568450801b185410780f9001a00e400f86310c66194c1d4401f816600dc01c80870332007c03881b2803f184c30a80b303323ec435680e10d7a00d401b8039003e004400780f9010e00ec38d86430932109c7b285a30aba2e642a784b1231a147426b91311fba099c85b822f18b60bec0cd80e91b9237446e38daf009e364a059c039001e00d4043871b00261384364408781661aac35f86130c2a00ec04384990e8a12dc7d88109000203a655a924f05ea0cc461091cc810f03a404383e92249021e30980e9224a021c07640e98d561c6c21085090c6603e40748413185103a6355871b084218cc05986bf044613cc20980e881f3185420840e992162c92059c0b3023e1304074861502ad03a605983b70d7e184c30a811f1f621aec01d864301d213041148223044e106c2018a2101f2040c0a884a500b5054623680251ce637ec10684fc820708dc0be846d1a9903e65108dab1b3a3684692853b076601f413d834081d312dc059c1510166074401d81a701fa03a43098615023e3ec42e386bf09ba1814321868d01f2) (ReplayFast.packedGroup 6 0x25d44a7802d18421b7c4ad857121c224e2045c025094e183c321803b060e245c0bb8923110e016c0168c210dbe24542b890e11221009627681eb0ab61f647b68a4f060e1f7479080ff01160094448840f127d022e447840f12790096321860f02f6042407f82130c3613b42538025011637bc6f484f309720f3c42f408b8ab61f7479087d91eda03fc276808b1132103c025408b8ab61f7479087d91eda183c276871103d6129c07f8cad0742190c0bd81090426186c18a80130ae2022c1b886e50a7e222c41b80910466438449d408b9282103c449400983ea0c7438a90291686022c61387d70fba1f7c046834d06163dcc401800881930ab42e7877b101a20242f182110ace030e021824a810316bc04587150ec21d7c39e8f310102443416880a707ed020681487dd10063c843eb87b503ea025c0408b2b17ba46047bc40b1801a09fa057c0f318b902362e787d70fba3dcc790880310121e4c5eb82250bc1016600f837500b500be02c80c880131c542e78bd71a4615b4322802f0b2216f43fc8f451e5a023412b8009015e2afc143408d850a0a0c0588216811715a42e58ca08113164433886751ea101fe2b88f8280f7003495a40778b9e07cc38b839501ea0aac3c5853303de4aaa034c809007e01ec010807e809f00341c54049809e2bf447c8af915ea13ac81487dd10062b742e68048809f0eb457a8af90e2a013c0ac8179159a014e07f8cc2809f2be457a88f9236e0fbc56e84ed0651012659f8a70808722541f38013049219940278f4100e60f4c02382490cca41d4024828f0002012c0c88245045e0edc59b8bbb14b63b5470680430106022462187951e5a085410b827d05de058a027cf41009e0f9c12486650026015c03980010096233c544894d166e016c45484ed02960e2415a8eed081a0122027c3e7049219941db80131982015c0bd8f4100e6000401d804b119e2a44544894d166e1c2416384eb03ea1f747908a79015a3de40ec80c3063e296a024c001048a0e64134839b039202340b140478002234a018c0010095004600a8324801f14b422283fe800300440008003001e03c401840459aa601a2008c001005a42440da81d4801f2fb4000c0130002020c0168e19130200060168023001e000402283cf002100060168023001e000402380110092013c13d83e7197d013e0248011005a008c1f382d48093004401680230082012409c8053009e04ba029c13900920104008802d00461234027c5331f060f642524001805a000413d8d248093015c49b8146808f0f940084045805a352413d8e38801f01140078048808b34b4090802d001e0c04109403180220f940189091001d00c60278011005a008c1db8031008e423463281b5028a052400a852317a21bfc022836d05be0f42023c02d004600441db803102663b340278a211b52331c57f82431f82011a027c3e70021012601680f101c9003e007802d0a963e541db91c9035d011e1e78d9e801f004402483e5001a19640298f63008e49e40e3854b112a34fc104800f009e0dea029c0490022014c137854b0cb20f9444a90b7041e092c0078eff0e8a17cc2d480eb0d5d014e32c800d07ca225469f8379001e42dc1be816d009f092c2a581dd18da47f41468eff0be50126016802300220edc25b8005006101161458262802300b40228249009242440a9801101d23692024c045193a0114124802d02a6004459840458092011400881532122013c01683b70022004c01184a5020e35140ca812e809f0124022801102a60edc0c48f9d01da092c84685210a46013c6f18f59036a12144f4404f809201140088153211a14942909091076e110c4b18f9d01da092c10d82190c42013c34c83a8809f03b4125802d076e00440c48f9d02a607f41bb888907da096c02980e308aa11ac64f4049808a00440398f40808b00b46a680450026008c1398e1b00920edc73b8e4f189e117c89f82df036a14e47164049805a42446d2812105ba38ba022c02d02fa00b462f40318b5a013c07c804f006200b423880cf011601dc1f38045009101de027803108e2033c2018076819f00b46a7804504f6390203bc04f006200b476685ad084e033c03b840d005a06d43428d42819f00b42468045025d01de0458be90f2a1e5c3cf87f100ed022e008802d1a9a09ec2068e3e80ef17ac101802d079e01dc29a8d4880ef0384016827b00ee103471d40778b26304411a84bb0aa213ec0d18e38809f00c40168ecd0b5a01dc81b8f55009e022c13d8c7316d6033c23b8d99040617ac2018da10226164c6cf85510469033e2d68031005a3d54027808b04f631cc5b5913f07ce40dc03b8ecd1b3a339471582030bd6033c201808b1442392c08983a50b2601f45798e48809300b406e804881f300b42528045806e03e2018c02d1d9a16b41b68d551cae09ec7238045006e00c41098f5519e62dac3f080610f2a080c0678cf31aaa40dc72b83a10052044c2018e6316b2399a022c02d1aaa09ec723804501f310348a08436808b00b40154011802212640168013008a3d0412480311fb60edc1179075005a047c07c8e57079a0f5c16f8e2a81f300b407c802d005211ac73e84fd1c01047e01684a5045a041e016802304f603e62358d54808b01142a183b7005a0044083908d023d01160088107093200b41db804518ca)) (q (ReplayFast.packedGroup 6 0x1f3c15384c703760acc33a85970ade15ac04483be814f029c024802715da01bc070908304d6088c56b80e718d1029e03780e12106009c08d804904d6143c3ee88031e421f5c3e787b5003a088c06e8001014e275c42580af139e429c63491f516322cac02ec3f100ba038a057c9d70ce2132c19d81bd086210cc44289d12472246a053c02701c20124135801d014e13ec11184b71ce1029e0709083004e046c024826b0a1e1f5c3e7881723aa01bc3ee8f210f6a088c06e8b910876017c4b8883d12d6429c6348b1916560fc404b818e80bf088c02f814b025a04aa037c0e12106009c08d804904d6143c3ec87ed11f623cc45286710f11009e00088c3004e00045394027809203842b18049000229ac06380e1210603848f887dd1e42037400e82230002009c04990a714cd009e0fa91f10fba3c8401787d70f9e05ec05781bd0382029c056902d10ee21d4013806f12d5009e8f887db0ea607d402f81430812009c0688c5c815f47c43ee8f210fae1f3c3da81f502f60264168888500ae0174057883d12d607642938b1916560fc4071c30922bd031e02480e1003a23dc57d8aed03ea44bc3ee8f2115b602b409589af12e1012600088c30092037402f80e101ca420c11180e3018e25aa071c04901c203a407280570446038c4eb8017015a273a071c01d01c612dc0b840e981ca038411180e915f623ec00b80ad15bd03a611180e101ca0334886800114cd039e0748b1881cb038484180e70092033401084bb0446000407589d701ca273a075c0010096039c066811b09760384841822301ba00040758adf0b9a43dc2938c2b0b2630442b78f3681d7038402480cd0446000427780e91632299a074c24301b9039e024809300ae038411180dd0002038c461817b004212ec841805f12e225ac072c1f50b9a43dc29383f31821038e00e80af896e053c0734049819a088c0708001210631a4533401d8092007406e404981ba039419080e301ca07c40998f7d19721f7479087db0ea603740008223009221f443f88f9005e2bbc02f888509be03140e080a7029602bc0a140e581c6037400080e501d2088c024887d10fe23e40fb8aef09be40a43eb87b501e615bc2b580eb01ea2b9c56e80898866137c81487dd1e4200bc40187d70f9e1c547bc90a7065247d402e807d01120a9c264816518b903d647c84b317a6375c56e40eb81ba038c07280e904461c5447c804915de137c81480f30ad615bc3ee88030fae1ed43ed87c710fe21f40008ab9070a03ac573812709662b742e68b2b077212548fa808907f503ce47c804915de137c58c8adc81d7126c94540e981d203ac27584ed11f600ec45240eb81c623bc2e684a701ba15c4111833681d3038c06e800103ea0afc2b884a723e23ba461586df0fba17242e586090c1a181c4018d7b10ee21d47a840e581c603740008f7d12e6013441e82bd107e47c42b887dd18561b7c40185c90b96181c304860d1ea235ea071caf906320372070c00114d902be07d80ae819b000446140bb8176081409a80cd18e9037600089fa809f19f48f840478026000402583e5008e013c00f800d013613741a389a307c6309c067c831128102de2c588d2811f0dc400f408d81fe0aa2045cbdf011e4882042cd5905be361201ed25f007a0104244407f966a00d60418d53121a00d40428221068501860268833106a022c490404d8002222a012c60f0c86013403f8025011a112c16e803b0c360182046c0250c8601fc25c804d01e200ec30d8186804b013401284a70e22221c491831523e22d8c3ef8319057202dc87080c9122901fe01284a7011a01fc443892323e21f5c3da8307122e2cb41dc8b2b123901fe01d807e811b01fc01d807f009a009418a8b63060e245c91d80130dca1c04279830c80ff009430780cf011a1f643ee87ed100601fc49389230d3e016a045c19f122901fe07080e30c063cd402680f100fe13d415d407f8c86183c253804d0c360384067808d0fb60c1c04580e30c063cd4345863f0f8210c43908f570b8e01fc23c84eb01b901fe0788013094e1c441d8858109ea46bc56183ef0a7643dc4bd807f079e3bc203fc58107622f4c1f38ed91a360f94020807f0f19038e1838f2f0115038623a83070115023625381f523e249c44c9408b911e25844b284eb18c224f2026c4a70c1e023402681830ee21f6c3eb87c10f6a11ec18384310116038418a889281c30c544ae8971165a0ee4595896a81bb0c544ba408b8c86022c02684a70972183c30d8213021202340c187710fb61f0423d84310e2232b41d88b6103463aa40098ef7034235f413d802501c50136045804d019f2274046860f094e1c4444c850b0fb21f743f688030d3e222a026c60f094e02340fa87710fb60c1c026896101161f0423d84310c86186c1098109019e068c23a86430116186c070404d811a0c1c06e8c61127a023406e8c610c1e129c0fa87710fb61f0423d84310fae1ed43888cad0c86022c30d82131b2a042401280cf0342038c25c8131165a064c1dc804d16560c64870892e81c70ec40098ef704da00a42018edf192a1d1c8af40dd8c1e129c04681f50ee21f6c3e0847b08620c1c3eb87b50c86022c30d82130212259406781a301ba038625c82e681bb140459640cf9de211d425c408d8c1e022c25384eb113a264c1838965062a) (ReplayFast.packedGroup 6 0x1c2c02a805d23e2413c29387db0fb21f7436c87c70fda3c8440185df00ce024c95880c50152015c00d8065059a1cd409380010e4a28dc51f8b5520c5019e03681a9068e1a8a031c00f001612641384061814a1d0c2c2849900ae026202ec00f001601542d98307146d015600a812523da0cfc02b806b093202ca012c31b00490126000893a808b048c016831b1275010602089c300aa07d40228049001e002c30484eb00ba20ac31289bd03860c6c48a405d89d6182425387d90fda27042ee863d17ce19cc1a389b722660c6c0304055808a270442481f500921f5c3ee87b50f9e3c8440180550c1213ac1dd85b313763de48538b2b208a008403e80e280ab1c2c50685e280932704007800b214a0dcc48a81c3137901164dc89c11c2e0e040fa870b094e182493884eb0cae0eec36f87d70c8a1a4c2ec81be80830104022804906662a92024c04500824814553887309de21c40fa836b0636469405185b10cda02041948a9c808b01040228c2d148e30b40fa84ef06d6028c33691a50b620c6c429885101020ca451e404595620c6c4ab800f001601cc1838029152901060c284ef20521f643f6861106d613bc38591290d42177436b802d104e291a007c22f001d00de0008a4280533d6400191ec803307d40f8804c801f00040058223001e291c00080190096290c51e84a71dd1006645e81f51485003e000800f00162c6c18b893a801f0074188800b800227d2003c93f06b6253a001c003008642345e88c64800731941db80070006048c08440038a0e004c0da90910006010c0038037002a042c0058697105a04bc170824f04821134042400b800e00dc1e780130006002c21381a3008a072c01b8015017208640d583050969002e01b80150216037c6ca91410006100c785908d0a460ffc89881a509ad001e0058029006e000c024868d076e0f3c009800723fa043465880190212003c4e9400780aa0dfc01180430362066c2a8804100ba001c04f405d8c920c6c7c18e5680ab008c021822f204e090c0d84049876e012401b8055002a3c9a02ac79100930f3c00180430052002c64e801300460dfc0248055047a1f4a02ac00b079e015472f8e4908b2396a02ac013004600a40218003079e0dfc02485d9008200a42a8801306fe090c02a8727000d0156014824300821544009837f0006008c0008bf91a8e393401080550fde1fd43f987250e761ff45aa914500ca018c2de86cd015a046409f851b00f1015601485352122395a024c0010a2e1ffc3fd879b0fe201546728e490486036a014cc9d036a38c464e82df212239f2005c4130006010c0098023193a00040058e531aa214ec02a802908063992005c413079e100c009837f0006010c01181970016017402a879500921c946738b551cb101767258ce51a8e39242c9807d0659002e0cb801306fe06d400180430046000402e8bf91c9633946a38e491c56164c010807d0aa20104214842b0406019c39f87f901ae457c7a385bd017e05ec2ed868d09f612ec60887b31e62002c3af80d501a617bc2f681c480cf080c02085510e4a1d8c03391470bce393423f8fc680bb000c0218013004601543cb80490fe2339c72c8551008201747339027045e1c9c2bc405d808614d4673405598861f8465f40498026008c2c981b50006010c00087950f321c943fe8c330d1a00a465f8d431a92080c2a891470ec611fc2f385eb0be247f47e38d7880531e743a38029070500be54481f5119d009e1578022803b0384066801d0446009c024802f00aa017403784df20521f5c3e787b5093607d4841808913a20a445744089a47242bc21883b916562b7c8ea89ce80df017407080cd003a088c0138049005e015426f90290fae1f3c3da84a909320f2c4ba891b23aa2d342188b2b07721f1202ec0e1019a00741118027009200bc02a84df20521f744018f210fae1f3c3da84a903ea420c06e800102f626bc4ba883d169a2cac1948b19214e3de402e91f480ab12ec0fa908319be12a424d897115ca48e4857843107722b6c28880ad0fae1f745638f2102c23de44eb8057047d00be07080cd03ea0124841802709320074111802f15f612a4275849b12e22b9485783b915b61444056919f0fb21f7436c87ed1e423de402b82610f12275a017c00101c2009c024805514e603340fa9083003a13ac24d85110fae1f743da8f21005e01bc1db8015004e126411184f50365015607080cd03ea01248418027003a02244ed84a909da126c4ba851115d21f5c857805515bd022607080cd004e00740008caf0fba3c84044802e80df2b5c570806f1655022624d8caf0fae1ed453490af07722cac533406f877242ba017c02701c203341118b4d0b9a13ac93680e1019a07d402490830a221f5c3da80dd044600bc01383cb08fe2d3482290a716322cac608856b0e5e0f0202fc3850c5a074a024c01d0002017c009804880bf007400f803b068e0034013849901c2088c000804b00b6056c38a82fd01e2104c89f40538e2a014a013c027003a007c01d811b01c2017c000805b09c614343ec8f6d068e443a02fc027003a004c0008049801a1c6c95a8a6a804f01bc0709083004e046c024826b0a1e1f7479087d70f6a007411180dd0002029c57d88831102276c578805f12ea022457490af07722cac56f40898fba3c8401788030fae))) (q (q (ReplayFast.packedGroup 6 0x5c00e800100b6007c0aa81fb02da00d403f81ad000601d40764017803e005c0008a06802f005c00088aa802f007c00b80011402225c0ce803320521f643f687db0f821e0c0bd816f235a03dc00d401d803a005a00fc017003e0076189801c803f007c0008a00803f000400f803b0026024437289f8803f00ec00080330e2a005c4d2805a802f00044944009800e000400582af0062005c346803b0026016c00f801d109a213c4558a01013a27fc33f80870a0613b4004401f802e040c00b8007003e00840008499111a01cc009802508ba1ba437886f90c6e009c7f39209091d009e2a480b507d9009615783c9036644fc359854b13690086157803b090a063484681b52122071c29189e903a9007e003803100020414005801f00220bc200fc00114da0c545444017800e0004007801f002d004600891f0803f01cc0fc81b7002a032a00bc007001e01cc01880010016016c0f48151083e0df400f802110ba230c42d801714d9008600580070062173c1578001180a1e2c7b98013004e16c40108809007e3e0c1db8e3680430ccc465401f800e107c0038031000223445398a8b04ea309a008c7df0191003e00081e0800f002c003803300022804494884d109e22ac58d8503001e007c503400f9636140c0009295007605d44fc8c3700b5001e0039289000e002c0008031009a0ab438e8013129220dc41c800f129a016403d809d128d003e0268031129220e441b800f007613b402d4007801600440268031000e00044a4894f106e20e44a6801f89d6003e2e782ad24da003c5a14017855a13bc00b835b0041001e00580110252001c00083470c8600c402689451292253c41b88390032005c02d836f127e19cc27587150b9e0ab49368303205240d42d887d70fbe3dcc02f82da802f1c5415680ab070e13bc5ff80210606005c16840078e3e00c4005804d055a02ac1c3839d203a078c000805b1292253c41b88390e2a13bc27f8f8900420c0c1688007002f1f5c0af8097012a02ec7ff4011963600c40088001151201cc01491888023004419181c30246002c00f8001002e1264138805b09de008446784a1118d00862e780ab24da0c0c5a190290b5e00843eb8f73050e0a1401f8faf20a2019200bc3230016048c01280ab03ea47c400b804f0132348c3eb85951f5e00847b98773080e0a1a012c03503860094017836f0006023402d402f918e01b4045805b215a2322012c0731eb2141200fc1c3024600041918a811522234425080ab03ea312c00b804f1a4614cc2ca876f1f5d004600585cf0386048c1c3801f0e2a00440128001150221b4548886f11a2189425080ab03ea0dcc00b804f01321f5c1288021037e00f4193811d0409009656a8a6511da0d1456840118016007c38a85cf0386048c1c380110002215c52e88591182298c2508373015607d400b86250fae348c0df8691001d00460058001004a01cc0e1803700b600541668fdd005e13740508010805f223433987150b9e01040fa802f117e04dc3ef8ea280830b3408887150b9e048c94b87d70fc63dcc14980410156005c027830303fe024c100825300d2059c08a84f510c1010647188ce806f1c54277835b02be00dc5b880f11ffd00de24c8c871671009603981fd024a47947ac82cd01e21264000805b04ea2fec0f58050803f173c03981c3003e0494166800100b609d45458a8914be29ec304870910d5007e0008d8e801f02ac2e7902918de0c0c3eb85330ad23dcc3c280bd1f1d002e005800f00b9006e2548611039a1e1c1828c1508fa19b4012400f803e006c1b88055001e2c6c020801f00360dbc1a38037127624544ab90690099010600d801f06de0c8c1a38037034e00e638584eb01fa0b1c2548611039a1e1c3ed87d921d232b418287831eda19b401291b100910096621879505da1e0406c401f803e002c02e401fa4f2003e02280368017002c18a8024801700c40208063001613ac1b08c268017002c01c801f00c601044ad84a900a5002e01c801f00c60104007800b006206dc83d8c2709d613b44e2406380ce00c402082c103e600e400f800f0016162c38b806300e6425c0db828101e20ee455789bf06ca0e342788bf3025e0d3c3c781bd0bb21ee42178aaa80cf010401c801f093212dc03180538062195c1b0831312b50106007800b0082014c0db83130099014e01c801f11be236445183650062003c005858b025e0ccc2ee9128808300e400f861111bd00e6020803900621c5c1a382c123ce1e3c3dc805300c70c4c4aa4053801e002c03984b702020ee45958aaa80730d1c007800b0b16004c0188041184e195c26e84eb09da1264254817312b606dc4e2401b8036000449d8b1b00d6006c000803900c6290a01cc93b1f1a41f402d83471486012c0af8052803700dc018813300ce1c54009806b001e002c2c5801b0072045c26e84990002057402c401b80aa00040378a4303f60e7c00d406f80d6069c0a6806b00621c24932406b800228e2033c6c5008b00940228063803601560008a48808b0c6c02240498002016a022c71d1f02012200dc01b0083000445e401b803600960008a468037009400d86c4804b006c0228041001e002c00a802500c2015427b405d800228ea02ac01503f2049403591e4804b0c54552401b808a01040128031001e002c031813303ea) (ReplayFast.packedGroup 5 0x400291331f02003400d800b16e2005402d80f10e0a0d1c58d812309de3ffc0de87bd00ae3dac446400b806200247c087050246003c008804305be002c0a985e91c5d006e0048001000a2c6c5449189002f00240398028801f048c0078e76801b00c400480051f021c7437587052266048c24c8003001a0044030800b003e006c658810e801b00240008003000a2c6c0918a8b1512182c658802a800b0004002851f000f00241de8016800b00040028b37006200240008005000e1c540088026800b00c40008009000a0e7c0e5801d004201c4156802500160034000830514b20a7408b4021800200740028021001b253c0068ed08043008c00ec0310012000400e871524c2016c0028499002247c400587d91eda00844a7808f24d624fa010c0090e3e0e6c1a3800100121c7c009830524c6296403d8a50803b0004004800512922a2c006830514a600741f28996800b000400480050042009e0058a56804300c40008005000e1c2459b8010800f00040138948800b00240188001000e1c2434692610e3e49e41cf805b06f6072c1cb802d17fe1f7c064800500e2007c21080210c5e2f8c641816a800b0024000802d24c2016c1cf81e30c86001c1178043000a00c400081b9128500b6004802f001600b2017c0310002252400382ad0047010c002c0050279001e0008009000e002c52b8009000200c40018007001600b40fa849922f61f647b680430d1a08bc009926124f2016c1bd8347010606740118071053600da011c0310012000493c8347076e010c0018013004616c41e791cd007200d2016c00104562522003c0010062126438480111292009c018800900021c2424c80110d1a25240218003045e498438f9279000e020c13a8cd100660a8a013c31b15110076545803b14a5003e2218d3e8013003c0048027241200740008027001200b40c4805b02a6004c091909120ea06645388a8909da411a00ec027001200b40a98005800a490a004c001004e04cc11783e523a612dc004801d1e4900b60398027804e00bc01680b6804f00bc013802d0186007401e402f800202dc061802f0422000402588d3214200f4332811705de00741c785cf0086424409e804d12822edc1b08076805f000446980470006030c000803d071e0074308802b0cb2152c017403d819e0c4c41d403b801a026a01bc0ff09da062c10f80c1091500d66638d9d0b6e367a003c27d000d002613e8008806709f40b4402f84fa0cf2013c27d055d002e870800a804b0a64005402184ba002a00fc2970015007610c800a80370cbc169400780b603dc0034017802e007400f800100b6006c1b781548037)) (q (ReplayFast.packedGroup 2 0x1401880090002498402d871f000601344658715002602c404784dd118203bc0ae4005801200049308003009a49e41a388cb003223441bd83230071000e001800b0e91000e0058005001200040018b1b1e8247b4499400b800200240028b1b1f021c74006801b0016003c54884a103862a02007c0310012) (ReplayFast.packedGroup 1 0x180010012001458d88cf209a00240008003000a2c6c00b8504800b0004001804d000a0c6c4674005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27230 : (runProg 6 (evenMask 217) (s27230,get4 s27230 0) p27230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h42 h82 h86 h88 h90 h100 h102 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5204 u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6366 u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7319 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4549,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1150,(R Z5407 u86 86),Z1150,Z1150⟩,⟨Z2191,Z6615,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z7578,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,(R (R Z4891 u72 72) u120 120),Z486,Z486⟩,⟨(R u28 (R u26 Z1395 26) 28),(R (R Z5828 u103 103) u112 112),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6837,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨Z690,(R Z5043 u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6072,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2682,Z7034,Z2682,Z2682⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,Z5266,Z952,Z952⟩,⟨(R u102 Z1968 102),Z6410,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7422,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4752 u72 72) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1186,Z5459,Z1186,Z1186⟩,⟨Z2248,Z6682,Z2248,Z2248⟩,⟨Z3200,Z7709,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),(R Z4917 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u28 Z1414 28),(R Z5872 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2525 113),Z6883,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z715,(R Z5073 u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R Z7087 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4089 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z5322 u86 86),Z989,Z989⟩,⟨Z2121,Z6539,Z2121,Z2121⟩,⟨Z3068,(R Z7518 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z365,(R (R Z4787 u72 72) u86 86),Z365,Z365⟩,⟨Z1202,(R Z5648 u112 112),Z1202,Z1202⟩,⟨Z2313,Z6720,Z2313,Z2313⟩,⟨Z3223,Z7759,Z3223,Z3223⟩⟩,⟨⟨(R u28 Z585 28),(R Z4941 u86 86),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨(R u113 Z2569 113),Z6944,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3373⟩,⟨⟨(R u15 Z735 15),(R Z5099 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z6163,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2787 102),Z7125,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3710⟩⟩,⟨⟨⟨Z162,(R Z4295 u86 86),Z162,Z162⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5360 u86 86) u120 120),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2145 42),Z6570,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3119 u92 92),(R Z7537 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4827 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1295 26),Z5738,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2351,Z6792,Z2351,Z2351⟩,⟨(R u63 Z3244 63),Z7817,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4988 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1513 26),Z6042,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2634 113),Z6986,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),Z5178,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1859 100),(R Z6296 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2883 u40 40),Z7160,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5211,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1955 102),(R Z6380 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 Z2977 42),Z7357,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4734 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z5413 u86 86) u112 112),Z1155,Z1155⟩,⟨Z2214,Z6623,Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4899 u72 72) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u28 Z1400 28),(R Z5837 u103 103),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6844,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z695,Z5049,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6087,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2689 100),Z7057,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u81 81),(R Z5304 u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1989,Z6440,Z1989,Z1989⟩,⟨(R u63 Z3030 63),(R Z7490 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4765 u72 72) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1190,Z5463,Z1190,Z1190⟩,⟨(R u42 Z2255 42),Z6692,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3208,Z7726,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4921 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,Z5955,Z1468,Z1468⟩,⟨(R u113 Z2530 113),Z6891,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨Z719,(R (R Z5080 u86 86) u103 103),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7092 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1012 82),(R Z5326 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2131 u106 106),Z6552,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u28 Z3086 28),(R Z7522 u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4794 u72 72) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1254,(R Z5659 u112 112),Z1254,Z1254⟩,⟨Z2318,Z6737,Z2318,Z2318⟩,⟨Z3227,Z7763,Z3227,Z3227⟩⟩,⟨⟨Z604,(R (R Z4948 u86 86) u112 112),Z604,Z604⟩,⟨(R u26 Z1501 26),Z6011,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2575 113),(R Z6950 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩,⟨⟨(R u79 Z743 79),Z5121,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6240 u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2808 63),Z7131,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3722⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4304 u86 86) u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1078,(R Z5367 u86 86),Z1078,Z1078⟩,⟨(R u42 Z2149 42),Z6584,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3123 u92 92),(R Z7552 u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4838 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 (R u26 Z1304 26) 28),Z5742,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2358,(R Z6800 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7839,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4994 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1518 26),(R Z6048 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2652,Z6991,Z2652,Z2652⟩,Z3501⟩,⟨⟨(R u15 Z761 15),(R Z5183 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6328,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2920 49),Z7164,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5243 u112 112),Z917,Z917⟩,⟨(R u102 Z1959 102),(R Z6388 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z7396,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z244,(R Z4739 u72 72),Z244,Z244⟩,⟨Z1174,(R Z5417 u86 86),Z1174,Z1174⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨Z3185,Z7631,Z3185,Z3185⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5859 u112 112),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R Z2478 u40 40),Z6873,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨Z703,(R Z5054 u120 120),Z703,Z703⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R u49 Z2705 49),Z7071,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z3988 u72 72) u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u28 Z975 28),(R Z5310 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2083,Z6522,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7498 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4772 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1194,(R Z5506 u120 120),Z1194,Z1194⟩,⟨(R u100 Z2276 100),Z6702,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3214,Z7731,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z4931,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,Z5970,Z1479,Z1479⟩,⟨Z2541,Z6898,Z2541,Z2541⟩,Z3327⟩,⟨⟨Z723,(R (R Z5085 u86 86) u120 120),Z723,Z723⟩,⟨Z1712,Z6147,Z1712,Z1712⟩,⟨Z2764,Z7102,Z2764,Z2764⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4253 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R Z5347 u86 86),Z1037,Z1037⟩,⟨(R u42 Z2137 42),Z6558,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3099,(R Z7527 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4798 u72 72) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5697,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z7767,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4955,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1505 26),Z6019,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2597 49),(R Z6956 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3408⟩,⟨⟨(R u79 Z747 79),Z5142,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6260,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2826 63),Z7135,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4325,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1085,(R Z5371 u86 86),Z1085,Z1085⟩,⟨(R u42 Z2153 42),Z6591,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3127 63),(R Z7557 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4853 u72 72),Z459,Z459⟩,⟨(R u28 Z1343 28),Z5746,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u42 Z2367 42),(R Z6804 u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),Z7845,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5009 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z6062,Z1530,Z1530⟩,⟨Z2665,Z6999,Z2665,Z2665⟩,Z3521⟩,⟨⟨(R u15 Z765 15),(R Z5191 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,(R Z6350 u88 88),Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z7169,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R Z5254 u112 112),Z948,Z948⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6399 u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3013 u90 90),(R Z7401 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z261,(R (R Z4748 u72 72) u120 120),Z261,Z261⟩,⟨(R Z1180 u88 88),Z5443,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨Z3196,Z7694,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4909,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5867 u120 120),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u49 Z2514 49),Z6879,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z709,Z5061,Z709,Z709⟩,⟨(R (R Z1653 u88 88) u92 92),Z6100,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2719 49),(R Z7082 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4059 u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u28 Z979 28),(R Z5315 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u42 Z2089 42),Z6534,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),(R Z7513 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4782 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1198,Z5606,Z1198,Z1198⟩,⟨(R (R Z2291 u106 106) u112 112),Z6708,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3219,Z7754,Z3219,Z3219⟩⟩,⟨⟨(R u28 Z579 28),Z4936,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1490,Z5980,Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6930,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3353⟩,⟨⟨(R u15 Z730 15),Z5091,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z7118,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3686⟩⟩,⟨⟨⟨Z147,(R Z4267 u86 86),Z147,Z147⟩,⟨Z1049,(R Z5351 u86 86),Z1049,Z1049⟩,⟨(R u42 Z2141 42),Z6563,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3109,(R Z7531 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4809 u72 72) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1287 u81 81),(R (R Z5728 u103 103) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2345,(R Z6765 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7793,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1509,Z6030,Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6969,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩,⟨⟨(R u79 Z751 79),Z5146,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6288,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2860,Z7144,Z2860,Z2860⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4537 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1092,(R (R Z5395 u86 86) u103 103),Z1092,Z1092⟩,⟨(R u42 Z2157 42),Z6596,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3140 63),(R Z7563 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4857 u72 72),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1389 u92 92),(R Z5750 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2394 102),Z6817,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3257 127),Z7850,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5032 u103 103) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6067,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2671 u36 36),Z7026,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3540⟩,⟨⟨(R u79 Z785 79),(R Z5196 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1896 u38 38),(R Z6361 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7310 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5205 u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6370 u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2958 113),Z7331,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4551,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,(R (R Z5409 u86 86) u120 120),Z1151,Z1151⟩,⟨Z2210,Z6618,Z2210,Z2210⟩,⟨(R u127 Z3162 127),Z7585,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R Z4892 u72 72),Z496,Z496⟩,⟨(R u28 (R u26 Z1396 26) 28),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6838,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨Z691,(R Z5044 u120 120),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2683 100),Z7035,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5267,Z960,Z960⟩,⟨(R u102 Z1969 102),Z6412,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3018,Z7442,Z3018,Z3018⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4753 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1187,(R Z5460 u112 112),Z1187,Z1187⟩,⟨Z2249,Z6683,Z2249,Z2249⟩,⟨Z3201,Z7719,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),(R Z4918 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5899 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6886,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨Z716,(R Z5075 u86 86),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6116 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7089 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4091 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z990 28),(R (R Z5323 u86 86) u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2122,Z6540,Z2122,Z2122⟩,⟨Z3071,(R Z7519 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4788 u72 72) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1204,(R Z5650 u120 120),Z1204,Z1204⟩,⟨Z2315,Z6729,Z2315,Z2315⟩,⟨Z3224,Z7760,Z3224,Z3224⟩⟩,⟨⟨Z587,(R (R Z4944 u86 86) u103 103),Z587,Z587⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6946 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3375⟩,⟨⟨(R u15 Z739 15),Z5100,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1799 100),Z6164,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2796 102),Z7126,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3716⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4300 u86 86) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5361 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2146 42),Z6571,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3120 u92 92),(R Z7538 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4832 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),(R Z5739 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2352,(R Z6795 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3245 63),Z7833,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4989,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1514,Z6044,Z1514,Z1514⟩,⟨(R u113 Z2635 113),Z6987,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3467⟩,⟨⟨Z758,(R Z5179 u112 112),Z758,Z758⟩,⟨(R u100 Z1860 100),Z6310,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2884 u40 40),Z7161,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5218 u112 112),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1956 102),(R Z6382 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2978 26),Z7365,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4735 u72 72) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5414 u86 86) u112 112),Z1167,Z1167⟩,⟨Z2217,Z6628,Z2217,Z2217⟩,⟨(R u127 Z3166 127),Z7611,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4901 u72 72) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u28 Z1401 28),(R Z5853 u112 112),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2475 u40 40),Z6847,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨Z696,Z5050,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6088,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2693 100),Z7063,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u81 81),(R (R Z5307 u112 112) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1990,Z6494,Z1990,Z1990⟩,⟨(R u63 Z3031 63),(R Z7491 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4768 u72 72) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1191,(R (R Z5484 u103 103) u112 112),Z1191,Z1191⟩,⟨(R u42 Z2258 42),Z6695,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3209,Z7727,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4924,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5956,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6892,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3321⟩,⟨⟨Z720,(R Z5082 u86 86),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6135,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7093 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4145,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5341 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2133 u106 106),Z6554,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u28 Z3087 28),(R Z7523 u88 88),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4795 u72 72) u86 86) u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1261,(R Z5660 u120 120),Z1261,Z1261⟩,⟨Z2319,Z6738,Z2319,Z2319⟩,⟨Z3228,Z7764,Z3228,Z3228⟩⟩,⟨⟨Z606,(R (R Z4949 u86 86) u120 120),Z606,Z606⟩,⟨Z1502,Z6012,Z1502,Z1502⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6951 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3395⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1846 100),Z6242,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2811 63),Z7132,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3725⟩⟩,⟨⟨⟨Z175,(R Z4308 u86 86),Z175,Z175⟩,⟨Z1079,(R Z5368 u86 86),Z1079,Z1079⟩,⟨(R u42 Z2150 42),Z6587,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3124,(R Z7553 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4846 u72 72) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1307 26),(R Z5743 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u42 Z2360 42),(R Z6801 u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3250 127),Z7841,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5004 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1519 26),Z6052,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2654,Z6995,Z2654,Z2654⟩,Z3505⟩,⟨⟨(R u15 Z762 15),Z5186,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1864 100),Z6336,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2921 49),Z7165,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,(R Z5244 u120 120),Z939,Z939⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6390 u88 88),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2992,Z7397,Z2992,Z2992⟩⟩,⟨⟨Z247,(R Z4740 u72 72),Z247,Z247⟩,⟨(R Z1176 u88 88),Z5432,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨Z3186,Z7632,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z513 15),(R Z4905 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z5862,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨(R Z2479 u40 40),Z6876,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3271 63)⟩,⟨⟨Z704,(R Z5055 u120 120),Z704,Z704⟩,⟨(R u28 Z1617 28),Z6094,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u49 Z2706 49),Z7072,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z5311 u120 120),Z976,Z976⟩,⟨(R u42 Z2084 42),Z6524,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),(R Z7499 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4773 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1195,Z5508,Z1195,Z1195⟩,⟨(R u100 Z2277 100),Z6703,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3215,Z7732,Z3215,Z3215⟩⟩,⟨⟨Z565,(R Z4933 u112 112),Z565,Z565⟩,⟨Z1480,(R Z5974 u88 88),Z1480,Z1480⟩,⟨(R u49 Z2542 49),Z6899,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3328⟩,⟨⟨(R u15 Z726 15),(R Z5086 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6148,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,Z7104,Z2768,Z2768⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4255 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z5348 u86 86) u112 112),Z1038,Z1038⟩,⟨(R u42 Z2138 42),Z6559,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3100,(R Z7528 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z420 1),(R Z4800 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5704 u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2342,Z6745,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7768,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4958 u103 103),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1506 26),Z6020,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2598 49),(R Z6957 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3434⟩,⟨⟨(R u79 Z748 79),Z5143,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6272,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2847 127),Z7136,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4327,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1086,(R Z5372 u86 86),Z1086,Z1086⟩,⟨(R u42 Z2154 42),Z6592,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3128 63),(R Z7558 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4854 u72 72),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1381,(R (R Z5747 u112 112) u120 120),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z6805 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3254 127),Z7846,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5010,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z6063,Z1536,Z1536⟩,⟨(R Z2668 u36 36),Z7000,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3524⟩,⟨⟨(R u15 Z766 15),Z5192,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z6352 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),Z7170,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z949,(R Z5255 u120 120),Z949,Z949⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6400 u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7406 u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4749 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1183,(R Z5451 u120 120),Z1183,Z1183⟩,⟨(R u42 Z2243 42),Z6675,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3197,Z7695,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z524 15),Z4910,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5868,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u49 Z2520 49),Z6880,(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z710,(R Z5070 u120 120),Z710,Z710⟩,⟨(R (R Z1654 u88 88) u92 92),Z6106,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2727 113),(R Z7084 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R Z4060 u86 86),Z88,Z88⟩,⟨Z980,(R Z5316 u86 86),Z980,Z980⟩,⟨(R u42 Z2090 42),Z6535,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3061 127),(R Z7514 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,(R Z4783 u72 72),Z354,Z354⟩,⟨Z1199,Z5607,Z1199,Z1199⟩,⟨Z2295,Z6712,Z2295,Z2295⟩,⟨Z3220,Z7755,Z3220,Z3220⟩⟩,⟨⟨Z580,(R Z4937 u86 86),Z580,Z580⟩,⟨Z1492,Z5990,Z1492,Z1492⟩,⟨(R u49 Z2547 49),Z6931,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3357⟩,⟨⟨(R u15 Z731 15),(R Z5094 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),Z6156,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),Z7119,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3688⟩⟩,⟨⟨⟨Z152,(R Z4269 u86 86),Z152,Z152⟩,⟨Z1063,(R Z5352 u86 86),Z1063,Z1063⟩,⟨(R u42 Z2142 42),Z6564,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3111,(R Z7533 u88 88),Z3111,Z3111⟩⟩,⟨⟨Z429,(R (R Z4810 u72 72) u120 120),Z429,Z429⟩,⟨(R u28 (R u26 Z1289 26) 28),(R (R Z5729 u103 103) u120 120),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2347,Z6774,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7795,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4965,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,Z6031,Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z6970,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),Z5147,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6290,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2870,Z7151,Z2870,Z2870⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4539 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R (R Z5404 u86 86) u112 112),Z1096,Z1096⟩,⟨(R u42 Z2159 42),Z6600,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3151 127),(R Z7564 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4858 u72 72),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R Z1390 u92 92),(R Z5751 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6829,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7851,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,(R (R Z5033 u103 103) u120 120),Z671,Z671⟩,⟨(R (R Z1551 u86 86) u90 90),Z6068,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2672 u36 36),Z7028,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3542⟩,⟨⟨(R u79 Z787 79),(R Z5197 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R Z6362 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2952 113),(R Z7315 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z906 82),(R Z5206 u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6372 u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2965,Z7350,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R Z4681 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,(R Z5410 u86 86),Z1153,Z1153⟩,⟨Z2211,Z6619,Z2211,Z2211⟩,⟨(R u127 Z3163 127),Z7586,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4895 u72 72) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R Z5833 u103 103) u112 112),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6842,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩,⟨⟨Z693,Z5046,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2687 100),Z7036,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u81 81),(R (R Z5289 u103 103) u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1970 102),Z6428,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3024 63),Z7443,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,(R Z4757 u72 72),Z300,Z300⟩,⟨Z1188,(R Z5461 u120 120),Z1188,Z1188⟩,⟨Z2252,Z6688,Z2252,Z2252⟩,⟨Z3202,Z7720,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z544 79),Z4919,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,Z5930,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6887 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨Z717,(R Z5076 u86 86),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7090 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4125 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z999 82),(R (R Z5324 u86 86) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2128,Z6548,Z2128,Z2128⟩,⟨(R u28 Z3080 28),(R Z7520 u88 88),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z376 u40 40),(R (R (R Z4791 u72 72) u86 86) u103 103),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1235,Z5652,Z1235,Z1235⟩,⟨Z2316,Z6730,Z2316,Z2316⟩,⟨Z3225,Z7761,Z3225,Z3225⟩⟩,⟨⟨Z595,(R Z4946 u86 86),Z595,Z595⟩,⟨Z1499,Z5998,Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6948 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3378⟩,⟨⟨(R u15 Z741 15),Z5101,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z6166,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7127,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4301 u86 86) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5362 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2147 42),Z6580,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3121 u92 92),(R Z7543 u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4835 u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z5740 u120 120),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u42 Z2354 42),(R Z6796 u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),Z7836,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4990,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1516,(R Z6046 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6989,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3498⟩,⟨⟨(R u15 Z759 15),(R Z5180 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6312,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2885 u40 40),Z7162,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5219 u120 120),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1957 102),(R Z6383 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u42 Z2979 42),Z7389,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4736 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R (R Z5415 u86 86) u120 120),Z1168,Z1168⟩,⟨Z2218,Z6656,Z2218,Z2218⟩,⟨Z3177,Z7626,Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4902 u72 72) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u28 Z1402 28),Z5855,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2476 u40 40),Z6851,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3268 63)⟩,⟨⟨Z697,(R Z5052 u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6090,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u120 120),Z7067,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),(R Z5308 u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2001 u40 40),Z6504,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),(R Z7495 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4769 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1192,(R Z5504 u112 112),Z1192,Z1192⟩,⟨Z2261,Z6696,Z2261,Z2261⟩,⟨Z3210,Z7729,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4926,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6895,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3325⟩,⟨⟨Z721,(R Z5083 u86 86),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R Z7094 u88 88),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4189 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z5344 u86 86) u103 103),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6555,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u28 Z3091 28),(R Z7525 u88 88),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1273,Z5661,Z1273,Z1273⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨Z3229,Z7765,Z3229,Z3229⟩⟩,⟨⟨(R Z612 u92 92),(R Z4950 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z6016,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6954 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3397⟩,⟨⟨(R u79 Z745 79),(R Z5134 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),Z6250,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),Z7133,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩⟩,⟨⟨⟨Z181,(R Z4309 u86 86),Z181,Z181⟩,⟨Z1080,(R (R Z5369 u86 86) u112 112),Z1080,Z1080⟩,⟨(R u42 Z2151 42),Z6588,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3125 63),(R Z7555 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4848 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 (R Z1313 u18 18) 26),(R Z5744 u120 120),(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R u42 Z2361 42),(R Z6802 u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3251 127),Z7843,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5006,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z6059,Z1520,Z1520⟩,⟨Z2658,Z6996,Z2658,Z2658⟩,Z3506⟩,⟨⟨(R u15 Z763 15),(R (R Z5187 u112 112) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1868 100),Z6338,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2927 49),Z7166,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z5245,Z940,Z940⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6394 u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3002,(R Z7398 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z249,(R Z4745 u72 72),Z249,Z249⟩,⟨(R Z1177 u88 88),(R Z5440 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3194,Z7692,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z517 15),Z4906,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z5864 u112 112),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R u49 Z2509 49),Z6877,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z705,Z5056,Z705,Z705⟩,⟨Z1630,Z6095,Z1630,Z1630⟩,⟨(R u49 Z2707 49),Z7079,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4051,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z977,Z5312,Z977,Z977⟩,⟨(R u42 Z2086 42),Z6528,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3051 127),(R Z7500 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4780 u72 72) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1196,(R Z5604 u112 112),Z1196,Z1196⟩,⟨Z2278,Z6704,Z2278,Z2278⟩,⟨Z3216,Z7733,Z3216,Z3216⟩⟩,⟨⟨Z567,(R Z4934 u120 120),Z567,Z567⟩,⟨Z1481,(R Z5976 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2543 49),Z6900,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3351⟩,⟨⟨(R u15 Z727 15),(R Z5087 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6151,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2771,Z7105,Z2771,Z2771⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R Z4264 u86 86),Z139,Z139⟩,⟨Z1046,(R (R Z5349 u86 86) u120 120),Z1046,Z1046⟩,⟨(R u42 Z2139 42),Z6560,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3105,(R Z7529 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z423 1),(R Z4801 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5707,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2343,Z6746,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z7788,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4962 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1507 26),Z6022,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),(R Z6958 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩,⟨⟨(R u79 Z749 79),(R Z5144 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1853 100),Z6276,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2850 127),Z7140,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4521 u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1090,(R (R Z5392 u86 86) u103 103),Z1090,Z1090⟩,⟨(R u42 Z2155 42),Z6594,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3136 63),(R Z7559 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4855 u72 72) u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1382,(R Z5748 u112 112),Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z6807,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3255 127),Z7847,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5011,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z6064,Z1542,Z1542⟩,⟨Z2669,Z7008,Z2669,Z2669⟩,Z3536⟩,⟨⟨(R u15 Z767 15),(R Z5193 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R Z6358 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z7171,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3874,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z950,(R Z5264 u112 112),Z950,Z950⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6406,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7409 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4750 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1184,(R Z5456 u103 103),Z1184,Z1184⟩,⟨(R u42 Z2245 42),Z6676,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3198,Z7696,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z525 15),(R Z4913 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u28 Z1412 28),(R (R Z5870 u112 112) u120 120),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2522 49),Z6881,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z711,Z5071,Z711,Z711⟩,⟨(R Z1656 u88 88),Z6108,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2731 113),(R Z7085 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 Z987 28),(R (R Z5319 u86 86) u103 103),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2099,Z6536,Z2099,Z2099⟩,⟨(R u127 Z3062 127),(R Z7516 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z359,(R (R Z4784 u72 72) u86 86),Z359,Z359⟩,⟨Z1200,(R (R Z5628 u103 103) u112 112),Z1200,Z1200⟩,⟨Z2300,Z6713,Z2300,Z2300⟩,⟨Z3221,Z7756,Z3221,Z3221⟩⟩,⟨⟨(R u28 Z581 28),(R Z4939 u86 86),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1494,Z5991,Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R Z6932 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),Z5096,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),Z6159,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z7123,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3704⟩⟩,⟨⟨⟨Z153,(R Z4271 u86 86),Z153,Z153⟩,⟨Z1064,(R Z5357 u86 86),Z1064,Z1064⟩,⟨(R u42 Z2143 42),Z6566,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3114,(R Z7534 u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z434 65),(R Z4811 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5730 u103 103),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,⟨(R u63 Z3240 63),Z7796,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4980,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u26 Z1511 26),Z6032,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2632 113),Z6982,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3462⟩,⟨⟨(R u79 Z753 79),(R (R Z5168 u103 103) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6292,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2872,Z7158,Z2872,Z2872⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4545,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z5405 u86 86) u120 120),Z1129,Z1129⟩,⟨(R u42 Z2162 42),Z6608,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3152 127),(R Z7565 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R Z1392 u92 92),Z5752,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7852,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R Z5035 u103 103),Z688,Z688⟩,⟨(R (R Z1552 u86 86) u90 90),Z6070,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2673 u36 36),Z7030,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3543⟩,⟨⟨(R u79 Z790 79),(R (R Z5200 u86 86) u103 103),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1906 102),(R Z6363 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),(R Z7317 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5207 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6378 u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u42 Z2968 42),Z7351,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4733 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R (R (R Z5412 u86 86) u112 112) u120 120),Z1154,Z1154⟩,⟨Z2212,Z6620,Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z7587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5834 u103 103) u112 112),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6843,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z694,(R Z5047 u112 112),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6083,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2688,(R Z7054 u88 88),Z2688,Z2688⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z965 u81 81),(R Z5300 u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1975 102),Z6438,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3025 63),Z7467,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4764 u72 72) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1189,Z5462,Z1189,Z1189⟩,⟨(R u42 Z2254 42),Z6691,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3203,Z7724,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z545 79),Z4920,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1467,Z5954,Z1467,Z1467⟩,⟨(R u113 Z2528 113),Z6890,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3319⟩,⟨⟨Z718,(R Z5077 u86 86),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7091 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4127 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1000 82),(R Z5325 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2130 u106 106),Z6551,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R Z7521 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4793 u72 72) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1236 26),Z5658,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2317,(R Z6734 u88 88),Z2317,Z2317⟩,⟨Z3226,Z7762,Z3226,Z3226⟩⟩,⟨⟨Z602,(R Z4947 u86 86),Z602,Z602⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6949 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3380⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u103 103),Z6168,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,Z7128,Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4303 u86 86) u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1075 u81 81),(R (R Z5365 u86 86) u103 103),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2148 42),Z6583,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R Z3122 u92 92),(R Z7545 u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4836 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 (R u26 Z1301 26) 28),Z5741,(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨(R u42 Z2355 42),(R Z6798 u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),Z7837,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4991,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1517 26),(R Z6047 u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2647,Z6990,Z2647,Z2647⟩,Z3500⟩,⟨⟨(R u15 Z760 15),Z5181,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6314,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2912,Z7163,Z2912,Z2912⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5221,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1958 102),(R Z6384 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7390,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,(R (R Z5416 u86 86) u120 120),Z1171,Z1171⟩,⟨Z2236,Z6659,Z2236,Z2236⟩,⟨Z3182,Z7630,Z3182,Z3182⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4903 u72 72),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u28 Z1404 28),Z5856,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2477,Z6870,Z2477,Z2477⟩,(R u63 Z3269 63)⟩,⟨⟨Z702,(R Z5053 u112 112),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z7068 u88 88),Z2700,Z2700⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5309 u112 112),Z970,Z970⟩,⟨(R Z2002 u40 40),Z6520,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3045 127),(R Z7496 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4771 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1193,(R Z5505 u112 112),Z1193,Z1193⟩,⟨(R Z2267 u36 36),Z6700,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3212,Z7730,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),(R Z4929 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z5960,Z1478,Z1478⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6897,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3326⟩,⟨⟨Z722,(R (R Z5084 u86 86) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z7097,Z2755,Z2755⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4191 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5346 u86 86),Z1025,Z1025⟩,⟨Z2135,Z6556,Z2135,Z2135⟩,⟨Z3092,(R Z7526 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4797 u72 72) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R Z5683 u103 103) u112 112),Z1274,Z1274⟩,⟨Z2327,Z6743,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7766,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z613,(R Z4951 u86 86),Z613,Z613⟩,⟨Z1504,Z6018,Z1504,Z1504⟩,⟨Z2594,(R Z6955 u88 88),Z2594,Z2594⟩,Z3399⟩,⟨⟨(R u79 Z746 79),(R Z5140 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6256,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2815 63),Z7134,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4311 u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1084,(R (R Z5370 u86 86) u120 120),Z1084,Z1084⟩,⟨(R u42 Z2152 42),Z6590,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3126 63),(R Z7556 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,(R (R Z4851 u72 72) u103 103),Z455,Z455⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨Z2364,(R Z6803 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7844,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5008 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6060,Z1529,Z1529⟩,⟨Z2660,Z6997,Z2660,Z2660⟩,Z3517⟩,⟨⟨(R u15 Z764 15),(R Z5189 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z6340,Z1871,Z1871⟩,⟨(R u49 Z2930 49),Z7167,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5246,Z941,Z941⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6398 u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3012 u106 106),(R Z7400 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z258,(R (R Z4747 u72 72) u112 112),Z258,Z258⟩,⟨(R Z1179 u88 88),Z5441,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z6670,Z2241,Z2241⟩,⟨Z3195,Z7693,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4908,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5865 u112 112),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u49 Z2510 49),Z6878,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z708,(R Z5057 u86 86),Z708,Z708⟩,⟨Z1648,Z6096,Z1648,Z1648⟩,⟨(R u49 Z2717 49),Z7081,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4057 u86 86),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z978 28),(R Z5314 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u42 Z2087 42),Z6532,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3056 127),(R Z7512 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4781 u72 72) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1197,(R Z5605 u120 120),Z1197,Z1197⟩,⟨(R u100 Z2288 100),Z6706,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3218,Z7736,Z3218,Z3218⟩⟩,⟨⟨(R u28 Z573 28),Z4935,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1482,Z5978,Z1482,Z1482⟩,⟨(R u49 Z2544 49),Z6921,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩,⟨⟨(R u15 Z728 15),Z5090,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6152,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2774 u38 38),Z7106,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R Z4265 u86 86),Z141,Z141⟩,⟨Z1048,(R Z5350 u86 86),Z1048,Z1048⟩,⟨(R u42 Z2140 42),Z6562,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3108,(R Z7530 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z424 1),(R Z4802 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5727 u103 103),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2344,Z6747,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z7789,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4963 u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1508,Z6026,Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6968,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩,⟨⟨(R u79 Z750 79),(R Z5145 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1854 100),Z6280,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7143,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3758⟩⟩,⟨⟨⟨Z194,(R Z4523 u103 103),Z194,Z194⟩,⟨Z1091,(R (R (R Z5393 u86 86) u103 103) u112 112),Z1091,Z1091⟩,⟨(R u42 Z2156 42),Z6595,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3137 63),(R Z7560 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4856 u72 72) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1388 u92 92),(R Z5749 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2384,Z6815,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7848,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5030 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6066,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2670 u36 36),Z7022,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3539⟩,⟨⟨(R u15 Z768 15),(R Z5195 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R Z6360 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),Z7172,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z951,(R Z5265 u120 120),Z951,Z951⟩,⟨(R u102 Z1967 102),Z6408,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7410 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4751 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1185,Z5458,Z1185,Z1185⟩,⟨(R u42 Z2246 42),Z6680,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3199,Z7702,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4916,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1413 28),(R Z5871 u112 112),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2524 49),Z6882,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z714,Z5072,Z714,Z714⟩,⟨(R (R Z1657 u88 88) u92 92),Z6112,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2732 113),(R Z7086 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z988 28),(R Z5321 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2109,Z6538,Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R Z7517 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R (R Z4786 u72 72) u86 86),Z364,Z364⟩,⟨Z1201,Z5641,Z1201,Z1201⟩,⟨Z2312,(R Z6717 u88 88),Z2312,Z2312⟩,⟨Z3222,Z7758,Z3222,Z3222⟩⟩,⟨⟨(R u28 Z582 28),(R Z4940 u86 86),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1495,Z5992,Z1495,Z1495⟩,⟨(R u113 Z2568 113),Z6935,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3372⟩,⟨⟨(R u15 Z734 15),(R Z5098 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),Z6160,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),Z7124,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3708⟩⟩,⟨⟨⟨Z158,(R Z4272 u86 86),Z158,Z158⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5359 u86 86) u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2144 42),Z6568,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3118,(R Z7535 u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z437 65),(R Z4812 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z5731 u103 103),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R u42 Z2349 42),Z6782,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3241 63),Z7811,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4987 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1512 26),Z6040,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2633 113),Z6983,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3464⟩,⟨⟨(R u79 Z755 79),(R Z5170 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1858 100),(R Z6294 u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2882 u40 40),Z7159,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4547,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R Z5406 u86 86),Z1130,Z1130⟩,⟨Z2189,Z6611,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7566 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R (R Z4890 u72 72) u112 112),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1393,(R (R Z5824 u103 103) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨Z1553,Z6071,Z1553,Z1553⟩,⟨(R u100 Z2681 100),Z7033,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3551⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5203 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1923 u103 103),(R Z6364 u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2955 113),(R Z7318 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27230 ok27230)
