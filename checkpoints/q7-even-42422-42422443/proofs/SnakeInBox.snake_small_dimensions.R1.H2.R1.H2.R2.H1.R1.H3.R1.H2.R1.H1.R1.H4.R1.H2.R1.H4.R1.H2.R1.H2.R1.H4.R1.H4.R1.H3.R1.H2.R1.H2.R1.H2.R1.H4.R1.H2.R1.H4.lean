import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s18412 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135030264486920288) (lf 155653) (lf 155653)) (node (lf 11142112669538808283150) (lf 1004411579561197604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1925315) (lf 8560136024794692288562) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 5301985295) (lf 837755300651417628) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 6567707497755597504520) (lf 68723839311901) (lf 68723839311901)) (lf 13429788193594314358828) (lf 3309941)) (node (node (lf 972865490509791368) (lf 837764096744439852) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 43435743043599) (lf 4966613004) (lf 43435743043599) (lf 43435743043599)) (lf 13872528070710259515480) (lf 837759151358033948)) (node (node (lf 1368227) (lf 1135024762163740736) (lf 1368227) (lf 1368227)) (node (lf 1777753) (lf 1044925280483311652) (lf 1777753) (lf 1777753)) (lf 3318163) (lf 123158389325878))) (node (node (node (lf 1409359877) (lf 79172890591248) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376418857106) (lf 778314) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 107598678076773038304034852) (lf 1098987168514752580) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244363)) (node (node (lf 1224996691971784712) (lf 94562295316520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516143) (lf 9127362568) (lf 516143) (lf 516143)) (lf 16040911055) (lf 3473789)) (node (node (lf 8043618171440365453450) (lf 8855446056262632734764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16175079569) (lf 103364025614356) (lf 16175079569) (lf 16175079569)) (lf 16846119099) (lf 10939269160)) (node (node (lf 56628540137479) (lf 9298167932724164952142) (lf 56628540137479) (lf 56628540137479)) (node (lf 67626072694859) (lf 11140956198) (lf 67626072694859) (lf 67626072694859)) (lf 3326229) (lf 113260637044800))) (node (node (node (lf 9597689991) (lf 981863889644290064) (lf 9597689991) (lf 9597689991)) (node (lf 16443023509) (lf 6375948356) (lf 16443023509) (lf 16443023509)) (node (lf 16577781927) (lf 8560262136579375169606) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 14161240211) (lf 117653516058664) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 1098953083654275080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986896947) (lf 13087211555)) (node (node (lf 778263) (lf 1008908577555300406) (lf 778263) (lf 778263)) (node (lf 8929206032956583854226) (lf 945837291111743508) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 974959) (lf 107213926957100)) (node (node (lf 58827026571307) (lf 1080987063925211232) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843357) (lf 118759201898546) (lf 1843357) (lf 1843357)) (lf 3326247) (lf 138549404860480))) (node (node (node (lf 5033271307) (lf 837755296490520604) (lf 5033271307) (lf 5033271307)) (node (lf 138001260109995) (lf 115455096930378) (lf 138001260109995) (lf 138001260109995)) (lf 16108036324) (lf 3178861)) (node (node (lf 3691175955) (lf 1080987063388209192) (lf 3691175955) (lf 3691175955)) (node (lf 7047012361) (lf 11006148620) (lf 7047012361) (lf 7047012361)) (lf 16980549875) (lf 954870333050617872)) (node (node (lf 2214830097) (lf 963872582892437562) (lf 2214830097) (lf 2214830097)) (node (lf 14295916693) (lf 91270471270436) (lf 14295916693) (lf 14295916693)) (lf 8658067569) (lf 963877534318641198)) (node (node (lf 24741897609229) (lf 122608834625548) (lf 24741897609229) (lf 24741897609229)) (node (lf 12987084341976450662432) (lf 16375513156) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3227955) (lf 1008922877850550356)))) (node (node (node (node (lf 1138821) (lf 138551552344184) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 1044925280483532836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929278100447367282850) (lf 891816085010546748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881)) (node (node (lf 13892722831) (lf 85769960554524) (lf 13892722831) (lf 13892722831)) (node (lf 16980091067) (lf 8559955857719852957704) (lf 16980091067) (lf 16980091067)) (lf 7584210991) (lf 3408249)) (node (node (lf 6107144219) (lf 1008900880973955116) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339913230) (lf 7248314380) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2056315) (lf 927831143905607708)) (node (node (lf 24741763391493) (lf 1080987063388209216) (lf 24741763391493) (lf 24741763391493)) (node (lf 6510288983) (lf 972867685371691044) (lf 6510288983) (lf 6510288983)) (lf 3244301) (lf 138551552344118))) (node (node (node (lf 2483134469) (lf 8264916043329066860560) (lf 2483134469) (lf 2483134469)) (node (lf 2007219) (lf 15570821224) (lf 2007219) (lf 2007219)) (node (lf 134155989721252) (lf 972892974139195460) (lf 134155989721252) (lf 134155989721252)) (lf 3440975)) (node (node (lf 87970662170760) (lf 94566053412904) (lf 87970662170760) (lf 87970662170760)) (node (lf 1441222253865320508) (lf 127552476479496) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1974385) (lf 3383707)) (node (node (lf 10478020867438799962124) (lf 9298239971626505338924) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 63228026200147) (lf 118757188632596) (lf 63228026200147) (lf 63228026200147)) (lf 14020102025499227619388) (lf 123156241842216)) (node (node (lf 126455515504802) (lf 8855446078252865290324) (lf 126455515504802) (lf 126455515504802)) (node (lf 16846119123) (lf 8560262118987189125158) (lf 16846119123) (lf 16846119123)) (lf 3522845) (lf 119857706909760))) (node (node (node (lf 11208351879) (lf 1134986279256588304) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503578662) (lf 122610042732612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8121032807) (lf 1098987168515063878) (lf 8121032807) (lf 8121032807)) (lf 3408225)) (node (node (lf 10182981046450943836164) (lf 138546787123240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5302181895) (lf 9002902895471056437256) (lf 5302181895) (lf 5302181895)) (lf 16443662515) (lf 878287698908119056)) (node (node (lf 1319063) (lf 138546787123254) (lf 1319063) (lf 1319063)) (node (lf 64327403610195) (lf 891794095046443028) (lf 64327403610195) (lf 64327403610195)) (lf 2105583) (lf 981879287706239020)) (node (node (lf 90068884478223274941366282) (lf 14966390792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1135030266031145116) (lf 12617023548) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3506473) (lf 981897981551394894))) (node (node (node (lf 15944059559947) (lf 1080949679992406044) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227824150620029082) (lf 1099000918718709842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449960523) (lf 3342701)) (node (node (lf 14563860629) (lf 1135039055815114792) (lf 14563860629) (lf 14563860629)) (node (lf 7047159817) (lf 11408850956) (lf 7047159817) (lf 7047159817)) (lf 2023543) (lf 1008885487811190800)) (node (node (lf 6509830161) (lf 1135009369001230394) (lf 6509830161) (lf 6509830161)) (node (lf 65426781003847) (lf 97867541135396) (lf 65426781003847) (lf 65426781003847)) (lf 8658034785) (lf 1135014320159031342)) (node (node (lf 59926403964941) (lf 14966489108) (lf 59926403964941) (lf 59926403964941)) (node (lf 876645) (lf 134153707094086) (lf 876645) (lf 876645)) (lf 3408183) (lf 981902379597906006)))) (node (node (node (node (lf 1138823) (lf 7822122127965194256400) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 12819251250) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7047258181) (lf 1098981670956597308) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 13892706439) (lf 954848890963263516) (lf 13892706439) (lf 13892706439)) (node (lf 12684992669) (lf 7305649318299359805448) (lf 12684992669) (lf 12684992669)) (lf 7449927727) (lf 3506553)) (node (node (lf 10537361547) (lf 8265069181109560524844) (lf 10537361547) (lf 10537361547)) (node (lf 1843407) (lf 1099005860212703244) (lf 1843407) (lf 1843407)) (lf 8255332411) (lf 1008913529384468508)) (node (node (lf 10773348923200854310916) (lf 1135039055815114816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 66526963769429) (lf 93469628776486) (lf 66526963769429) (lf 66526963769429)) (lf 3408145) (lf 963877535123947578))) (node (node (node (lf 4630814725) (lf 7822203192758487072784) (lf 4630814725) (lf 4630814725)) (node (lf 1548453) (lf 16376127604) (lf 1548453) (lf 1548453)) (node (lf 7986798631) (lf 118754504278084) (lf 7986798631) (lf 7986798631)) (lf 3293523)) (node (node (lf 5570207763) (lf 4295409704) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 8560090965708674318344) (lf 1597507) (lf 1597507)) (lf 1657395039200723048) (lf 89620667195420)) (node (node (lf 270363) (lf 95665565204526) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 801722102096216084) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609606975676) (lf 138549404860456)) (node (node (lf 57727112241189) (lf 9298239993616737894484) (lf 57727112241189) (lf 57727112241189)) (node (lf 1843419) (lf 108863060230186) (lf 1843419) (lf 1843419)) (lf 3522847) (lf 123151745310784))) (node (node (node (lf 13356032135) (lf 8855391997673941401616) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 108858027098182) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 134148204101706) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 1243039678521843716) (lf 113257751363624) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 963883583311200390) (lf 9002983960264349253640) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007157) (lf 89619861782544)) (node (node (lf 1269911) (lf 117655797940278) (lf 1269911) (lf 1269911)) (node (lf 64327135158293) (lf 1044916484390338580) (lf 64327135158293) (lf 64327135158293)) (lf 2056431) (lf 94568939716652)) (node (node (lf 129205167038635) (lf 74773166637064) (lf 129205167038635) (lf 129205167038635)) (node (lf 778319) (lf 12617351228) (lf 778319) (lf 778319)) (lf 3309867) (lf 1080977173353726030))) (node (node (node (lf 24740957921293) (lf 7600833263271384809500) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738222026797) (lf 666607512983797768) (lf 35738222026797) (lf 35738222026797)) (lf 137454927306922) (lf 3441009)) (node (node (lf 14563942549) (lf 8264925065921484406828) (lf 14563942549) (lf 14563942549)) (node (lf 58829979639883) (lf 14496235532) (lf 58829979639883) (lf 58829979639883)) (lf 7986896951) (lf 1134996725959720976)) (node (node (lf 1319057) (lf 1135020364117164096) (lf 1319057) (lf 1319057)) (node (lf 119311441748167) (lf 11006459940) (lf 119311441748167) (lf 119311441748167)) (lf 8657838145) (lf 10939269174)) (node (node (lf 59927477723149) (lf 81370236403732) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925349) (lf 134154512400466) (lf 1925349) (lf 1925349)) (lf 3522871) (lf 1008926174237950042)))) (node (node (node (node (lf 1597579) (lf 79169132494864) (lf 1597579) (lf 1597579)) (node (lf 32439284424723) (lf 1826884) (lf 32439284424723) (lf 32439284424723)) (node (lf 7315693605) (lf 108856617779268) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 10035172900632860393480) (lf 9298239962830412316700) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1135011022429847708) (lf 91268592222216) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16175194319) (lf 3375485)) (node (node (lf 14698111123) (lf 8265105209906579554348) (lf 14698111123) (lf 14698111123)) (node (lf 16174932113) (lf 8560027921910960783380) (lf 16174932113) (lf 16174932113)) (lf 16980599019) (lf 1134996726765027356)) (node (node (lf 30239724216359) (lf 8265105228598277226574) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101272279) (lf 11140628518) (lf 15101272279) (lf 15101272279)) (lf 3522833) (lf 1080971125435793466))) (node (node (node (lf 1105927) (lf 8264979093723850162192) (lf 1105927) (lf 1105927)) (node (lf 2007205) (lf 103360468959292) (lf 2007205) (lf 2007205)) (node (lf 15638257863) (lf 134148204101700) (lf 15638257863) (lf 15638257863)) (lf 3490135)) (node (node (lf 14161191059) (lf 1008908577555300392) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 945830694041976840) (lf 680003) (lf 680003)) (lf 140753663541480) (lf 116561319460899)) (node (node (lf 221207) (lf 8855392014166615818286) (lf 221207) (lf 221207)) (node (lf 120410953375891) (lf 7969795161945964691476) (lf 120410953375891) (lf 120410953375891)) (lf 1056863) (lf 107213926875180)) (node (node (lf 1333122667058085896) (lf 9298167937122211463254) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1794205) (lf 134151828045866) (lf 1794205) (lf 1794205)) (lf 3309861) (lf 8053588003))) (node (node (node (lf 9731907719) (lf 8265123208911926280208) (lf 9731907719) (lf 9731907719)) (node (lf 94905178124557991190806554) (lf 1004421477447696454) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131957033582820) (lf 1044953868054364248) (lf 131957033582820) (lf 131957033582820)) (lf 3260771)) (node (node (lf 1220741) (lf 1135023662652096552) (lf 1220741) (lf 1220741)) (node (lf 7047012421) (lf 9932275724) (lf 7047012421) (lf 7047012421)) (lf 66528306045013) (lf 89619861864464)) (node (node (lf 1237135) (lf 102262634971194) (lf 1237135) (lf 1237135)) (node (lf 64327135043605) (lf 8560262109091584475156) (lf 64327135043605) (lf 64327135043605)) (lf 1958111) (lf 878304193596047406)) (node (node (lf 8633913990596238000266) (lf 1099000913752653832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1827023) (lf 14093533252) (lf 1827023) (lf 1827023)) (lf 3457327) (lf 963886881576763476))) (node (node (node (lf 1140973579) (lf 8855211860285916020764) (lf 1140973579) (lf 1140973579)) (node (lf 68723570860077) (lf 74771354189832) (lf 68723570860077) (lf 68723570860077)) (lf 13429788193594314408036) (lf 3539313)) (node (node (lf 1319049) (lf 94566053494828) (lf 1319049) (lf 1319049)) (node (lf 12175328513094792527882) (lf 97861098684428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577781975) (lf 878296495806578716)) (node (node (lf 319523) (lf 1135023662652096576) (lf 319523) (lf 319523)) (node (lf 8191327264458147414166) (lf 11006738468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139) (lf 117660831105078)) (node (node (lf 12617883818) (lf 1099000914557960212) (lf 12617883818) (lf 12617883818)) (node (lf 1990887) (lf 15570141288) (lf 1990887) (lf 1990887)) (lf 3506491) (lf 1080987068958376032))))) (node (node (node (node (node (lf 155659) (lf 131954482544752) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 90166329425956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990851) (lf 97861501485106) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 9731956875) (lf 954848888547180572) (lf 9731956875) (lf 9731956875)) (node (lf 68723570745373) (lf 666607516205088776) (lf 68723570745373) (lf 68723570745373)) (lf 1957999) (lf 3342709)) (node (node (lf 1269787) (lf 927836086473326636) (lf 1269787) (lf 1269787)) (node (lf 61028197556239) (lf 115454224400396) (lf 61028197556239) (lf 61028197556239)) (lf 13872496543863466164312) (lf 878304192388087836)) (node (node (lf 1400995) (lf 1008926169741606976) (lf 1400995) (lf 1400995)) (node (lf 53332287348821) (lf 1098968476817063972) (lf 53332287348821) (lf 53332287348821)) (lf 3326211) (lf 131954482479158))) (node (node (node (lf 2483101701) (lf 1134986279256391696) (lf 2483101701) (lf 2483101701)) (node (lf 1548467) (lf 14094426194) (lf 1548467) (lf 1548467)) (node (lf 16443580645) (lf 118753161986116) (lf 16443580645) (lf 16443580645)) (lf 3293515)) (node (node (lf 1224996691971768328) (lf 954857684640038952) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564859) (lf 108860778528776) (lf 1564859) (lf 1564859)) (lf 16040911023) (lf 3506557)) (node (node (lf 1286173) (lf 1008900882584829996) (lf 1286173) (lf 1286173)) (node (lf 131956429406352) (lf 9932668948) (lf 131956429406352) (lf 131956429406352)) (lf 2072701) (lf 4496818216)) (node (node (lf 88859811084653856798556166) (lf 8265105231896812109908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12765696389844703002698) (lf 134151559610406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391773) (lf 113262784528448))) (node (node (node (lf 10134560903) (lf 1008885487811166224) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675118133396) (lf 14965882948) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15503777959) (lf 972886378411655238) (lf 15503777959) (lf 15503777959)) (lf 3490139)) (node (node (lf 14161436819) (lf 123151745286184) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 7969885227341442498568) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 138551552344099)) (node (node (lf 778255) (lf 113254932676662) (lf 778255) (lf 778255)) (node (lf 8929206034056095482002) (lf 972858889278619668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 909407) (lf 927836092177694764)) (node (node (lf 32438613270539) (lf 122604673400840) (lf 32438613270539) (lf 32438613270539)) (node (lf 2072789) (lf 127555295051826) (lf 2072789) (lf 2072789)) (lf 3375401) (lf 138551552344128))) (node (node (node (lf 5033517067) (lf 85766202261532) (lf 5033517067) (lf 5033517067)) (node (lf 138001260044443) (lf 118753631862858) (lf 138001260044443) (lf 138001260044443)) (lf 1925227) (lf 3244397)) (node (node (lf 5838921751) (lf 123153356161064) (lf 5838921751) (lf 5838921751)) (node (lf 7047159877) (lf 90164517175308) (lf 7047159877) (lf 7047159877)) (lf 16980549861) (lf 981874338628845584)) (node (node (lf 4362346525) (lf 8855446063959214129210) (lf 4362346525) (lf 4362346525)) (node (lf 16443449557) (lf 6936723459416915230756) (lf 16443449557) (lf 16443449557)) (lf 8658067553) (lf 981891932828155950)) (node (node (lf 59926403964965) (lf 738671709124853780) (lf 59926403964965) (lf 59926403964965)) (node (lf 1585337444088922144) (lf 118760544075846) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277107) (lf 1080980471888609364)))) (node (node (node (node (lf 1204357) (lf 702640709391581200) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 90167202013220) (lf 131403384971407) (lf 131403384971407)) (node (lf 1876069) (lf 103359059623996) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 11745222795) (lf 8265069172313467502620) (lf 11745222795) (lf 11745222795)) (node (lf 103916399599773) (lf 9002677715489687502856) (lf 103916399599773) (lf 103916399599773)) (lf 7449960527) (lf 3424633)) (node (node (lf 3959644171) (lf 1080958476085624876) (lf 3959644171) (lf 3959644171)) (node (lf 16040714439) (lf 134148203773964) (lf 16040714439) (lf 16040714439)) (lf 8389615707) (lf 927848736091652124)) (node (node (lf 55528357437477) (lf 123153356161088) (lf 55528357437477) (lf 55528357437477)) (node (lf 66526963769431) (lf 8560262117887677497380) (lf 66526963769431) (lf 66526963769431)) (lf 3293453) (lf 102265520652346))) (node (node (node (lf 4630618117) (lf 8855211853688846254096) (lf 4630618117) (lf 4630618117)) (node (lf 12685041829) (lf 15571083368) (lf 12685041829) (lf 12685041829)) (node (lf 1892455) (lf 1044950569250865220) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 1204243) (lf 1135001672419213352) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601568) (lf 9127690248) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13577380161132323242088) (lf 3441023)) (node (node (lf 12684861595) (lf 1135001672419835948) (lf 12684861595) (lf 12684861595)) (node (lf 50033483997203) (lf 127553281785876) (lf 50033483997203) (lf 50033483997203)) (lf 14020102025499227553852) (lf 123151745310760)) (node (node (lf 1035923583015338118) (lf 1008922872817385556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569883) (lf 97867943788586) (lf 14698569883) (lf 14698569883)) (lf 3359007) (lf 119859854393408))) (node (node (node (lf 13355835527) (lf 8043708236831480463376) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578646) (lf 7248535620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66528037642341) (lf 1044953867785797706) (lf 66528037642341) (lf 66528037642341)) (lf 3440993)) (node (node (lf 1243039678521843730) (lf 954876376337989672) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 127008023109831) (lf 1098953083654324232) (lf 127008023109831) (lf 127008023109831)) (lf 16846315731) (lf 89619861667856)) (node (node (lf 1319055) (lf 1008922871206674486) (lf 1319055) (lf 1319055)) (node (lf 48933972369429) (lf 7969885233938512265236) (lf 48933972369429) (lf 48933972369429)) (lf 2105567) (lf 1008900885470511148)) (node (node (lf 90068884532266470469812234) (lf 1004406080123928584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794719) (lf 108864268189756) (lf 794719) (lf 794719)) (lf 3522857) (lf 1008919577168183374))) (node (node (node (lf 24740152582155) (lf 85769960357916) (lf 24740152582155) (lf 24740152582155)) (node (lf 9224227824150619963546) (lf 118754504335448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 3285391)) (node (node (lf 1237129) (lf 138546787581992) (lf 1237129) (lf 1237129)) (node (lf 1477237857080344584) (lf 11945787404) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 8121147495) (lf 1008913528579162128)) (node (node (lf 6510092321) (lf 954876376337989696) (lf 6510092321) (lf 6510092321)) (node (lf 47834326425623) (lf 103365099356196) (lf 47834326425623) (lf 47834326425623)) (lf 8658034753) (lf 102265520603190)) (node (node (lf 33538124849165) (lf 81370236354580) (lf 33538124849165) (lf 33538124849165)) (node (lf 942187) (lf 14496235594) (lf 942187) (lf 942187)) (lf 3424567) (lf 1008923977362178134)))) (node (node (node (node (lf 1204359) (lf 8264843985735028801552) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 12819333180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047258149) (lf 9002902924058358759484) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 13892968591) (lf 8265105201110486532124) (lf 13892968591) (lf 13892968591)) (node (lf 16980091053) (lf 7969732104954111623176) (lf 16980091053) (lf 16980091053)) (lf 7449731119) (lf 3539321)) (node (node (lf 12550643867) (lf 8265096202707324796972) (lf 12550643867) (lf 12550643867)) (node (lf 1974479) (lf 90169885884436) (lf 1974479) (lf 1974479)) (lf 8255266907) (lf 1080953531236483100)) (node (node (lf 15369347237) (lf 138546787582016) (lf 15369347237) (lf 15369347237)) (node (lf 8120901717) (lf 6936741474914936373286) (lf 8120901717) (lf 8120901717)) (lf 3440913) (lf 1008908582051905594))) (node (node (node (lf 10000343173) (lf 79169132609552) (lf 10000343173) (lf 10000343173)) (node (lf 1548437) (lf 16375513183) (lf 1548437) (lf 1548437)) (node (lf 6912794663) (lf 1098997064119550020) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 3422773267) (lf 123151745204264) (lf 3422773267) (lf 3422773267)) (node (lf 565315) (lf 846751501300236296) (lf 565315) (lf 565315)) (lf 1657395039200706664) (lf 102265520676922)) (node (node (lf 270359) (lf 7822347324439237607470) (lf 270359) (lf 270359)) (node (lf 133605092925651) (lf 7305712375291212873748) (lf 133605092925651) (lf 133605092925651)) (lf 1056891) (lf 138551552344104)) (node (node (lf 57727112241161) (lf 1135023662652391508) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794261) (lf 118758665027626) (lf 1794261) (lf 1794261)) (lf 3178789) (lf 123158389325888))) (node (node (node (lf 1122313) (lf 9298113855443775946768) (lf 1122313) (lf 1122313)) (node (lf 33539064487963) (lf 122608834658374) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584161833) (lf 8560262143176444936274) (lf 7584161833) (lf 7584161833)) (lf 3539297)) (node (node (lf 1220755) (lf 1008922871206674472) (lf 1220755) (lf 1220755)) (node (lf 1035941177349128326) (lf 9003056017858387312648) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727597867123) (lf 107212047826960)) (node (node (lf 1269903) (lf 123153356161078) (lf 1269903) (lf 1269903)) (node (lf 64327403610181) (lf 1098959680724090900) (lf 64327403610181) (lf 64327403610181)) (lf 2056415) (lf 107213927415852)) (node (node (lf 6862972516324592599178) (lf 945830694914506760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1843423) (lf 134153036005436) (lf 1843423) (lf 1843423)) (lf 3326251) (lf 113262784872526))) (node (node (node (lf 9887652990688889487364) (lf 7822194192156302082076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738222026781) (lf 738665108095467528) (lf 35738222026781) (lf 35738222026781)) (lf 68727060930661) (lf 3457393)) (node (node (lf 1220745) (lf 94562295398444) (lf 1220745) (lf 1220745)) (node (lf 50033081278475) (lf 15570108428) (lf 50033081278475) (lf 50033081278475)) (lf 7986798647) (lf 1135014318145765392)) (node (node (lf 1843361) (lf 1008922871206674496) (lf 1843361) (lf 1843361)) (node (lf 135804250415315) (lf 115459727441956) (lf 135804250415315) (lf 135804250415315)) (lf 17249050865) (lf 13086752822)) (node (node (lf 103365704237220) (lf 945837291984273428) (lf 103365704237220) (lf 103365704237220)) (node (lf 1990885) (lf 127557845188696) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 1008926176385433690)))) (node (node (node (node (lf 1335443) (lf 954842291477217296) (lf 1335443) (lf 1335443)) (node (lf 63225878470707) (lf 13289119814) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852564549) (lf 972886377069330500) (lf 7852564549) (lf 7852564549)) (lf 3457353)) (node (node (lf 10035172900632860393480) (lf 1134992876326813724) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 532543) (lf 7969741112153366380552) (lf 532543) (lf 532543)) (lf 16175194287) (lf 3391869)) (node (node (lf 12550627467) (lf 963864886311043116) (lf 12550627467) (lf 12550627467)) (node (lf 1974497) (lf 91269397528596) (lf 1974497) (lf 1974497)) (lf 16980598971) (lf 1135014318951071772)) (node (node (lf 56628003282983) (lf 8265123242996786741326) (lf 56628003282983) (lf 56628003282983)) (node (lf 15101272277) (lf 115459861659686) (lf 15101272277) (lf 15101272277)) (lf 3178773) (lf 107214866939962))) (node (node (node (lf 2617319431) (lf 9297996761853464100880) (lf 2617319431) (lf 2617319431)) (node (lf 2007189) (lf 945859282216828988) (lf 2007189) (lf 2007189)) (node (lf 15638257831) (lf 972886377069363270) (lf 15638257831) (lf 15638257831)) (lf 3539287)) (node (node (lf 12013723795) (lf 1135009369000722472) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 972852292208853000) (lf 1630403) (lf 1630403)) (lf 1990771) (lf 117660831105059)) (node (node (lf 221199) (lf 954858786567913518) (lf 221199) (lf 221199)) (node (lf 8929206034056162730178) (lf 8560090972305744085012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1007735) (lf 837764099630121004)) (node (node (lf 1333122667058069512) (lf 1135024762164019286) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16980336797) (lf 103366038880306) (lf 16980336797) (lf 16980336797)) (lf 3326245) (lf 10939727936))) (node (node (node (lf 9731907717) (lf 8855446040869469945872) (lf 9731907717) (lf 9731907717)) (node (lf 103916399648939) (lf 108858899685446) (lf 103916399648939) (lf 103916399648939)) (node (lf 131957033582820) (lf 9003056061838852423768) (lf 131957033582820) (lf 131957033582820)) (lf 3309923)) (node (node (lf 1745045) (lf 1008923970718318632) (lf 1745045) (lf 1745045)) (node (lf 4765294601) (lf 801722100888010764) (lf 4765294601) (lf 4765294601)) (lf 13724936103172250681444) (lf 107212047908880)) (node (node (lf 1826967) (lf 8265069188806141919290) (lf 1826967) (lf 1826967)) (node (lf 14564368595) (lf 9002983966861419020308) (lf 14564368595) (lf 14564368595)) (lf 1958079) (lf 107214061174830)) (node (node (lf 8633913991695749628042) (lf 1564684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843297) (lf 14496235588) (lf 1843297) (lf 1843297)) (lf 3506479) (lf 981901280086278228))) (node (node (node (lf 1140973575) (lf 774704905868115996) (lf 1140973575) (lf 1140973575)) (node (lf 68723570860061) (lf 1098953083653816328) (lf 68723570860061) (lf 68723570860061)) (lf 13429734148749317144620) (lf 3178869)) (node (node (lf 14563942537) (lf 837764092986343468) (lf 14563942537) (lf 14563942537)) (node (lf 12175328519691862294538) (lf 1044932977064558604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 135805928259798) (lf 878297595318222876)) (node (node (lf 352291) (lf 1008923970718318656) (lf 352291) (lf 352291)) (node (lf 9076798002144061571222) (lf 134151425392676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907) (lf 119857706909750)) (node (node (lf 103365704237220) (lf 12819136548) (lf 103365704237220) (lf 103365704237220)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547)) (lf 3522875) (lf 123156242038880))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135039058432458864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 945846088077295652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990819) (lf 97863783186482) (lf 1990819) (lf 1990819)) (lf 3473729)) (node (node (lf 9731956871) (lf 1008892084880932892) (lf 9731956871) (lf 9731956871)) (node (lf 12685107373) (lf 666607516607741960) (lf 12685107373) (lf 12685107373)) (lf 7584211047) (lf 3252619)) (node (node (lf 1946378259) (lf 954857684640202796) (lf 1946378259) (lf 1946378259)) (node (lf 12322848423038629232654) (lf 118753161936908) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13872528070710259417176) (lf 89620667170844)) (node (node (lf 1466531) (lf 1080983764853276736) (lf 1466531) (lf 1466531)) (node (lf 5973401685) (lf 7969885242734605287460) (lf 5973401685) (lf 5973401685)) (lf 3350935) (lf 13087211574))) (node (node (node (lf 4630585349) (lf 774698304369164304) (lf 4630585349) (lf 4630585349)) (node (lf 1466533) (lf 14497079384) (lf 1466533) (lf 1466533)) (node (lf 15638241445) (lf 7248363588) (lf 15638241445) (lf 15638241445)) (lf 3342667)) (node (node (lf 9731956873) (lf 1008900880973791272) (lf 9731956873) (lf 9731956873)) (node (lf 1564847) (lf 9127411720) (lf 1564847) (lf 1564847)) (lf 16040714415) (lf 3539325)) (node (node (lf 33537050976269) (lf 9298167914032467279916) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728595) (lf 108861583835156) (lf 1728595) (lf 1728595)) (lf 68727329366077) (lf 13086752808)) (node (node (lf 88859811120682653817520134) (lf 963886876543598676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12765696389844703002650) (lf 846767993974652966) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473693) (lf 116561319460928))) (node (node (node (lf 11208302727) (lf 1080943082922835984) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 122609640030276) (lf 65424633258023) (lf 65424633258023)) (node (lf 1908841) (lf 9002983994349209714758) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 1220629) (lf 131948912050216) (lf 1220629) (lf 1220629)) (node (lf 5839118407) (lf 8560181037701221892104) (lf 5839118407) (lf 5839118407)) (lf 16846332147) (lf 138549404860483)) (node (node (lf 86441664369572614215221262) (lf 123151745286198) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1744981) (lf 1044916484390289428) (lf 1744981) (lf 1744981)) (lf 115457138689183988937637950) (lf 954857689941966892)) (node (node (lf 58827831877675) (lf 1004392885984198664) (lf 58827831877675) (lf 58827831877675)) (node (lf 1745053) (lf 11946262578) (lf 1745053) (lf 1745053)) (lf 3424553) (lf 954876383787122766))) (node (node (node (lf 11476787339) (lf 954848888546983964) (lf 11476787339) (lf 11476787339)) (node (lf 7010609527555859234970) (lf 127550328922186) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315742795) (lf 3260781)) (node (node (lf 1761431) (lf 1135030259721961512) (lf 1761431) (lf 1761431)) (node (lf 5973254153) (lf 11140382732) (lf 5973254153) (lf 5973254153)) (lf 16980549845) (lf 981891930814890000)) (node (node (lf 6509830173) (lf 1008908579166224442) (lf 6509830173) (lf 6509830173)) (node (lf 1098997070630109332) (lf 7969741127546529169444) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8658067521) (lf 1008913530592428078)) (node (node (lf 33538124898317) (lf 12819005460) (lf 33538124898317) (lf 33538124898317)) (node (lf 12987084341976450662432) (lf 127556637229126) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326259) (lf 116561319755860)))) (node (node (node (node (lf 1335429) (lf 6346382602065745772560) (lf 1335429) (lf 1335429)) (node (lf 855780147877691534) (lf 12819152934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7315726437) (lf 1044938474622844988) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 13892706443) (lf 8265096193911231774748) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021037) (lf 90169080578056) (lf 139100906021037) (lf 139100906021037)) (lf 7449960495) (lf 3449251)) (node (node (lf 6107389979) (lf 94566053576748) (lf 6107389979) (lf 6107389979)) (node (lf 13893165199) (lf 972886377069330444) (lf 13893165199) (lf 13893165199)) (lf 8389615675) (lf 954870333855924252)) (node (node (lf 88255274378863047984037892) (lf 1135030259721961536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8120901719) (lf 972867686713983012) (lf 8120901719) (lf 8120901719)) (lf 3326221) (lf 107214866481210))) (node (node (node (lf 2483200005) (lf 774698308798349328) (lf 2483200005) (lf 2483200005)) (node (lf 16443220147) (lf 1564780) (lf 16443220147) (lf 16443220147)) (node (lf 7047274567) (lf 115455969345604) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 1543675923) (lf 95661806960680) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705601568) (lf 134149546344456) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657386792662171752) (lf 3506559)) (node (node (lf 12684894365) (lf 954858784151830574) (lf 12684894365) (lf 12684894365)) (node (lf 102158438020456222141603906) (lf 9932996628) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139105067245757) (lf 123158389325864)) (node (node (lf 126455045701766) (lf 9298167936022699835476) (lf 126455045701766) (lf 126455045701766)) (node (lf 138003407855771) (lf 103365502009386) (lf 138003407855771) (lf 138003407855771)) (lf 3440927) (lf 123151745286179))) (node (node (node (lf 11208417415) (lf 8265069165716397735952) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 14966161476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8121032805) (lf 1098997064119550026) (lf 8121032805) (lf 8121032805)) (lf 3473761)) (node (node (lf 1243039678052057092) (lf 981897974504865832) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 118211393151111) (lf 9002956938666584981512) (lf 118211393151111) (lf 118211393151111)) (lf 16309182643) (lf 774708755769425936)) (node (node (lf 1564833) (lf 1080980466318344246) (lf 1564833) (lf 1564833)) (node (lf 64327135158341) (lf 9002902902068126203924) (lf 64327135158341) (lf 64327135158341)) (lf 2105535) (lf 1008913530458210348)) (node (node (lf 102816082665643) (lf 122604673859592) (lf 102816082665643) (lf 102816082665643)) (node (lf 778331) (lf 118759872987196) (lf 778331) (lf 778331)) (lf 3162411) (lf 1008919579315667022))) (node (node (node (lf 15944059559941) (lf 1134992876326158364) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227823600260169882) (lf 1098997064119550015) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943787) (lf 3375473)) (node (node (lf 14563860617) (lf 783720897457799212) (lf 14563860617) (lf 14563860617)) (node (lf 1477237858288320520) (lf 12616957964) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 8121147479) (lf 1080953530431176720)) (node (node (lf 1319069) (lf 1008919572671742016) (lf 1319069) (lf 1319069)) (node (lf 103367511432038939215151126) (lf 11006410788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657969249) (lf 107214866432054)) (node (node (lf 59927477723173) (lf 122605479165972) (lf 59927477723173) (lf 59927477723173)) (node (lf 106994141370981130044981282) (lf 118761349382226) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473719) (lf 117660831383638)))) (node (node (node (node (lf 1335431) (lf 8855139796094808195088) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 1564740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852630117) (lf 9002983988851651575868) (lf 7852630117) (lf 7852630117)) (lf 3342661)) (node (node (lf 7600842263877932630150) (lf 8855446047466539712540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980091037) (lf 8560027915313891016712) (lf 16980091037) (lf 16980091037)) (lf 16175194347) (lf 3187075)) (node (node (lf 14698127515) (lf 8855392013067104190508) (lf 14698127515) (lf 14698127515)) (node (lf 1695889) (lf 738671707312914452) (lf 1695889) (lf 1695889)) (lf 8255266875) (lf 1080971123422527516)) (node (node (lf 1026915284114751620) (lf 8265096221399022469198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8120967257) (lf 97867675353126) (lf 8120967257) (lf 8120967257)) (lf 3457297) (lf 1008913531397734458))) (node (node (node (lf 11074084997) (lf 1008885487811084304) (lf 11074084997) (lf 11074084997)) (node (lf 2007229) (lf 103360468910140) (lf 2007229) (lf 2007229)) (node (lf 16040927463) (lf 127550597431364) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 5570256915) (lf 131948911968296) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 9002857859474782650376) (lf 581699) (lf 581699)) (lf 16175194345) (lf 13086752803)) (node (node (lf 270351) (lf 8265069182209072152622) (lf 270351) (lf 270351)) (node (lf 120410819158163) (lf 801722102498869268) (lf 120410819158163) (lf 120410819158163)) (lf 1056887) (lf 783720904101576748)) (node (node (lf 57727112224777) (lf 8265123247394833252438) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586269) (lf 127554758180906) (lf 14698586269) (lf 14698586269)) (lf 3227941) (lf 131952334995520))) (node (node (node (lf 1140924423) (lf 8265105194513416765456) (lf 1140924423) (lf 1140924423)) (node (lf 94905178124558541550665754) (lf 945864779774967878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121032745) (lf 9002984000946279481426) (lf 8121032745) (lf 8121032745)) (lf 3162467)) (node (node (lf 1286293) (lf 1080980466318344232) (lf 1286293) (lf 1286293)) (node (lf 1035945575395639430) (lf 1098953083654602760) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727597867109) (lf 837759150552727568)) (node (node (lf 1564827) (lf 1008908577555349562) (lf 1564827) (lf 1564827)) (node (lf 48933972254741) (lf 7969939277134040809492) (lf 48933972254741) (lf 48933972254741)) (lf 2056383) (lf 1135001675037114412)) (node (node (lf 8633913991695816810658) (lf 1004418174752014344) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1827035) (lf 13288128580) (lf 1827035) (lf 1827035)) (lf 3359023) (lf 1135020366734786638))) (node (node (node (lf 9887652997285959254020) (lf 7895981168451274506268) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311931) (lf 9126903816) (lf 68723839311931) (lf 68723839311931)) (lf 62129722662957) (lf 3482023)) (node (node (lf 14563844233) (lf 954857684640120876) (lf 14563844233) (lf 14563844233)) (node (lf 12175328519692063694914) (lf 884748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7986667575) (lf 89620666974236)) (node (node (lf 1335331) (lf 1080980466318344256) (lf 1335331) (lf 1335331)) (node (lf 119311441748119) (lf 118758262374436) (lf 119311441748119) (lf 119311441748119)) (lf 141304157569248) (lf 113262784528438)) (node (node (lf 103365704237220) (lf 972858889748545556) (lf 103365704237220) (lf 103365704237220)) (node (lf 1876163) (lf 14496399448) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 119859854639194)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008885487810969616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 14966898758) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852564517) (lf 1044943972181000260) (lf 7852564517) (lf 7852564517)) (lf 3490121)) (node (node (lf 1224988445433233416) (lf 94561624227880) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516155) (lf 93467615510536) (lf 516155) (lf 516155)) (lf 16040943823) (lf 3416479)) (node (node (lf 14698111115) (lf 9298122878036193493036) (lf 14698111115) (lf 14698111115)) (node (lf 1843345) (lf 6567788569145960087572) (lf 1843345) (lf 1843345)) (lf 16846315739) (lf 94568939094056)) (node (node (lf 30239321546759) (lf 8855419053356566134862) (lf 30239321546759) (lf 30239321546759)) (node (lf 123159866687700) (lf 118758396592166) (lf 123159866687700) (lf 123159866687700)) (lf 3277077) (lf 1135009371618508858))) (node (node (node (lf 4764803079) (lf 954842291477413904) (lf 4764803079) (lf 4764803079)) (node (lf 12684927125) (lf 972880879981101116) (lf 12684927125) (lf 12684927125)) (node (lf 16040911047) (lf 7969939304621831503942) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 14161207443) (lf 113254932676648) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 1044909887320522760) (lf 1728707) (lf 1728707)) (lf 7852679251) (lf 119859854393379)) (node (node (lf 778267) (lf 1008901982096457774) (lf 778267) (lf 778267)) (node (lf 8043744303020015894674) (lf 891794094777991188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1007727) (lf 878304193461829676)) (node (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (node (lf 1843413) (lf 11945934898) (lf 1843413) (lf 1843413)) (lf 3211559) (lf 8053612608))) (node (node (node (lf 79174032212100) (lf 1008885489422041104) (lf 79174032212100) (lf 79174032212100)) (node (lf 103916399583387) (lf 122608834936902) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638249700) (lf 1098997064119713880) (lf 15638249700) (lf 15638249700)) (lf 3342691)) (node (node (lf 14295474325) (lf 117655797940264) (lf 14295474325) (lf 14295474325)) (node (lf 7047159879) (lf 81368424022028) (lf 7047159879) (lf 7047159879)) (lf 13724918087124272316500) (lf 927831143100301328)) (node (node (lf 1564815) (lf 8265096210403906191418) (lf 1564815) (lf 1564815)) (node (lf 134704738771155) (lf 1044916484659019796) (lf 134704738771155) (lf 134704738771155)) (lf 9445859000902036996286) (lf 927848737299611694)) (node (node (lf 1417261) (lf 778252) (lf 1417261) (lf 1417261)) (node (lf 1585337444088922200) (lf 15570108484) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3522863) (lf 1008922871206674467))) (node (node (node (lf 3154255887) (lf 85766202376220) (lf 3154255887) (lf 3154255887)) (node (lf 35738221912093) (lf 6051198663690790535176) (lf 35738221912093) (lf 35738221912093)) (lf 13429788193594314407980) (lf 3228021)) (node (node (lf 1777825) (lf 7822257251347178405932) (lf 1777825) (lf 1777825)) (node (lf 1695823) (lf 103358656905228) (lf 1695823) (lf 1695823)) (lf 66528306077785) (lf 89620667088924)) (node (node (lf 417827) (lf 1080981565829988416) (lf 417827) (lf 417827)) (node (lf 9076798002144061472918) (lf 891802890871013412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3285391) (lf 119859854393398)) (node (node (lf 12617883812) (lf 90166329376804) (lf 12617883812) (lf 12617883812)) (node (lf 1892515) (lf 16375513196) (lf 1892515) (lf 1892515)) (lf 3350935) (lf 123158389522528))))) (node (node (node (node (node (lf 1106053) (lf 1135039060579942512) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 972867685841567780) (lf 96218744414351) (lf 96218744414351)) (node (lf 1597603) (lf 8560262125584258891826) (lf 1597603) (lf 1597603)) (lf 3506497)) (node (node (lf 11745239183) (lf 1080949679992602652) (lf 11745239183) (lf 11745239183)) (node (lf 12685107357) (lf 7748299118475156291592) (lf 12685107357) (lf 12685107357)) (lf 7584211023) (lf 3375481)) (node (node (lf 3959660571) (lf 963864884029161516) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339945998) (lf 127550328700940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872528070710125199448) (lf 107212853215260)) (node (node (lf 1351717) (lf 119854821228608) (lf 1351717) (lf 1351717)) (node (lf 66526426882133) (lf 8560181053094384680996) (lf 66526426882133) (lf 66526426882133)) (lf 3178765) (lf 138549404860470))) (node (node (node (lf 1409392645) (lf 774698305040252944) (lf 1409392645) (lf 1409392645)) (node (lf 1466517) (lf 14967046232) (lf 1466517) (lf 1466517)) (node (lf 16443547813) (lf 134148203823172) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 10805715081) (lf 1080958476085461032) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047702560) (lf 118756383326216) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8855513644349823500462) (lf 3359103)) (node (node (lf 10478020867438799962132) (lf 1080958476622889004) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 50033618231379) (lf 115458653700116) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025499227619436) (lf 119857706909736)) (node (node (lf 95668720124038) (lf 8265123246295321624660) (lf 95668720124038) (lf 95668720124038)) (node (lf 12765696389844702937114) (lf 91266713419814) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490077) (lf 117660831105088))) (node (node (node (lf 13355786375) (lf 79172890787856) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 118753631862852) (lf 65424633159703) (lf 65424633159703)) (node (lf 66528037642343) (lf 9003056051943247773766) (lf 66528037642343) (lf 66528037642343)) (lf 3375457)) (node (node (lf 1243008891726479364) (lf 8053588008) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 6912860231) (lf 891787500258377736) (lf 6912860231) (lf 6912860231)) (lf 16443662547) (lf 734172510832263184)) (node (node (lf 1319067) (lf 131948912050230) (lf 1319067) (lf 1319067)) (node (lf 48933972369477) (lf 81371108769812) (lf 48933972369477) (lf 48933972369477)) (lf 2105591) (lf 963864889196724268)) (node (node (lf 58827831894059) (lf 12818907144) (lf 58827831894059) (lf 58827831894059)) (node (lf 2072733) (lf 134152364916786) (lf 2072733) (lf 2072733)) (lf 3457321) (lf 963883583041880142))) (node (node (node (lf 11476885643) (lf 1008892084880736284) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 115455969452114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742763) (lf 3309933)) (node (node (lf 14429642887) (lf 131949449314344) (lf 14429642887) (lf 14429642887)) (node (lf 7046995977) (lf 91264028819468) (lf 7046995977) (lf 7046995977)) (lf 1135041812513980628) (lf 1008895936393117712)) (node (node (lf 4362346513) (lf 9298239979323086733370) (lf 4362346513) (lf 4362346513)) (node (lf 1761367) (lf 93469494558756) (lf 1761367) (lf 1761367)) (lf 8658034801) (lf 107214061633582)) (node (node (lf 59927477723179) (lf 9932890132) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843417) (lf 13288439878) (lf 1843417) (lf 1843417)) (lf 3359031) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 702640711002193936) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 12819185706) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852597349) (lf 103361341325372) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 11745222791) (lf 8855392004271011168284) (lf 11745222791) (lf 11745222791)) (node (lf 139100906021021) (lf 738665110243147784) (lf 139100906021021) (lf 139100906021021)) (lf 7449927759) (lf 3473785)) (node (node (lf 10537361555) (lf 1135001672419377196) (lf 10537361555) (lf 10537361555)) (node (lf 1071978770998018190) (lf 1044953867785797644) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8255332443) (lf 1008895937198424092)) (node (node (lf 10773348921001831055364) (lf 131949449314368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510288981) (lf 9002983975657512042532) (lf 6510288981) (lf 6510288981)) (lf 3375377) (lf 954870335869190202))) (node (node (node (lf 4630683653) (lf 9297933711458680799248) (lf 4630683653) (lf 4630683653)) (node (lf 12013838485) (lf 884831) (lf 12013838485) (lf 12013838485)) (node (lf 7047274535) (lf 1044953867785797700) (lf 7047274535) (lf 7047274535)) (lf 3277139)) (node (node (lf 3422724115) (lf 1008901980485435432) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253865320480) (lf 6936777487219280986120) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1657395039200723052) (lf 3539327)) (node (node (lf 846764701413228692) (lf 1008901980485582894) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 102158438002440724053245970) (lf 134150351650836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980549821) (lf 13087211560)) (node (node (lf 22542605918217) (lf 1080980466855444564) (lf 22542605918217) (lf 22542605918217)) (node (lf 1126021967331868826) (lf 11409063978) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490079) (lf 123156241842240))) (node (node (node (lf 13355901063) (lf 8265096187314162008080) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 134155384815684) (lf 1531963) (lf 1531963)) (node (lf 8121098345) (lf 1099005860212703306) (lf 8121098345) (lf 8121098345)) (lf 3490145)) (node (node (lf 10182981046450943836164) (lf 1008919572671741992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035945575865442498) (lf 8560262102494514708488) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9224480056519836713138) (lf 878297594512916496)) (node (node (lf 1826977) (lf 1008923970718318646) (lf 1826977) (lf 1826977)) (node (lf 46734814781461) (lf 972858889278668820) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 1080958479508570156)) (node (node (lf 129204361732267) (lf 1004411577682149384) (lf 129204361732267) (lf 129204361732267)) (node (lf 778327) (lf 127555966140476) (lf 778327) (lf 778327)) (lf 3244331) (lf 1080977171206242382))) (node (node (node (lf 24740152582149) (lf 774704902110019612) (lf 24740152582149) (lf 24740152582149)) (node (lf 1548349) (lf 127550597431391) (lf 1548349) (lf 1548349)) (lf 16846250155) (lf 3408241)) (node (node (lf 1777815) (lf 7822203208151649861676) (lf 1777815) (lf 1777815)) (node (lf 1477237858288304136) (lf 557068) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 8121147447) (lf 107212048367632)) (node (node (lf 10805813393) (lf 113257751363648) (lf 10805813393) (lf 10805813393)) (node (lf 103367511432038939215052822) (lf 108862657576996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8657969217) (lf 4295409699)) (node (node (lf 59926403915789) (lf 1004411578487455764) (lf 59926403915789) (lf 59926403915789)) (node (lf 1892581) (lf 127557442535506) (lf 1892581) (lf 1892581)) (lf 3506487) (lf 1135024766928781398)))) (node (node (node (node (lf 1597575) (lf 774698303698042896) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 778308) (lf 1466419) (lf 1466419)) (node (lf 7315693637) (lf 9003056046445689634876) (lf 7315693637) (lf 7315693637)) (lf 3375433)) (node (node (lf 1187857) (lf 9298167905236374257692) (lf 1187857) (lf 1187857)) (node (lf 139100905906333) (lf 9002749773083725561864) (lf 139100905906333) (lf 139100905906333)) (lf 16175194343) (lf 3219847)) (node (node (lf 12550627475) (lf 954857687056285740) (lf 12550627475) (lf 12550627475)) (node (lf 15101190289) (lf 7969732111551181389844) (lf 15101190289) (lf 15101190289)) (lf 8255135803) (lf 107212853674012)) (node (node (lf 1368103) (lf 8855392031758801862734) (lf 1368103) (lf 1368103)) (node (lf 14564384981) (lf 103365233573926) (lf 14564384981) (lf 14564384981)) (lf 3490065) (lf 1080966176089964602))) (node (node (node (lf 90169886703749) (lf 837748699823554576) (lf 90169886703749) (lf 90169886703749)) (node (lf 1351829) (lf 122608163520572) (lf 1351829) (lf 1351829)) (node (lf 16577798375) (lf 1099005860212703300) (lf 16577798375) (lf 16577798375)) (lf 3473751)) (node (node (lf 12013707411) (lf 102258876825640) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 891787497708224520) (lf 614467) (lf 614467)) (lf 17248952553) (lf 10939293760)) (node (node (lf 778273) (lf 8265096203806836424750) (lf 778273) (lf 778273)) (node (lf 133605361377491) (lf 7748434233061047418900) (lf 133605361377491) (lf 133605361377491)) (lf 1056879) (lf 94568939175980)) (node (node (lf 1333088032240467976) (lf 1008923972329013334) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 2072795) (lf 11409391658) (lf 2072795) (lf 2072795)) (lf 3260709) (lf 131954482479168))) (node (node (node (lf 2751602697) (lf 963849493148254224) (lf 2751602697) (lf 2751602697)) (node (lf 94905178124558541550600218) (lf 1004418178912763974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131957033582820) (lf 9003056058540317540434) (lf 131957033582820) (lf 131957033582820)) (lf 3228003)) (node (node (lf 14295474325) (lf 116556286296104) (lf 14295474325) (lf 14295474325)) (node (lf 5973270597) (lf 738671705165299724) (lf 5973270597) (lf 5973270597)) (lf 68727597867093) (lf 878304191582781456)) (node (node (lf 1826971) (lf 1080966172667019322) (lf 1826971) (lf 1826971)) (node (lf 64327403610133) (lf 8560235087493820203028) (lf 64327403610133) (lf 64327403610133)) (lf 2023663) (lf 107214061092910)) (node (node (lf 8633859947400709554314) (lf 1004421473286946824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827031) (lf 606276) (lf 1827031) (lf 1827031)) (lf 3408175) (lf 1135020368882270286))) (node (node (node (lf 1171471) (lf 8264916049926136627228) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 801715503818178568) (lf 33539064438813) (lf 33539064438813)) (lf 68727060930605) (lf 3506545)) (node (node (lf 1777813) (lf 1008900880973873196) (lf 1777813) (lf 1777813)) (node (lf 12175256455500754599946) (lf 16375513100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880279) (lf 774708756574732316)) (node (node (lf 303139) (lf 116556286296128) (lf 303139) (lf 303139)) (node (lf 9076798002144061571270) (lf 127554355527716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371) (lf 116561319460918)) (node (node (lf 11611226276) (lf 81371108990996) (lf 11611226276) (lf 11611226276)) (node (lf 1925351) (lf 134154915053656) (lf 1925351) (lf 1925351)) (lf 3440955) (lf 1135026965952036954)))) (node (node (node (node (lf 872488965) (lf 1080943082922639376) (lf 872488965) (lf 872488965)) (node (lf 11289920815357025861650) (lf 1564746) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6778560549) (lf 108858899480644) (lf 6778560549) (lf 6778560549)) (lf 3162443)) (node (node (lf 1224996691971784716) (lf 837764092583575592) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516151) (lf 103363220307976) (lf 516151) (lf 516151)) (lf 16040943791) (lf 3441021)) (node (node (lf 14698373275) (lf 8265123224305089069100) (lf 14698373275) (lf 14698373275)) (node (lf 1974417) (lf 93468420816916) (lf 1974417) (lf 1974417)) (lf 16846250203) (lf 102265520603176)) (node (node (lf 56628540153895) (lf 1008919574282502222) (lf 56628540153895) (lf 56628540153895)) (node (lf 1794139) (lf 127554489745446) (lf 1794139) (lf 1794139)) (lf 3293461) (lf 1135014320964337722))) (node (node (node (lf 4765048839) (lf 963849490866372624) (lf 4765048839) (lf 4765048839)) (node (lf 16443220133) (lf 122608834625604) (lf 16443220133) (lf 16443220133)) (node (lf 16040911015) (lf 8560235114981610897478) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 12013756563) (lf 116553870213160) (lf 12013756563) (lf 12013756563)) (node (lf 6778691653) (lf 74774039003144) (lf 6778691653) (lf 6778691653)) (lf 7852679219) (lf 119857706909763)) (node (node (lf 188431) (lf 102258876825654) (lf 188431) (lf 188431)) (node (lf 8929188018558074372242) (lf 81368827068436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1007711) (lf 94568939257900)) (node (node (lf 32438747504683) (lf 9298167939321234718810) (lf 32438747504683) (lf 32438747504683)) (node (lf 2072801) (lf 108863597101106) (lf 2072801) (lf 2072801)) (lf 3227943) (lf 13087211584))) (node (node (node (lf 2885787659) (lf 9298167898639304491024) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393259) (lf 1099000917913403462) (lf 138001394393259) (lf 138001394393259)) (node (lf 16108036326) (lf 1099005860212736104) (lf 16108036326) (lf 16108036326)) (lf 3424613)) (node (node (lf 1237015) (lf 1008926169741606952) (lf 1237015) (lf 1237015)) (node (lf 5973270537) (lf 81368826675212) (lf 5973270537) (lf 5973270537)) (lf 13724936101522781798484) (lf 927848735286345744)) (node (node (lf 8191210140627507527822) (lf 8265105217603160948794) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443416787) (lf 9003056024455457079316) (lf 16443416787) (lf 16443416787)) (lf 8658067577) (lf 954870335063883822)) (node (node (lf 33538124898341) (lf 14965833740) (lf 33538124898341) (lf 33538124898341)) (node (lf 1585320401457315872) (lf 884804) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162419) (lf 1008922871206674499))) (node (node (node (lf 5301739535) (lf 8855274910680699322396) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311917) (lf 81372987424776) (lf 68723839311917) (lf 68723839311917)) (lf 13429788191944845590572) (lf 3277173)) (node (node (lf 1777801) (lf 8264979109117012951084) (lf 1777801) (lf 1777801)) (node (lf 61028197556295) (lf 108856349327372) (lf 61028197556295) (lf 61028197556295)) (lf 113643749955258445950943320) (lf 107212853133340)) (node (node (lf 1351843) (lf 117655797940288) (lf 1351843) (lf 1351843)) (node (lf 9076798001593970114710) (lf 972867685371641892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443) (lf 123156241842230)) (node (node (lf 1433647) (lf 122606552907812) (lf 1433647) (lf 1433647)) (node (lf 1990891) (lf 846774591044419634) (lf 1990891) (lf 1990891)) (lf 3375425) (lf 1135030262339436640))))))
set_option maxRecDepth 524288 in
private def p18412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8a2d6c60b0b59182630586088bf7182c2fd45f18c1617c22eec60b0bb9172e30585ca8b33182c2cc41458ca205122d3c6510b4d18b6328862c8c3b194432145978ca2165a2fec6510c3900162fe80048b7717f42dd458d8bfa16322f2c5fd0bc915fe322857e8b1719142c546318c8a18c2339c6750ce518ae33a862a8c3719d430d45d98cea17622e3c6750b8d108634684208c6b1a3431a46198d1a1862335c69d0d3518fe34e863e8beb1a742fa46598d5219622c1c6a90b0518f6354863c8c671aa431946278d52189a2f9c6a90be5179e35485e68cbf19ac33f46218d0a18822c4c6850b11195634a86548aef1a542bb45458d5e151232ec6ad0a89196e35585448cb31a9c2a244218cbe10821f6c65907d9195e32b83ec8cab19541f645b18cba0fb22d7c65b07d905162d781448b5b16c40a245ab8b5a05122c1c5ab028900162c180048aff15fc002457b8af600122bcc579000915de2bb800484b30a7412c4255853a095212bc29d04ad0e961e683a486db0f3c1b6436f879e0dba182c3d106090c261e8830885ef0adc17b42fb856e0bea17ac2b705e90f761e583dc87bf0f2c1ef43e182d60f8267cc2a319f133661eb8cd899530a8c6544ce7857a339a674c169199532b62b88cac99a711ac6694cbf899a32fa648c2b31921324e20c8c92993f011c64f4cab853a32aa240c2a50901083e152820e842b0a9410a430f87b20c3a0e9c18303a5075e0c181d683ab060c0ea433b857a0cea136c2a304d9099e151826684cb0a8c13241ad830206b20d4c181035107660c181d886870af41a1433d857a0cf20d3c181034d0b5615d82d486ff0f5c1bf437d87ae0df21bdc3d706f508860c2822083b7060c0ed42d385760b4a167c2bb059d0b4615d82d086830af41a0437787ae0dda1bcc3d706f10ebe1ea83ae99c30af46704407880e33a223ec18108f9171634685c499c7039467181008c73194431c45eb8d1a17aa311c6230439341624d84b89a07044c0974d018b3e1a02614c08f011600725a1c00f07ea06521f0c3cb0ae20f825a0cb4306920d5c1a98b4096ab09cc6754b4396aa0d441a68b4296ab2d541ac8c2899ff0a94043848099fb041c0934c2b86b20d44615411d823a020c0af45a98c1616a2675c16b19d533ee0868517064e0e9267cc51b04cd0f961e583e499ef10ec22e4495892e12542044cf5879615a42ca84ff19e7192c345c68d0d1533c61e5816507c133be4ba897d064e2612676c5730a61338e1eb85bf19c613e41be4bf197c22cbc1a78bf099d70f2c2b883e1195e0ab2674c3fb002e06b2134c2a304d1174e233805f07da072432e85fd0ba5339e05c834099cb1104671c045035933861ea83d706751106220843f0ab908760be821c99bf07c45704ca98a3609a22c2c57319510cfe15e833e89830aec21c82d28863060421d81a8848b01f410241a58862130412283ed034a161432e426b854609aa109c2a5042533765748aed03ce2bd2251c20f0946127c2044c4182f6017c0e54c2f988230bc1708c1a98830b9c16d8c4099b715842944cd981ca0dea63dc2b708d631ec6694cd78056334266ac14702a20402669c17b00c6072a668c4170581184e322861298df02c40168351191a175664480cc8b3f19142cf45cf8c2a16862fe85a08b7f110c637459587220f82278c1690ada0f2c24482a100fa093c323864d0d5219d42d585d50d4e16543398ccf040a027c05084af096206f4217803b00be007c233840d039617442e786450d0a15fc32b85bf000a0fb40d280e109e205142a281030a1209aa667c489054201f4101466f8d361a743374ccd891211dc25742ab8aca0aaa665c3cb0ada0f8a63ec41518f9332663f85b2998f12fc1ab80af019a0874662c5df0b35330e03181c88bbf1a542ef4cc196da06bc5cc4cbf81860d0a125c29f049532f62128194995b0a6c6564cbb8d52175265ccb13035e2c6a65bc6490b471a742d1419582fe06520d5c181035531be0c08c6e996b04241d34cb3891212c2658c3cb02d632b41f18caf8c0e193e328864e995b05ac1574cab8a2e043412a4ca9892a157264ec3ed193a11fa653c359015e033a652c413031d328e28d855c9943198c2da4c9f87ea0fbc1694c9d8cc21a5432a4c9382ee00a46494c9b88ca11ea64cc46703d211ea64bc60f0cc71a143314c958a4a137a649c1ef0321187e30f86950c19324620d802f06b20b02647c3510162033a646c41d0321322e0b2814507c216ac35486468b23028434d869d0b2132262db859d8cd61672643c61f0d2a161a240c49b042511f621d804d03590fa624083e908f93216232847e8c47177c34a867a84230a9410845c187b2129418745858b0a17022e6c6230b99320e2a284b10d4e1aa43364c818d2a187a63fc6950b9931f6292847e8c5f03940af457d8afa18ba2f1c57d0bc531ee17c85818b02174263cc47f0d2f187c311c6950cc116f634b85bc841b0a9410645818b02188a63bc0a318eb1934639c6750b2931c603e80a098df01440d64c6d8be61aa434c42ad85360ab2635c071013131a657481ef176d319e5708b7903d22d9a632c1ef15ed2b0e16c82e705c62b0a0c6c17703192b5e024804d02bd29c66328a71003e008c56b4a7198ca29f40148a7098cb0084013802d14e5318e0f881e715d131860f381ed16cd) (ReplayFast.packedGroup 6 0x5e40ce819f19bd36560b18d949c2b107c01881909bdb107c0188dec9c27000c10f4ded9bda0642708c46708fd383e30486929c1b087c2f285b09c1715ac28086930c120aba704c56b055d381e067859d0c220b02702c41b005e381430a82c09c0b02bc2d080cc8b3715dc2cd4e03819a16743088c90992f0b0464b847a9c030d3c5114dff9bda063264ac351097a32526feca31069a288a6f8c34f058137b66f885b89bd717ac2c94ca183de063250dcca108f528366f58a29141a37746f68a1b05c2271a6fdc4c7067d37e605880cc9bd7283415284308a5f108c2978dea9bef0b6c50d44dd8c2212fc32f84dc9beb017c0394def881e37ba0a2c3d101020512322c0af0c8937be25f8dee9bdb0a942d3c44300a206aa093c5a7024d11ae0308dec80c7018c23582fa9be7018403a4df18c260b026f7c4fd06ae13726f6c5b90b1601d26f5c4c709cd37a615180c3099a08826f3cd01019937960668d0109b9378e02f80748b1316242da4645819a32243224de1805a0334644818e8b6f064426e865f0b6d377e25f84dc9bbb0a9402281a69bb712242574dd9853a143432c4dd78ade35460b38d509bab060c0c0820e8a5714342954dd389da0e3427f4dd18b3603326c4c0811b1118de07281008c57151c2ab84b88a6f01fc31b86330c56191c18485371b9134262b18d089b9f020c042801c9b9b016c02c801c9a5b34b41574dcb820e143412a4d9382d2364a6e4c16907c9371e27a80e3049935ce14181bf1ae537165f282db17b9169633985a49b8705940848cb7996e0f926e0caf303de2dda6dfc44f11c136f65ba8bf503de2bc26ddc50b1a1531965bd8c6517f936e62768500821f043c09740bd818202f40af4db795560b6c5f34db582260a1c0974d2b82d617fc6954db396d62bb40f08bac9b6309c46d7c1bf1a9136b60b58d2a88c301c4570445f88be0fbc2304d8b82c215b46c54dab9aee027e63a809e9b1f12946c74da988de07626d3cd1712dd35d6285852a89e335d42784da58c5619326d1c0e506f934261f28d090a51342e2b18d0a9b1f024c1094d67890e163c2cb86270cee363a666c56102c211dc0388ccc8c53359c31441198232057a6d0c39706f9367e01d842f19bd3676221805105a9345e0498d168ba3163430a457f839600ec2bf85d09b3734241f24d9982d634a26cbc63f0c91365615681290b4f169c3034d9380fe027a6c8c0e506fd35c60838d708223043c088801c9ae309ec6b84d8f86120b742584d8d88a6015c2cc4d85891201f4323864d197631cc3398ccf1b0a027a6c5cd7519d1362624983069b0f124c1014d8583d212ba6c1c5b3097e19526c0c6070c9e0f926a6c1131a9935fe01580749afb041c13981289af70a0415544f384f613ca6bcc07d013d35de2b183e29aeb19343398c730c8e32ec03e8489196609140d980a09a9b07346a6855104d535ce0838d718a1a095a317c3d70c5d35be2b28d6d855a14ac6b5c66b0c0134162228d048c37186c3264d69837e095a6b3c63506dd347e68f84ae9ac301c46b04d65841a084c24f81d89ac731d41f24d6180fa06fc04f8ccf08e332ec2c741cf839e11c26afc0810611357629083ae9ab70e246acc2c51aaf13d4071836e89e71434083829d0ac605941e586470c9217cc2d1866b04ae095409381290a5614a463d805f08ce12fc057847b0cc231fc2ef86550392087427984910cb135560b880a89a4f121c6934d5380fe0c2417084b09aa30ab4696809e9a9712246a54d4f810e35360e682109a9734c433c84ae9a93043428b82569a8f06bc04c4d459a1e027a6a1c10d074d35060ed81f69a7f06f40fb4d3d829605640804d0b9a160f8a69dc057014134e628583a69a6f10640f78c931a6b328423f4d33827612ce0f08256895b12cc29b84ac9a63058c697c56f055934b62cb86069a5715c41564cb7996e04a2694c571055a32bc1f14d2780fe0c1a692c6730961348e24382c50611348629982ac8cf3182433c4d1f9a320f9268ec2c505d9010e021805c9a370f8c68cc64f0ced345e25282109a2b10e422e4d1386b229fa688cb4117e1166605085990961343e63985a48afb15f43084d0d8a160e92337c66f0a55342e2958d098cd61922683cce919f731d40504cf583662dda672c6130b5d338e32c864680870104021815e99bf15fc2d74c7798ee33a2668c1450cb9333604f84af0b33166433c4cc78a1619d2661c07f014132d65b6841b16f532c62b183e4994f0d345914ca58936083a646c5fb0ca5322e0de825698f714a420a852a89e30a8c27845d382f6174a638c3cb191531be0c08ce298d70e4467a41a582f20692251c2a509451abe0c08ce48d5b05f466345958ad21652355c56119991aa614d8cb08d4f0584635411d87aa047234ec3cd19f5161628c85848d37018c63d469583da337a122c2a104890aae14d82aa8d1b05dc63746858566334233fc46b198519d61e68cb48ca300b4646464582ee3292321c02f194d0abe14d82ae84070a8410141cb82f6072a0e4c17b0391182e0b38c7087c70f2c1f1424d853e09320d1c17903450816150820484030a8410042f9856e0be2124c29f0491063e0bb818e832305dc0c8421f82fa087a154c29b05510a9e14d82a685830acc160432f85720cba196c2b906590e9e1e683a6860f0f4418343a3879a)) (q (ReplayFast.packedGroup 6 0x2dbe5b781e3176131866308bb703be2de2631cbad03d22f420f2c1e518c62eda692c56f1a4a34c2135c28904d53b960df8d869dc73a942278e389dc3113c2584edf97e62f8c16c8bda9d7b15bc157494f89da253a124c4ef0491329e2b784ae964f329c5934d199a3212b268fc56d1a3d16260f08588991b33e475e8ca88187030c1b249699cda32346b8488192d209d4140888092d3226c13989689dbb04e412a4d0989ae0e446844edb852607f276cc1831c4b05fc0f9476f8ede13cc49f45e99c4a17a276bc4e104853b362b58ecc926b01fc03e893498bb0f9c62e4ed5850a09aa668c16b07c90e2e2b484ed07163342769c4ef1d153b460b48e849d9f0ecc1a183649d9b157c4c64e8182263a041344ecb852207f230dc61b05d93b262b582ac9d8f1a2c7414e978ad215ac4c44e8b8ad63a5a4abc46d03b5221e2118434887b10f4167414982923a2a253c3ef094d1d4e4c8888704f6255a264c4c90ea53b160c1817f03ed3b0e7618ec50ff93b0e1ca8ec29d8b0e243f64ec3871a1faa617c1f904d2076a253c3f1094d253e277894e8097012c169436f89da0b14617836e91bb238c1c488dc9d2b39dc74a4ec180ce057a655c21719551d4e3a983649d33060c0c287a91d321e2a743c3cb1d0e33c275fc46d03a9133e2228e82866f0cdc26742ab82c60a041558e0f1d653af608d81d6905f3a9c4174ebb8aa2152414a85309d733764286827b0d3214a275bc44f0a0910d621a845686670e5c1994eb590f20a044944eb38abe135c2804e8d847214c21bdc44f1d050dde119853081cf0dec1bb80e705a51d4e0c282bd099a10223a8c7510ea610223a6c74b0e9a10225c3c91912460e2448d4919872a0e3448c4b81970e0b6c5c04535889e3a32283c183030239f2199c33319b1140e28385350a053ac626b85289d5f05944074da181ca3682756c06503ad366e04084f581c613d2314cd9b0a5513d616284f50c513aae140887685df11541774ea98ad20f92314c62906113a9e1408cea9d4b15b41f24ea38ada0f72617c13f06112aee6178aba96fb0b9c1708b7c9d430b946de461781c6185a63ac169072a0f9463a809a9d3f193c1ee463f8c7e18026fac0871aa916260148df50b12063274ec3591bd93a6e169808f04193a162b48e849d33047c1364e97855a37767078504958713bc6ee4abb959e2b0c55d4e9382a63a4c1064ac995922b4c16c8ac09d2b03fc075837c9a3b0c2c02882d28c2f0b1468e836f0c66185a30dc61b07c93a4e12e80671ac93a4612e81d89d1f0b141b74e8d88aa229a745c15901513a2617082e7183d3a1e28b8ce29d0b0e54668ccd107c93a0e27785049d03089c0974ce599ca324273fc0470981188631085049cfb021c1064e2b9c56229a2cdc8a1115609d444f40cf8b36033a73dc14702a602a20b7c16f025d39e64648279116d39de02382d29ceb177c10f4e73897e02bc10f4e2b889e22a2713c0cf000601d2104c20903a938662a885491c31175601485d48ba707a42e94df1805e37c26eec55f1c55310620a8c408c8b00b43224dc19b822fe26a5c56f1a951abe6ee86ae813f05a404f4ca180523282651c2a3194505de0bb8e26991f009c6474e7180560b02642c4171909051615081449a9b0a2c6a64d2982d234a22cac3cb0b2907260f481c89cdf09f4698434b868a0d2a70bc0311c2d372e13d8dca9af7058c6bd4e6d82ca35da66bc2b319ad19fe0bd867e8ca305dc3284e6b806a32f20e4c05f08ce0722734c435086e1572715c3911c55399e277824a9c5b07347164e6587c636941844e6387f60fd422b4e61887a0b4a72fc04b02bd397650681af138d396e1ec808902bd354e243807f0c0e18142cb862d0ce6354c050409f80fa027c67446a98ae21aa26bec4770ac212ba670c07f090e0c2208cc171023a37341ea811886970d2c1ab8355149e3384522469d821235f21c1c3830d3a365c1ef4e5982d235da6bec165025135160b1807100fe35146be4e578c1232b210ec4bf0439188e05784bf0c4637ba72ac12f0a620f22729c1911ca316e42cf80c69c9f0b7416c8a4898ef05a463b49e9846e27a2726c35f19c1174616085d100e9392e6408c949c670d847194e4982d615c4723c2af195e0f82722c0971c8712a41914e4180fe05a46b1cd63014138fe1fc82ce9c0734642574cf389fe1886345865a8af715ec3108c9499a333cc28245ab8c6a16aa1b5c4bf09bd0ae630f86848193009c05882b9069e032466b4369816200bc701430186d60da418082ff19a137fe0188dfe819b0334680cd0109bd361e0408d869c7b059471c83e28193173c0644e3b8ada33a471ccd19096138de2b782a89a4b34943024e359ad614a2719c3d707aa38c2670c4c719c138c605c833c997f0af465f4e2f808e0b42716c521023e09aa6b6c5650a1635b264bc465082e325a715c3cb09ae16546798500994715cc6514cc5815e12fc0668cc5043d38a621d81ac9c4f07bc3284e258bea0952711c5bb1925323e0928c8e9c43075c1fb81aa9c3f07dc0fe828503b5387603080729c3703f4077815e875f04541d74c9580c20be623282f89883325409286810b3e323a2dec46703d231022bcc5bd0af117562ea8c929c33138c2984c7980c2119463c82f89c2f00a40118a78838b15ac1568e0f0a01070e0e281c3033b) (ReplayFast.packedGroup 6 0x340a685c0ff1a6933661ca88ae92cf09d4295461b872a115430d487f872e3362405c1651a15097e237825f03b51d4e753880a89431d4c250887f0502259a250c27309412d7e11881f884a308dc5af823904a12d7e1a9835916b109465af835518b5072e1288e1303950876084821c86030a8418083769c5b05941f14af582d23aa20f2c26f03ca337234ac69516f207ac57a4d97884e065222bc3f907e6115a698c4ed071a3ada669c2731a6117360f3847f0b9a334a665c10704f604a210ec1651996365c1d241a18bbe05e425f80af0caa15dc0d0821c9bcb0fe41f9845c826b12f40588de481470a14716409d813a04d40514d018ace180c302868b0ce634042824ec189aa11cc2934ebb8aca04246ca43a787c6365c1d34ea38a76095268ccd1919d13a5e0e980651d8138e6244856d1c7236026cdc56d1b0a36026b0c1611ac135ae22881b8988b105c208841b18bd11661fb83f108b1306e6228c1a9943060c6504579822204ba0d1c579034535762c68cc98cd231f2657c4931b3500fe0bc803e859f0f5c1ec82ce988b31141a68c3c970336046578ebc859f10e41674b7d876e266a586c5291ad63b22533c6090559292e533834f1495147e08f8d5c8a3b147428f8408960b0dc4528457d86e20cea17bc3d1079a0bda196c3cd079e0d3425e86850afa0cb217ac3d1079a119417a42f780c20bda19ec3ab06820cf427b8da295af119417d42d3850234a2028c05105a506ae56b81aa95232c1458682d9161d110e5488b7d17010b4e22182d2952b33240c84a91952a2a3c16c8a909d2b13e41be4da984be36a2045c49b0902022c1074e9387ee0fc422e4aa385ae2a8a2dbc41d0b6d022e04581d89d1f130421c804b00a21202636cc6d04ad391e26284c30ab938f60b0828300e204a270ec50b0a4d34ee0b38d3a9c1b059c13882ac9c07124c0cc82449bbb15bc0b58e469a5b059c6964d839c3a321c64a4d2d9a5a02826c0c56d1b91357e2b38dc90c961934345867309fe34062a084b08c87106c32184bf1a012ec6244807d1b192a9e5d88aa717e60b9c5ed4bb197620ba41718aa09a4b156c6e2436f871a0dba21ecd9d0426129421e4cdf9baa00746148045042532860c082148cf3059c33c4c8d82ce0ab2634c1670ade354c1564c678ace3b821b7c4870ace113c25886710cee18d41b7418f805a39440c7436f8c5a0dba620c31112dd2f661fc845692d70c444b54bb797b230da5cecea31de23bba55cc4ed071a3a3a54dc3f900952466023805c9133235c22788d4910f2fbc5ee834f165521866ee82ae8aa3180c2ff85eb0be63b7412545498ace3b8a068c56b02d632b41ca8d80819718b42ed400181a2000406544e38ada38f2270c27510c1129e43188c904f622da250c275113112762b68563132112660138c40892f15a4766426b8a3609aa21ac5671d2d0dde2498d5e841311b410443338832328218bc4f706650c061e88300861705f4706417b99be3b6c18584971536126473b817b09c611742ad417b86162a6c2a885490a6203fc19085570932125c74a8223093632341bb8cdf1cee12d43578b8702f50c2e66f8edb19be2a6c21a84a5093a128455c8c8d01fe0c5c22f830b09c6138411a8b9d18c21d341ca87508617117c21a8a9b0a9203fc18b84a5191a0ddc66f85510906155c2988ebb04de088c1858bb70d5e368c0bd84a71b051abe63381e318d2078457a455983622e8221aca9b086a221c07f8e031dbd129e48c84531a4a243221aca9b1c06156425384350ab703fc76f4559810e15442a485311536156c2ac817101d6057c3578e929d473bbc47ac35306aa2cba477c8f5033223ba692c6a91a4a21da746c5c50c05380e0238e609beb03ac0af4b9d96ea2fcc5d98bcd173a077c0d88acc9a6b2dd45f981b117392ae60228ab897b3315c1a78b5e964f2f645938bf09a5f2bcc0d88ae49a3b2f3c5b581b1172d0dde2a8854904760dda54dc31f15352ede6978bb6887f15b47018ea2835310fc0d44d1b8ada346c2574a9b99be3b6c66f8a9b08be33d421f8d1d1b892a6e18e8a9b1a5e37d46464a9b88be2aac5fc82e717bd2a4e5678a9b03622a4a697ccb503c7319c0f18c68976f2bd45bc8bb703c232d266fc5510a9208c47464c8d8aa215242368ebf051234d464645d5815e175265ac8a10d5222920a4c149020119e633c8d2e988f0b9c16d8c4691fb115422989ae8cf319e46534873920a21cc13988fc959b228472488a4807f00fc66f4ab9887e06aa545ccb5150f107420f8be095072ae45418a87069a2a2a55ccab906b20d3c5664ab995820d4455c4ef197ee0d645944eef97c22f6c1ab8b2299eb33d45548eef151933d67788cf516c13bc60da81af173d2f665f8835106b22f62777c1b503622a62776c4bd09bd3bae54681e315393ba611d81009c332f746f68b769b8b37145548aa305b22a826e2cdc505c20b9c5ea4d919b220e7224ac5510a9214c470c84e109293b9e461886704e622e26c1c90b0d52248246ec8dd071a0e5446d4be3954e2f6c16d8be29a6b08a42984af183de34d20bdcbf517662fdc5f98af117c636f45ba8b29178210340bd8467004e0ad42168d83032136de6db8bde9dbf3b7c5f2cee717ca0b5c5ee4ee785ba0b8c5ea4c6198c236ca214c4e308512ec655482e517b92ebe5d781e316d9))) (q (q (ReplayFast.packedGroup 6 0x1cb422e83190ff2101c375855f0f02038c69886910c722ae418a87cc880f1e8c0b087911b190c663968455057603fc18c86eb00ae3b74562431986ce0c643e68781080e32bc67f87649017042433a46b5872e1ad23f4c7d90f560d9c3d1844f19e51f6627787808f2301fc03e87908f8709ec67e47bf863e1e623dbc56906ce14043c4c4ef0f111e0e22787828f6713bc37f478d85b213fa392c5651a590d9e3c6872506ce3b0a3d5c29b054205ec3b247a78fe6147c3ca47a58ade12c23d1c48709121e463e68ee10ec91e3639283bd070a0e343f247258e4a1e343ec83930fd91e361de8ec28ee70f1c388475b88060fd420083fb0e221e543a6816d01aa340a3a0cee10ebd049e0938c8c8e4b0e0435a47078f22147c3f446db8a16159429446b585760af477a467580e23652279c3a11b7a025a22dc1570ab90e8604b81dd16850c260bd875e812f2f6c5f58097082e19d204bc675074201840158309060e005c1fa83fb001e017404b80730b1a18543348e71193612a422d843f048213ca33ac2bb18860b6433a8c588cef187c64a458382260992279c2bd16522f6c1a78bec86130c241d0c3a105762a42184cbdb060e005c1fa83fb001e0aec184858309e50c265ed867705b20c2433a8c4a86132f6c0158307002e003c030805d012e0c2233bcbdb00560c1c00b800f057630ec030867700e6025c02e467797b60aec5c2841f057a30f4183858d0c2a37c40798b4a8ceb0c1c00b83f507f6003c2c1c05d063e116a279cb8505b22e2a21fc2bb057a306c16c8c53069a316a210c41f1bfd0e861fa83fb08b90c26039858b0b723852183c2bb17c50c0620f818c85e7122424387d31dc21d9a178c2bd168230cc5ad834f18a90b2622284b8858f07a427941cd853e0a843ab409b82f61d6c16487a309260b1c3d981cd0e0e059404d831f1ace1eda164c315013507360e683c70f85026e04d87b3058f07341df87c28137026c3db86db02f61d6c04f81cd0f860b1c1db87aa858f1b6c0bd809b0f6e05a43ad84891a360b1c2b68ce91b0a073471d840d18f2191c65d8245085e333c233863d0f861ad415883c7193a1c1c2878674858f1b6c0b4809b0f6e15b40bd875b091201f46748e3b1cca193463982e10141026e0bd875b0db601f40e687c305421ad415882bb057a12a433b83010f4a0f1c1db83bf0e0e1eac3d9816102120f3418987a31de63bbc32586470c9a193c313858318e60c2418380df058e0b2416282f305e21e9c1bf877309d203843df85690cba3a1c28783a10f1a026c038806d0e82001414686690b6207f41f4844d09b20afc0c3842081370af404d82db16050c060e683c30f8507360e687b30ac60c0436d816907c6191c0e687b302f61d6c2b183cb1a9e0a8433b8f050cb10c060e687b30ac60f2c6a7817b0eb60a8418f87b709123bcc78341cd9dc6202c3d9830102c20732180c3010f7e157c6a7867702f61d6c150872510161ecc6ad8545020e10fc2d68f030f4e038c3b94d5b87a2356a180c80b0f660c043d3837981ca0de2180c301026635d43df855f0cee05ec3ad82a11a9e1c9415e878d0a3e1eac1e6865b0c6a2ae2180cd751a9e0af43c6851f0f5604243df855f0e4a05ec3ad82a10cee0f3432e861d074a34e4316854510161ecc21f85ad1e060c043d34f0381be0de26bac80b0f66356e18887a29a9f0af42868d5a901719dc3df855f0e4a05ec3ad82a1057a0f2c0b28ef307ca191c327865d1bb2356a33bc17b0eb6122424987b706261e8a21fc17b0eb601f404086db062a1e8a0e6c31d0db505ee0bd8677087e1f0c0e6878d0e0e202c18e87b312d206f45afcb5f03ed202e0bd8677087e1f0c0e6878d0a1a353c78187b70e0e1d0423b880b063a1eca0e6c17b0cee10fc3e18f030f6e158415e851f0f561c1c6a781cd0e8211dc6ba86a30c9e0c7473687b2839b073414281f89a9f19dc21f817b0f861c1c043827b05061e343a081cd080e08320bdc677010e05ec20382129a9b05ec6a7443f878e19dc21f87c31e061edc2b08ee10f46121c0438d4d0f1a143414e83d1063a0f143d987a5071e3c1e74f865d1e0b1c943df443f8cee0c7c3a083c70f861edc23b8ee10f46121c1e283c10f4a1ecc1c7843e9e070c7c33b45998ace1662780c07f090e36322ccc07f090e11442cc4d0f85760af41e583cf07a21f343e383991de90de615d82bd07320de234ecd0f0d393bfe11886ae9dfb15a41ca83dc9df73bec3fe856d10053bee2b385690ff13be62798e6c9def07340fc4ef581ca0de2392c4ef0ee519de77087a30db619dc18d87b302d201fc77a83c70f8635dc3268c7301421c9436d4ef58db63bd4392c0570e493bd633b831b0f661b6c0b48ee10f461c1c777864d18e6330a779c3950f7d3bbe73683df0f860e3c1e187a49acf1efc2a4c3950a9119de33b80530576398c6e246778f6e1b6c6b3856d0cee1eca6b3c6db0f6e3b843d1807f0cee1ecc0b480a118e619346b38d808cef3b843d1848700fe3bbc05085970cee319c3df452b84f614aa777c1611dc70f043834ee1894a3b826adc78d0a16147c3d54537858a356c1c485369dc30aec049830e9dbb0b1418987cc9d9b364c2388d868b83024c2e048d791ae238c1c988d291af0e541c788d69a1309d46844e61872a0e3c4bb4e139b1e39841094d038516) (ReplayFast.packedGroup 6 0x4a60948768828315a41ef40ad857a142428b83af0fed017e04d810301be017c056880102ca0d9c2b483e50ca618241398dac8253124c24487d70626201a056c10301be017c0a080ad0ace04a20a0c51707621fda056c0df00be02b418887d6815b037c02f80ad02530c6c40340ad81be017c056831d0de502b61e8810301be017c3c4829d090e1974316807f06f2348c3f7405f80be058c04d405f80be343c1c183190f8a079c081855f015a1d7c0bd8129090e122c247814106320e0c3f1817b0d7209ec081855f0a1a041c1b382b10ca61a941f2852918f614ac3f084d30cae0c8433186e10cea11ea0a0c27b14cd04a62af850d053a15143048d7a815b143414e83670926151432e85fb0c9e35cc1f2809707ce1f8202fc38303ce09ec081855f0a1a041c14e831905623b8418a83130ebe1b843f1816100fa122422581410a8a3ae42d485dd0bf6135409487c3199e08146e5805f004e02b40e381a11ba1112e1b38c7106221f821c1c1030abe09ec28684d70a521a943048d7b0135037e1db80de85e3121c163c44f1905079e081831909d5037e1df810306ce037c2b981e70fe615a41638097063e1b940b483e50c961a2c08187f30ad20c641b382bb057a36442ab84b9099e1df2163c56906261f24163831f0dc90b1e1b38dc90c8e194c65d86091c1a05ec772876283cf037c04d81e7063e1bac18987cd0ae6040c18c836705760af40b387731a8a09cc04b8d910aae1e041648ed283cf0f1c08185690626145c1e68573053a0d9c25787b30e161bfc0f3817b0df6124c17841e78ad20f8432586470d16196474184830591037e06f87f901360d9c6758273078e1c5206fcefb0a460a7408183670562037c35e87f303ce0f2c16387c91dc20c543b186e5091205a46c087a71c72191c68f844708961964288851519390b1e1e581e7053a121c16386590a2214541c144af81360d9c5aa4383890e1af4291809b06ce334432986090c9a19cc0b582b1055a347c2588271088e112c64e42c786ce12ba06fcefb053a040c1e6851701be1f643d186590cda1e8c63340df9df60d9c06f82c7062a0e0c24384890eba39240bd44eb89de1dda257c64719a2026a1c1cefb0a2e0f3414e836707ba191c32c84e906320d9c15d82bd1b2213ca179c3a11b790bc632c8778858f145c1e6829d02061b4c27782c70cb2191c77e42c7890e122436f8ee10d9d037e0868517079a0a74081831906ce05a46c0864701be13b41c182c681bf0d9c6c08647079a040c18c80df0eee13bc163c659090e12243a087c481bf0d9c6c086470c7a05a41e68523074e0e9419480df0d760b1c2778659090e12243e38ee10ec10b1e1b38d810c9a19cc323816905620bcc32c84af1c7613ac232844b193a2e043d3817b0ead037e1b38d810ca6191c0b482bb057a0b1c179865909d20dfc06f85ad00fa01fc17842f3890e1224178c7751dc21d5a163c3671b02192c345837a83cf13bc3be41038e5e1fb43fe83cb06320d9c15d82bd0206200c77d82f30c52191c278865909d2144c3b381e70dde1e9c16341e78a261d9c314864d0ce6191c65d82f10fea040c40182f30fda3bec3fe8367062a1f4c2578d870a1e11dc0f381e91012370c1e387168a271fb431481031df6200c179864d0ce612bc08188030c52194c304817b0a1e11dc40483c71cde1c5a287c7ed0ffa0f2c314864702063bec40182f30e5e13c432c84e906320d9c15d82bd058d13c6314864d0ce631cc32386270fda1ff417887f50206200c17986c10562142c289850f09e23b840bd87d30b9a1bbc6538d931a52338471d81f1085a103464e45cd89e205ec17887f50a2e1e6c28588090c52194c30481031006100c1fa840107f60f1c38b8e6f1a9a1d42278c2f10fea145c3cd85130a1618a432686730c8e189c65d87ed0ffa040c40182f31df61b041b38767013605ac67587a51a3e09bc20684f10dde0c543e98d890b9a361a278c367056205a43d384f08e5f0a6c150817b0ecd18a63f687fd02063bec1efc36707b90bc617883b90e2d0bc618c87ed0ffa0edc40482bd0a3e1e6c286829d0206200c1798efb07960d9c15d816519e209ec32386290cb211dc27482c79b22025a081c7ed0ffa1b041b382b1057a12a4081851f076e1e6c404856307721c5c0b28cf104f6041c3238629196e17cc1638d708207040c1e3871701361fb43fe83130fa60594178864d18e60c7c377807f1a761cba178c7ed0ffa0d9c1ef41038fda0c643fa840307ea139c40483c9063e1e1428587ed0ffa1bbc72c86470c7a0bc41d28103021a1e6c06a82870fcb05b409742f18fda1ff472c8647053e142c2b180d506261f4c3f687fd07960c643f2836705760af41788b0306a20d3c6138c2105fe1964594c4e91b212c0e18c87e506ce0bc418987d30fda1ff41e582bb057a2c0c6c884e90cb20bfc59f834d16a52c0e15d8b4d069a2cf23f6c7ed07621fd23f6c3110fa60c643f2836705760af41bc87ed058a0c9c1f38c3c95731154768478386ce140428184ef0f050c661e183189523191c313864b0c6a2ae4162813f06091fae2b48cf08f4f05a46cd4791857a19646ec850b0f4d1d960b48cfa86330ef43b283188ef3191c1ee476586ce392404d46b589de1de2203cceb01350c661b384f3078a1ad43f588010e221ff42af83f507f6)) (q (ReplayFast.packedGroup 6 0x13ca00cc14100be040c1b387950e061fac325868b0f7e017c0a08795020615a41b3837b0ed9003e0078017878e02d2007c00f0d9205043888319002e025c081836715ea192c34582bb057a00646c882f2812f0d9c13784068033155c2a380b500be1c0c28d810302821c442b487b306ce14c426884ff088a113c25c8714802f0504388810306ce2bd4325868b016a017c381851b0ad21ecc18c82bb057a025c37c8d91051a151c06f8530801f050418c8019073a003c1b3801700ba0c1a00cc141016a006420082bb057a03941bf85470aae153c05683231dc20c3c0bd815304d6075c1468531045209a2056c2bb057a03941bf854f0aae151c27480b506260edc0e6809b016a079c298826f015a040c2b5814106ce33ac375880b0fe5079e26882c902c6040c2b5814106ce100c1fa840107f613fc348864f06521e043a6827d1da507360a080b502060d9c04d81cd19da13440f386910c9e165c19487cd0dd601fc69d872c83cf040c04d856b06ce0b2427f41cd83ba02b405a417b8282017c08183670f2a1e6436b832f0eb105061df80b580be040c15d82bd016a079c0bd81410f3e200428f87f7039a1fbc193831b100e398c22782c5187d07360a0817b06f220020a0c10306ce100c1fa831909ce02d426b81cd028231720e6c141016a040c26b855f02f6079c1e8840307ea0c64273805f05760af43ca87ab0fb2147c3f98e1d18921a643c882ff18a105060e6836708060fd418c84e7016a040c26b8141058e0c840f382b105fe157c1e88379060a142c29486990cb213b435a430583ce017c16282bd0e0d0b1e1f38a6c85630d9c15d82bd07ce306a0a0c0b50206135c2af817b00be0d9c15e87950fb2147c3f9850b0a52050434f41cd839a05ec02f809b050209fc3ad41cd88060fd418c84e7016a040c26b83e7061105ee1b38103016a0c14194864b0d16017c0bd82b10ed905ee1b38103016a0c14194864b0d160ac415e851f06ce040c18283290c9219ac16385690efa142c294826f039a05ec13f8ef70e71073620183f50632139c16381030ad20c141b383290c9219ac70e850b0a520c2432783db03ce0f4415d82bd039a1d5c2498b290cb90c16163810306ce0ca4325868b0f6d0b1e08180b509ae1e24163831f0de62ae439942c786ce040c194864b0d161e242b48eb7100d079e05a810303ce0b1c26b87d706da2002163c1e700be040c15e82c7060a1e543d587d910020c4c28f855f0ff21fcc3d1844f079a142c6414305858e079c05a840307ea0c64273810306ce0db4194864b0d160c4c1828e63087e30ca1b6cee102060d9c3b4831506261bcc403832f889e38e2184c367012e0e840f68b8e860b040c18c836705760af46c884e91d650b1e0f380b502060d9c3eb87cd0652192c34582c70ee90c0e19382f186da04e468642c786ce0ac62778eb283cf02d420183f50632139c081836706360c443e88e630fae113c26b83e718b502d602f810306320af40f3878f0fce147c2af87db079a142c18480b50f8a3b84189875f0fc6122416340b582060c643f3855f057a017c3c7851f0fb6142c05a831906120af402f878f0a3e1f6c1e681e702060c6c17887e2816b0c643f3805f0f1e100c1fa84e7074a1c341438303016a309c6058525184902d6181836702060c643f382bd00be1e3c28f87db0fc20ca432386270c7a34e409d83050a160e8c05a83cd0abe079c1848659091e122c325868b0d720ac41c184d509a616bc3188a91065d0e0e08183190fce157c0f383670f190c0e18c87e1074a1c341b381030fce0af402f878f0a3e1f6c19483cd0abe191c28581e706121964249875f02f60a1c24387e3091e122c324866b0d72100c1fa84e705620aec17f830307ba0ebc1c181030abe0c6435c82b109aa134c32a860d058239c40128c75063e1b821eec2bb184230242928c1e875f142c2af802f075e1b6c293827f192d0ebe26a84d319c90e9618c82bd00be1e3c28f812307910c2614d82a106110ca62b483dc86430d9c1f38c4c825313bc28040df89a21402056c05f05120a4c39e405f80be0f04094405f8252017c20183f50632037c273870d015a040c26b82bd17e202b404d827502060c6402f870d09ae100c1fa80df09ce093c190829906ce07741f3809686430d9c15d8c151826304407a82db156904a6094805f020602b4388831906421c320d0c13118d904a608180ad0abe143414e831906ce06840f387e1079604a20d0c3b9020602b40d08321813614340b58d08834302b408184d70a1a100c1fa831901be139c15d87d90fe60f3408681a1074a34e419087f906261f3419482ff18420d3c1c1c0d516990ca62af850d053a0d9c0a0865a8643135c2af87e883431f641b3864102831a2c759412982521f1474f86070cba124c3af817b04ea36b2094c3671dc20c54189875f0dc21f8c6c0848919c502b606f805f0e360c840d080df00be1c6c05681030f120c643f3829d079615a41c187f7021a0504323863d0cb2350c1d283290fae3b840944329865211a40a0864b0d161b0c15882bb0926123c17f876902f609c43db84d9069a327460f41a181be017c38d83b903410e0e06f805f07721c6a0d0c0df00be1c6c0d08321878220020d0c0df0fee0f3402f871b015a040c3c4829d0ad2050432386530cb204a43048dad02f5) (q (ReplayFast.packedGroup 6 0x60c378828d0d9a1b640f18d4a851702b40f480df051e0a14145428f8a46006c0f4848900fa3334238812309520bfa145c56101be09bc00d86e30d9a142c23b866f0d5507a606f84af058e07a414582850f250a2e14580df050a1e2a0f4c01b051e01f416381e9095e037c13784d302d21324384870519d636b430385970c5a12c405044c982d2037c137801b0992132c0388d7918e619343028e6d1b5a1f043c5851b1d31132606f826f0992366439f44d3803601f406f826f0e961c3c3d784a30ad61fea267c5a31c79132e39d80ad0e9113260b480df04de006c038869d1af10a3e25786e701be09bc1474471850a037a163cec5058e07a425780df04de006c36386dd0dce1b340b28107037e361c2ed85d70c9e17d46b4853307c50b1e0f484af00360b1c3e5874b0e1e06fc0b080711b0e11c46bc42c7803601f40f480df04de0b1c38487a10e8615c425142c781be09bc00d82c709921cfa163c0df04de006c0df8ecd1b0e01c465d8d2b0e0907a625780df04de07a4373828f9b321b620f4c0df003607a415082c70ffe1f2c14782970f261d2c0df8d870bae0eec2fa8db10fe10b1e06f817f03060b1c3ea82970d5e1d0a163c01b01be09bc26442a181be09bc00d87a10f820a3c14b878b0e7e06fc6c385d7077617d46d787a883d307a43bf87710517037c1378d9883d3037c137801b03d21ebc3e58565191a17fc65d8e030e5107a606f826f1b3205a406f826f00361e84150878b051602b439f87a91aee36ec323864d197631cc6c381e91b250a863dd801b09260b1c2b183cb0542037c277854505221774772873e899333ac6d686070b2e18b430584b185be0dda257c3c1063612bc40286ed0e26006c03e80df04de1ed42b284a31d8a1d3a257c31b0dda0f0438981610f9e037c00d82bb0e9e01c46bc858f1976361c0df82890f2d013e0278e5e894701c46a8449d8122007224ac1091a1a18fc6bd43a7821205941d3447b82d2341a234cc971711003e007851c88b7003c2bc444b801e337a088c00f022110fe00784948233003c08c4433801e3732204c00f1b9d101e00784a2803b003c00e4403801e1022200c44f1ba509b630185ff0bd617cc136434389960ea41a143fd880205fc06f840304660ff2201c18101be08cc58d440182fe060467a8d0b05e6006c0c284010332100c01681b117861ab45fd4403830a05fc5bb8b690c462dea200c01b030a05fc0c0818316c22e7c5ca8b91174600b425f80af1bde13f41fa867b037e39d21fecb1303622caa1fdc02d07eb12fc2db43af81be09bc00d81bf0ed60fd414380ad0dfa1dec1d7877087eb037c3b582890f0d0f7e05784bf06150f7635886b707061afa1d7c163070607a46b643a582aa116a190c3f306410b262b282c887470a0436d43a189de2ae21c1c2811d750dee03f8d3a86f30e24657430180620c021b6ce5d13f50d9e0b38ebc865f15c424e4327801e07fc00d8c2886430fe42644319850e3a02183c56b06f50c162b58e8285e708d406f42b196ce2e440d7805d1539037e15883c701bd0b163c581070e090ac676c818105620b145cb87370036066438e42c5830a060c06f8cf9060a1cfa158c2b1030a060c06f8cf9003606fc38082c504fa1e2a158c2b1030a060c06f8cf91db20bcc39f42b1830a060c06f8cf905620c1c3c542b183060ac413b8bac85630ac41388704860f07740c2818301be33e4179c30517590ac60c18bac834314342b28967034235ba06fc2b1058a037a158c2b101be07740c2818304fe0a0c17985830e090ac606f818503061f04158827104fa1e742c187188563006c39882b103321e1a163c5090a16143474c42658aca32346bd86c681cf0954073825683f706643b840df858e037c76c875503f60c1c39f41fb803606045cb811383321cda06fc0df1db21d5206fc1850306099408980df1c4a1bda0f9c02b1bc5037e0c180df02fe0a040f9873e81bf006c0fd80df03320b1e76c871c83f7060c0bf81fb0e6d099e0b18d6e81bf06040bf824f015a06140c182670a1209940898b9316c607d439f87490dee058c75d80df1ada00a420e8a950b79069638080710da9039e0e381a480370b1c0c081831cfa0b1c073801b064606040c18ca4861301fc696430784ea1cea02fc1670ade017a182c3050dee09cc39d430584e209f438042ff8d9a1d0c3a7873f0dee1d542b781671aa635ea179c73f0f8209e43c542c984ea3232073c093094a328200dc2c71baa06046c78183041a01dc2ab83bd09060f9c202801b02fe0ff40c183b10d5e3b141a080e70e6e1d143a18747070a13d2163cec50e6a05fc0c186ae858b05fc0c18db2857b06140c1828d19f10aee1498ed8856306045cb426d9d46092a056c11f015909ae0c28183051233e2134c56b1a59079e2b88d2c83af15a474141cd86e236720d9c1b3036a2d920bdc41f08222dda0a0c1b10c89040e328802d1ca1037e2b28e35055100fe219803e816b05940b18161108502b60c281830a4209b204dc16302c21b6204bc8d310ca22fc75388d880bf354c75e40198c0a0a9a00bc071037e2ba2007c00f002e050400c8103063e3bec3fc844f02821e8c081836701361e943388ec70f01006618f81030ad202d400c851b02820c641b382bb057a017c6c885470652192c34582890a6213443c1405f86ce) (ReplayFast.packedGroup 6 0x46c08b801c816713b42b584f5034a3564071848f091618ec31985f10c121a1c1258ec91b72141425f80b304a6113418541c189d2151c6828e84837f15a40b480570c35034e06980d9064d06ae0b88087020506961e8829f071a038c2d58d58809b0134024810283430d84718419b806a365a090c0670241063e03381028307139c02784c3098a12d425b8108809f2f6427340238046013a00bc023002d06060118e1a82eb008c74b415f8046391a0adc0230355010e011804282af008c734414f8046328a05ec0230179049e01185848227008c220410980461572081c02302bd01ce2af8eb0804701cc07f802280e7289c50c82d700e628ac1718a1880e7286401183d91cfe040c4f08a5314ba01840398cd6820728640a78347022501ce50c84170056008c1ec8e7f07a61854307858d0b76198c6498a011cd607740398e45193504061408d98815b0e244d240238202008c4ff81010046271417381031455008e05689c9004603dc08441139c9a295a084c3d307ae0b9c16d839d14560d141b1835b059e044c52b836913dd008e056802301ee27b2011c0ad1392277c5268023192607bc2dc859f0b16042409180750006031a084cc930b72167c01183d307aa042429183c9068a0d6c6fc8a44821334dc2328a42815b02b44eb810914560b9c52440ad824e273416b80ac829f0d2c0a78a4f13f20d1c7198a68829f0d2c1a9834913da38cc522412785be02b2080c239024e040411b8231029e0d6c0ba8a4e824f049c11b82390462053e2a9854b07a6053c0ab83d51ca9049e0ad8a2b024e0b9c4e1412782b627a4515810106c60d6c11882e7139627644ea8c8f0b9e049a080c2370201056e167815a82eb28dc4f689df149a1264522415b9432272416d8a1c82130b3c08480ad14b1032609280c8815b02b451582cf139e0b9451f40ad85c602b2093c4111be1044e4ec8a4f05b6297a084c10913ae0b6c524410985be0b5c4e64103859e0b6c5004101829e056c08040ad9c9e0f5c1ec8a49147e0ba471789cc8137137c1f58c7c81031684334401b871a268a00cc01100b9005e03380f91be9005625f84150a4a119c26f867b18fe177c0e5400d831e006c00c801701be06140bf81810136003414282910f3a1acc3c587011af617fc65d876b03320bcc1198b9516c209145d18b1b083a124424683de801b02040c7801502fe06040c1800d05610206040818f003605fc0c080ad03c2049c5b040ad810205d400d81c10136005c05681090206044a0bac18f003606140c081271729044e08980de824f06641d7411384662b62084c0df046a2bda081c0af031e006c0bf8175030212fc10f85e515c22b940c5819b0b6102b606f86b30d8a02b414383dc8103026c00c801701020bf406f826f030a060c3aa873b09960a1c37b82970e7e0e0c084856504ca01b409386070c0218743358cc71a1a0e8c34d8351198a2eaa04dc09b1d8a048c06f8017049e0a6204dcec5031e006c0c081830136040c0df81fb1721040e14686f68137037c7628017049e0a6400d818502fe06040c1809b17222e545b081bf01aa1cdc58d821905e6040c5d1409b831e006c0cc8ec5002e037c137801b02fe060c39b8787037e078c0d040199d8a006400b86f101be09bc00d817f03061b340df86d5015a0a1c37186c70db2142c0f18266803306040c18112802f0aec00b818f01be006c0c0818304d60a5437b8701037e2e440cc86fc802f037c1378123052609ac04d8017020e0b1436a81a518e6006200bc0df003606040c1829304d6005c36686d5037e044e1238b90802f037c149826b051e165c0c7801b02fe06040c1807d034a005c15081c702262d820e3c0df0526148c15685ff1976006c03e8181057a08040e38d3717410af6089801a85432b846a38ae4834b006c03e8123031e05fc0c0873b034a118435381af15c90a3e06f826f0036181c150807d055a0a3c153878a855b037c13782a70e7d0a8630385f901be09bc00d86cd0db21b546908d68852f059c0b08704851f006c0df80df04de176c2fc82030a7a35a2146c0df05221cfa145c0711b55063e146871d0036037c0c2817f03060a2c37a828701aa1c7c0df8b1f16ce2eac057818f083a08d45dc428b85160a3438e86cb0036037c0c1826b052a1c7c00b86f4851b037c14886f505260a2e39887211af6181c32780811cda0c44394424780361b2c0cc86d083d313b41c68e8a828b01f423d4081810207a41ed8e428103006c0f4848901be09bc0a2824701021ebc3ff867908ee3b143a54081848e006c0a281e90102122406f826f07821c1438c867908ee3b1437b4247803605140f480810912037c137817f0306091c38487a1052e19e40f18742848f05140f4808101be09bc1238c690e09091e29181e901be09bc63482a0828b020436383c10dcd020600d81e909120a2c14686dd0daa0a3c15e86f10ac2041c00d808107a2037c137809b0db20ab430385ff028a32ec6ec8205048e1b4215ec2bb0d990a3e00d81bf1b0e32ec2ff8cd30db10a360f4828b1d8a0a3400d873f1ac21e2a146c01b00fa037c137856f094631a43a1428b83d2037c137828b051a0a3c15e87c118d21f52147c1e905160a3406f826f051e1d0c634873e851f07a4145828d003601f406f826f00e2375c13587c0851b037c137801b02fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48200ec31f08be007401180b706be349418a827e816f037c02d80eb01e603fc0b8824306ca089c05b8221023637a420481110c5d007618f845f0046016c02c80eb01e603fc1a2823507b20d941e182a307660c9408e801d014d008e06d81710292008c18f845f1b89008e077839702e2099c01144f98b5e3b9a011ce7b00450f661e1829884ff38bc73b84f910fd09f61ec827f04fa226a2dbca8716f210345bb45af9c9213122c6c8e31186238428bc117089e340207dc5171c9203ea28bc8af11b622cc65788ce8a031154229858c892b392428043fd8546284c2508a28866b22a445283950a2d046e6f4811a830b28340a0c9fb142227940a08a28823b0ff437a87210e4e1254398411b830a32fc0b88335023a10ca088c11b02210ebe1c683ae8b5b2fe42538bce8b5709c413f88ba8b533bfc0f245a7892a247a0bdc17b16da104c5ee42b585660ad460c446d87960f3c1e88998841711b410540b3871a02ca073c53b01cd0d6e2a7835a8307108c0c143a391da3924478410f821e0e8a105c20b1d5916364e08e49131d16160b48eae809316fc2e080488b07285451282e3145110f650a8df7138d008e72d8022880f2f8c20382e51545101e55082df17a90fbe5898ded1645014668b8050811f10f4047809305a10146203805107de3a6a2c0cb7b174606bc55645799aee26ea069c21301a634f22aecb6d17ba06d4550449d9636049457244079a2e01442038a9b04190e160a9814b025d01262d381a7035201241874321811a1272113c227064102b60568393070a26da2acc6a91cc1155e4658c691035006e056801a869b2edc6158b57069a2d122a9cac9188e30841708c368a972234038884e8a8f119428943d387a6151c4c682831109151e13f827d112d0a2e0b4828a8a8b004470f45379aae23020c7c065031d14ce4878e491249149e40c881d0ea6208a28ec8271c9220a213cc27904fe2124138883a8a2f228467588a48a27106450d819089bb220426e415b88a6249a089c11302b5143e1748ab68a17039474a81ac8a1301f467d4215894a024c10a450797be2f240f88aee89ff2aac54681ef14e902ee05d82208943112c25084ff08a21372157cebd055e10d44e044dd89ba256413d89928a0336fc47144ff88961284228888089f724d469644f5892a237a279c9050d52244a26ec88111110fee2708190825b04b40958102817f0fec26e8ded061502ee05d80be898b1314279425b8d5e096c19b44cb899600bc0158ad887eb06c45d140c387ea2e5205bc0b70185137654584dc89c300c427044c588aa13144c744f3898a2312278c9e5142213ae1ac8e04899300c4264426188de36a413081d889c300a40168adc894f2bcc5958bfb17862f740928525094d13761fd8ded05822dec26e8b6889b315645bc424b824a092a26acbc9179a0b5c5e544d3917e236414088648987130c5ee44cb95de009c59144c980562b82262c453089e231a261cb9903622db2258c23503f9018e33f858100c5116e06f845a825315ac09444018ace1002253c3590c850c861ff8320880f129c20344af82ca32c20d5c2a50355129e283800c8227065c08941a382f2068a09ac3510269128e2b38ec0867b030419e443f81be10fa24cc3d912190ebe1d7890689232db45ef81ef15dd123e5898b2d03de2b6200ac015179912362cb85c8802b2fd45e08bf7002a2eca23ecb9d07e10fee5f08bbd16da0fec591401980120062238c4970ac6264a230c569132511362af8b0c817f02fc081401b803626aa225c44b094e0a0413988ba889721b4270886284c3098412140ad871e0e5405640a7814e02940814441925609d448043d387a6242221ccb1303622c6a20ecb6b1bda2f221f8cbdb1bda2dd21efc163055d0f7613d88fa875b0eb41c7839312450f6643d828112550f5e28d8cec87ab392449143d39d5624921d7c875050224720d9ca9303662ea40d78b8a822f15ac1544111822e10ca00ec1110039044e5068112875b245c1ca89128747090c6da8220855b0ab44bb43839a5e2b821bfccc11541007600e829886f30fbc1fc84e6807f0ad401f41d7995a383c0eb436997920b9454f436393b628b40f789fa86c307540e983f1001206521adc151072e0dfc1d6834086970e5c31b434985ce2aaa0f2c1e518c6337210fc21f1b6e2ebc16d8eea868f10dc27d433f942a271c1738a28866f1a545b58aed03de2f42185c02f162505660ac847d04250bfe0338e9085e7019c0ec42cf9172143447242c78ace1412162c4391d290a361468174855715cc25c4267829a0574054404d809a069a108c4ef0555083e152820f0422012413340078022001a011c02305a10af61738a7684cf044c0d64007800e099a15dc811107a213c7538852856326344a4897912e20e5c29b8980855b22444d58ea71365003e007833685432b541738c5e852f29ec1738b10851f02f419f428d84ba040a078ce89157e0b6456340e981d203c40814279906e09e442442879cf605ba135c0df0ae610fc25c42678026112a132ce9303b1098e0288c08802f019400b425381f203ac08140fb916223044568379117903b607d80ed0205092e013859f0b16389a123c1f704ba07f210fcb6f17cd07ee13181da83c70c6c22f41c7863e117a0d2c0e3185e0a141188d4081c7088c11281fc803b) (ReplayFast.packedGroup 6 0xbc53c4247850609f20cac16709de05d2025c043080d011e0aa8153084a010c0ad8231044a08e411b845f063e0c6c25b84b519aa0e046f2845d19ee10dc0ab848100962d7c0f28195159a002c28e809b06b60d0c02b8a82808700d407f80f9008e0d1411b82391a22056c133801512320cf40214047808e07740ad8231044a08e411b809b848e132c13e81250496000433386810b3a184412f8be101362f7a141c125048d09fe0b18e0884fb2bbc57b84eb15d5026e29284150135099e50a83551449097e3428c9117f9091e5e98bbb09d62f22023c0351cd60174023855a82f30494509415b846e2cb411c8237165e097c2928247082a08940ad83eb097612fc25e847f15b62cd45988b370cc2199c030802b1902184c17d8685073e0d141a9833b16720dc407f827c82b708dc11c8b2f04be1494123841502b6137c340867d0c26198c23f846515be335c59f415b846e08e45978179167e0d4c5a7815b16a203fc1738a8482b703fc0ad8a8505b62d220bcc237164608e411b8b2f082a097c292824708ca11fc33182b7044a05e413f8267094d09fe597835316722cec17380ff150105e61128237084a117467b842b0cae05e40be8b1c84fb2a0416d8b3284cf0acc25f817d0a4a10542328c85193a199432f844909b5072e292841508ce38443308c7f0bbe12fc0e5425f846e08c45904247846e08c41238b2084a30d141a6857d04a1091e11b81f115b1089e0f68b18840b35f423b85610cdd06b6244820482bb0fe40d640138026002c02e40cd815e12fc066412182ba04820a8c15302a1082e20b8c9a801f101400741fb856e0ad20fcc16b002a16120fbccad055d003e1fc800e83a3047c2908ed482ef185466285bb16d22f140bb8aea839f005440b41c7800e0172007c4f7001d06ae70089e4825b127c09641a981e60db20d3c02b0ba106960178e0683370bcc097412180ca04820c2cc2d18720d445a3415182a20554146417f8b56166a0bdc01506820cec67380950c6d05d62b5886082e315a41ca80571ac505be092811082b7109468a414986aa38546448000828305045698ac105c62b420a0c14105ca0b9c62d4141986e0ba4619412d8a32073a095c8b71c9222e205ec1a9086212e200ec01d020500a6014846b017904866d4820b021104766c78e8e823724942d3890882331a4431c861d05e1044643d8015101a21bc08d8879022221dc02f811882370c6c43b887b02230e540884119862221c2088ce4910dd037e585852515f9013e211804e815b10542f085e30bbe198c1f6867b08f2111c26d40098022002402ec01500b9006e056801a817b00a40c640b78b0603fc19f40958016004c02e404180820252054c2e505ae2b12053c5371161029655a8c1105ce305a042c34917bd020e2a08e8480cf09f44c982831111016e1ea890c80b33ad4485401d86ea0a3a00ac01501aa01640aa801502de016418f808304620d8c22f801d145101660e3806701d603cc02d8059002a05c4052812d08b5019e00a80d502e2052400a8067050d020e148801480cf00541e08171002a0a441188db501de04ac09681ab009a020c0e9811a804710645788332802b0c7c22f8023002a0c7c05482a514520a8c03383630039019e079819b04620d8405e4023863e117c03380b701e6005401181fd046a038c5068b9d0281019e00a85550a9a0c7c11c82310a620ff200ac31f08be019c05b80a501d6029c0798059004600540b8831f1dbe16fc709808501be04440ba8119066e00745e78b2b17ba2fcc1aa88728233066c05ec22502390216118823504460a340bd8b9d010a2ddc5958b9f15e62f0c5da80af03c223bc6f040b7863e117c054c023154d019e18f845f015202940758ec5023200540338edb063a0f22033c0a9014a05c418f8ec501d6040c5af8067086602f40798023002a08c411c8d11010a02da054c023024205c405481fd046634f2090c171004608dc0a4411389e228c2025c067074a11bc0fd40238046012c04bc2390961022626285010929008e18f845f002a0c741ce8023011203dc05b83711a49022611880968047005404b80ff009605c40548083063a03bc04481ab07020c7c0ad81f90226008c25081d1034a14841e44113804608946548120812f03fc02581710152020c00a831d073a099c077808903560c7c22f80f703fa07dc12f815b052615d40898cf504be0e0404b828512ae04241b9834c82b709bc1c0831f0047140401184c51bba1632090c50109f102260a980ff1aa9021e61c8ad505b63122042c8fd1131012e07f831d02e202a40448087010a3ab41fb804b063e117c6924085863e117c07b81710152021c04281a7023608941188239023b16a400e85ac82370e0467a86af1599008e4708ceb1189005618f845f002a008c07580a500b205c406b805b08b608c41a28223030a04b2064cc45019230dc20a8c34819310342078c3881830da45e640b796562f745798bf917de03245e7401d9c5614d40ad4015804603ac00a80b7003a08e407980ff063e089422f80a7142a289417185ac802b008c00e817f01e603fc11c8365018210cc03380b700b60d1418f822508be0c545af85a9032a005464f8be4816f08c400ec01d03fa08d401180ff01e60d9418f801d01d60d1405b80a7141a37a422f8140816f07dc12383ab0182)) (q (ReplayFast.packedGroup 6 0x27dc0a6c47701e905264de88591b1a237a010c135142e012c4fb8a4b06aa0ce453580210106296c16c8a6e82830f341e583d10772266a09ac23b009504be16c8a16824f298c05b8a6a8157108c25b80ab08b903d617b8c871be5036615c82f4809727745198a2f0096285c20a8109144102e61e883cb08da0cc44ca40b787a203d2025c0b7145e28cc05c80d914820f442328c951902198407a89fd047a012c51a40f5992a388c31240d98172291c1ab89ea817310542a183d1026e050c29c802b06b20d4c4fa80b914c6325463c8d83020618942928d8d0b7628f4180823d140d02e60f781f1140e08f451e40b7942e049c1f38a33145e1054015832d06b202e406c80f5016e279a07aca5513e60b6c07a89d281b30f441b88a6113e631e40f781f1140a08f451d40b9879a0f3c1e589b9076e26d205bc12707ce04bc1a28015001a03d405c80d9064202dc1d581a119ce0dc418984571b8904be1e883cd07962df44d0412794660f9c26b854307a204dc0a185390796005442e899f062627046c688e282270ea404d410985ee187c7384103992a1a5c105410187422422078c02d1ca502a655d80f105c602a2078c0f105be0b7455e40f18a1e307202fc05f127624dc1ca80f08073059c01c405f82020c6c00a805e820324ec0808395062224da080c93b062224dc078c015106215a46e486530c1232b449640ed90ca234c45f810111b103a60fc8c6a80bf24b449c893300be20c206fc393060d0326088816302c2209a062c8d50aae22fa011c02304a502ee01180ba8187008c0c740b7804603a2058c02301d90136011804c802f008c00b40af80460602056c02302bd02ae0118156814b008c093409b80460422043c02302050076011801c809f0d7402740838046060a040c023031e076a030c549089e020a013c6470be634fc6b840058002009c5bb838300c203fc69a8081010e026c1ab800517f202b40554027810200041c1802700c203fc69a808701360d5c27e840f000a136405680a516d2377c0578de6815b00040308383010203e4079822301c6133468e8337021e05ba055c5d5178502960d881ef0185026e0008b7b07ea2fea002c08100020e0c013808700c203fc69a85b7013600145fd8bef1b821a32002c1b1174600145cd409b96ee2dec0028b72810f021c000806101fe34d45bb82e316d9021e0438001046a34740d8809b03da2fe204dc001046a3474040800100c203fc69a84c3029204941c14087800208d468e808116c22e7c0168413013606442dc859f010e02bc1148b94813707b45d04087810200045b0802d00c203cc24e80c68103018400080f308722caa03ac015064501860008cf4809707c463e40478002090a01ece4b0b6500e622a8174805f388467a4029856e01842bd40238046111405b4023805e00e450a82a3029a05541528a13141e287c02181d5145a276c231841703e200f40f882a3046e06a44fd802900460a041ee4043800207f2017ca2d037a00e402181e5005e09041178a131462072c508402f808603140d48039037a079450a89fb005e276a021c1bd007205340aa800103ea276c630803d825e04440bc89e4807308cc4f28a29007228541518de9045a288c6fe8a310162106c64886110cbe069477681230a460a640ee822b1d3a27ea01cc9e5142a00e44fd83631d3a37b451883450a5e06aa01cca15047e044a017c41f005606342dc85b50cc6162c2d98c7f0b1207cc0b08c99039216f40f98e110ac21f0c2d28cb280430dc46fd400b8ade0f7a002c4fd02690006005804302b608c4112823901920004010802f0072011c0928bff181e3044606817d015e12fc60582b700c211946cf8ba5000a18942d88c95085a0bf41314005815e05f4002803d0b7e3022023c15b00860004010802f0472002c0648231044a2c2c5848afd160e2be458080df02fa12fc15b8465015a39cc13b8c9d085e10b457385bf15fd00e6559812514f100860138020805f08e4112815b0086002c0008be1046e00bc61a8abf180a05f40578b09184a0adc030804b0d0637bc61883e70072033c01d803d174e16fc60f4039868a06140788371073900be11c82250462056c005800117c203240178c0b17fe303457e82b708ca05f405784bf009618942d88c95085e10b417e8263174900be11880010a0e08e4112800117c200bc57c8c0300c211946ae8074805f08e40ad800117c202bc5eb846500963322000c23902b6010c00580010462011c150829702b6089411c8bc7015e05f401782b3001603240218231046e020455a8acb03e201840d38d7f1506161c0a08553190215dc1b88c9500720bf4168408182b6089411c8bc7015e002c0648043046e02041738c4e810300bc030804b0c2a18943428df105ce325456b81410aa6315c17e839f04a20dc471f404b8b42031a023c0a5024a0a5a000c15b192218542d08359000208940ad8043001613ac02382bd15f5011e0ad800b008608c41128125155e0b9c600400b884a345422f831b009608dc11c82250462056c0218425008e117c04387e508ba10dc6c8800b075212dc21e81568017379425483c90682002c0558cbd03ba148c13e80271b6e091c1f48081018d021e11b8239044a08c40ad8043068a091c000859d0c22026c01780868137141c04d408799221a1404340218042) (ReplayFast.packedGroup 6 0x15ac02488d7109e1f743ef894b12ba1154134805504e23834043813b027e01e4301829504da17145908219037600b406740498ad600540b680d51b6a025402983c1062e088406e80990092239440e82cf1172045c39283090bfe04ec03e88cf0be6095c45781bd0429026606e8db500a6115404386e9106a09e441c885f09de045c28686030bfe15442e285f30432086c0dd81b9031606240e18d49076a2162043c56b02ce09a41848e0900ee04ec30186070bfe181404385c50b2e17cc3398115037602740f781e103d612b404c89630626256a04cc2571a9214344df401b878205b400a88dd0036056404c8455071a057c4bd895f0c06181c2ff826904e217142cb85f300ee06ec04e808703c204546a489b481330f044db898b12a625940b3809904e224f415386030c0e17ac2cb8dc70142065c03b8d648037006c1c48395016225444b0815110ae32b413881e70c0e04ec09f864f04da085c06e857882b70e0406a83c102da056a0afc38d12f6059c704415b8c6e0f1400d415990ba0e3442a4157870203541e0816d002a0eb45c38317010631bc04a8db5044203741e083ad170e020c029815700be249448488ff0e4a0b2413a850d027601fc03e85ff122223c42f98c8b0429055e1ca890d0882366202dcacd08aa016a0aac5bf000905460b58169108d022e2b8847080a3117c012823501fe00040288025070208cc1f38149151a2a845568e9d14fd01460128e9301fe054402882ff02aa000401284911d260544545808b18ca08cc247811b86b2046a0aac207015d01460008051043d054600086af004a3a4c17f8ead015d009622f800101fe0e040f18024828f01fc0b48170804b12a419b8025028e052618f851d00ae2b320a3ca8d1556151c5524143828e0542007c3f3001d003600a800c8283050c47183bf0292050c47183c1028105260a18148829b0a2c736813b099e19220a1c3db0286231a0a4c31b11c5050e35488e2828323ac4358141002a239c4638281104231a418888d0828323ac463886b11c60b4c00a882080ab015403d8d2c81bb139406e8295008d04865b68a8d05ce2dda01ec13d07de00f45bc8ded17bd00f608e8ded0ca22f5c01e8aee823b2b845b88b6d0cee335a012c0251c2e2a3c00f8ae281f715ac2b3890a809f013c1ca83d281af2c841138b5c813707e405a8884810705b406b834a80cf0cbc1f2404f80ce1262025c82f104d01260bf8e790b3500d646e80fa8057126c07980070056077401a8231044608d4714811d173a012c024847c80972f7c5918bbd16da1754577404985ae2c945f484eb177d00d6015849b038e00d40fe402b9bca3a4c24d8007001212dc024800101f203cc18f800d1c520d1c1098ca50056022c04d81211b6a098419b8083068a10741f883af0931012600080f90936001c0798159063e003416284b700123a4c22e804b081601246d1850b1dea153c107826500560c9418c831b173a013c08dc24f00e2096c248848f18ca05dc160404f82220fc4027811b072a1aa448640498936001c2608049023904f65bd8ded17c104de14f829b053a24fa09ac0011d9500c61de88a2805732941328e930a360a24676804b015610ec28d808a804b00ac012803114e504be1ac8bdc824f15c42b18460813301f40cc8dc70bde17b42cb85c70bb202640db81e10401042647a8ef0808b0114002410389223a8427f40f5971a108461840d9962e0d645c740b9892e141205bc465184502c64bd839512fd00860108620815b00846ec407189c20c2c5b6405f802a20a2027c3b30759012e21180ad0805008601083b10042150c1e883cd026e050c29c8311063a0c6c425899d1b1a2332010c3cd079600841e8899b0a8604dc0a18539062a0c4c0a44021942e277402584d10a7e0f4409e8137028614e41e583b3076e013c28f802100e226544d680b112ba0c541898125109e26a429486a30d321a842cb85f30ce6095c0de8d1700be32cc17380a080e304d44f38021009e285c4ee804b024a292c1a78a61147602dc11f8a048043013c1db83b30282277450b802b07a20f3c1e588931116223444b80210626225423b815501ea0d3c530404f876e0ecc0a08a1700960f441e783cb064a01c4449888b111a225c0108313112a05541aa814d009e055a038c04b076e0ecc0a089dd142e00ac26885430a7e04dc0a18539079601c405c89ad062a0c4c427854b1352363421080b1024a14a435086730206036408484110955040e0258a39047e280a058c13513ba285c01589f101b227da038c13513ba01c44f889f7016e00044f1407180960edc1d98a1713ba0f441e58355016211b40108015109a0c8c03884a90206298c041837114ca0b6452840b1942e0d544ee8125057e012c26383b70766150c29f83cb062a0c4c09380b100e2217c102885a816302c40ad41278096109c27340b1875604d450b89dd00960fec09385b3009e320417b8a65025e0b9c52889d1061a02c20adc9dd142e00ac02584d10a7e0f4409b81430a72280c5038a0b1b06013c63c8a090a520b9c2c8414182820c4c0918a1700960f341e783cb07720f1c1e289b5137a26fc4d3815506aa0d3c0a6808302ae29bc52582d906e2296a0abc9dd142e00ac23b80f514ca29840978b04829b277450b802b14d605345314155826a277450b802b13e2))) (q (q (ReplayFast.packedGroup 6 0x5442a40dd802a20f206cc0151089035e00a881c81ab005441940d3802a203a067c0151025031e00a883e818b005442140c1802a211a05dc015109102e600a884081630fdc16a830e81570f9c6c840a789a60312010c0211c3102860ee86af0922123c632811b03b101ce2868072813b12142e9406f9b1e0c8a023c04700de2e740d780ff154101be02381af032e2e7407f8d130b01011e03780ff008e065c6608b7b00de03fc023819706b232e2037c06f01b22dfa023c047151d026602880010205025611a81088117219c27a88c28113113c2298140809b054c193804c810f10640c840839a4e3694674406f91ea2c541ab8b8280c3117c11a800103fa08d4012405b82ce058c40a404980b60144149804880b7016c0008edb004a088c1198b9d00d60c6c030406b9b7a0fc2030c0011db62e740388a8b078e0c7c29183c309e615642a5848f18ca0334575405b815614b4012805980023b6a027c975129a26bc025801510a2013c1d089a8809f0164447804b04fe181c2cb8015009e214202cc01510a225d40b383c7136215941e089a907c6395c3294055829a3be2027c37b0622265a001c41f03de324c07885b90006162c6bf404b809e235402a88690782238400a881f02d2231402588e9028216541c884d70c961a2c09488b48097012c02ac141002a207c0b088c500aa23a402788d509ae0a04226853b0726071202ac3bf11c2013c46a80550722050202ac8c511c20f843298609002a207c0b081f6809f0ef44708141072a013c1e188e9118a0a041de8ceb11c1013e1e2886880970f1c4344049800207f4012c4a90002009419b831b0092148c0258b7517ea0fa433485bb1c2a2f6a025c3c30759012618d80190002009419b804900960c4c0608e7f09a9012e088831f01920f4c027831f0096052429983a30a1212ba024c0250056126c06985bf080d011e53e8359152d00fe01f8921008e0ef448a4047807e2484493890b01f60efc1e08111125235ec300866b002a20ac0b0805909ae14a429d83931c1500fe4858e49072a249a01cc2450afe080a016c1cf114a00b44538ce90ca618241b388a0805b00e4451802d114a22846cc88a1022209bc139889f087e0f5c0a784d109d20504074844504d500e61e1802d822222ac45281650ac60f8c32986091af62282010cbfb025e2caa00dc04d000900661e0801500360064566805b004200b4414882d03ae2092016ce491246065447b4021904e23cc080890c803303540b68db500360f0400a802d003215ac01080390c061a2c724881d106a11541824039995a0aa4138883880430064016801b02ce38242ff85f30c061a2c2f586351c9215ac06a83c100aa00842778129060a00e4268844902561cac1388049007e014c1708d5711b6020c4698eb311ca0a541dd80471956237a01fc4ef02ce382430385970c0617ac134860b013a04fc03c806f03460932010c1671c1217fc2f986070b2e180c2e28e49128222cc138845500ae00e413481bb013a14ec6994019805a006c00a8019004222c402b8832804300541e080211032210c22a85690111008627780530782015c46185691b923b440b4864b05c218d40538083117e2b0c1e388c8803300b400d800101aa0f040b680611186251422a84ef003206e42e185c70bce1a3c12485030172085c26882951dae043a00cc02d078201844a284ef118611544aa801b01aa05b40cb8199125e006410c804901160834058809880330f0403089451186066449781970f5a1ec44aa801510860084035801900ca076474980048033065c050819f032e00b422a80950036021c277800101aa0f04091801908c606742d8810b0b4200fc06380b9052a035a00cc001002a07641798019015e06ca04cc01b013102c611180bb07fe066a035c3c100c225144618199125e065c016845512aa0054421801b01aa05b425d821b00d602ec04cc0990143120422f4099980e03fc558406b812601aa010c3c100c225144618199125e065c00a8843005a115404a801b010e255406a8215041a0084035c06b12d902560378189013a12340dd408b8bce1a1c05c82950709021e22a818b037617242e385fd0d1e0bbc20d850280d701fc10d851100d6021c0508133070a399c13785e8810f164c2c785c50be606ec12a81df04b101ae09c81311cce37ac6614021878201840cb894511860664497821512da00b427784550f62255409b801b00d6042c086819d1306145424583bb092e0082035c3c100c2230c4a28955002a00b422a801b09de210c01f83c7017100fe34886930d1617f42cb85cb05da02740dd806b03d600fc28a808680c300b400d80150ad2018440c883308aa022674186910c9e0ca2030c56902d2390403080890742250c18989468113231418988bc805b006c1e08015028202244c5884700ae00b4639864d1b920f1c045402d9316211c0a88001198600b44b7408982820004724885d12ca059c13882a70c0e165c1bd899f005b0c4c22f80891b81006e0ab815b01d6006c1c783950d520f144bb401b81aa0e040b68053002a36d400c801b18de0f04016814110ba262c4b2816704e20a9c303859706f6182c4cf8d8f127900b61c9802d07820f144b940878b2617dc259809c809308640708e66805b0e4c06a838102da014c00a8db50032006c63783c10246) (ReplayFast.packedGroup 6 0x5e1df8017068a0e7c01a800d00ae009c023855f09ae0e4c00f801d006e374c2768118803f003c1df8399159e316c1bc8049062239da006c0511182012c0a08047007223241df88c3072a040471c88ad000e22840078013003e0b34165812d019e00340ae8d8e80a30504023803911920efc461810102d20e2a01cc03900a22304025814106220dbc45e4051809600e40808141062222f402482c319c2189c336810c80930e640b980e506fa3bd427b83b1077a05ea01cc8c3009605040238395020238e400388a102d2148c024864d0ce6192433585a30c8e003c39185491abe12b42a084d70a4a22fc5e783c5050a218c01c88b6803f05040808395003e38e42e088ac807713b41c38302807317cc2b68ccb0a1a372c29580ad04f625a42518cdb097e0272017c4ef08a20b1a00fc45500a100460608027073e0ec44c583b713260ee4444814d002207fc00f895912d206f403180831b4d007e00883b7132603041d8898b077222240a680a3121900461db89930182009c1d8898b077222247368647197605344868931091201f410181bd03a2009c4988489076e264c06083b113160ee44448e6d0c8e32ec0a287b90f7a053404f801f00d21934339856d1bb601f41018467007211cc0d6803b1b1617cc4ac84dd01ce02b2003c00103ba019c035805b072e0e6c00986af00ea02bc03580ff00d6016c1cd80010d5e077400980931d5a3a4c6e08091011a0024003825b00b20bf4037848f068a00bc322811c800f0004035805b07361abc009839703ba001c047807f03aa004403280b080b701bc000807100be016c6324071809a01ac033806f00020204004848f08ea016407f823514e201c463240818446019a03fc08f03a501d6047814280e3013423b80cc80d7000424884c900be31946de8353001201ac03381dd00320a641198223049e123c662805880d70004035849080df08cc033406b80ce0024000805f18ca36f41a984c9082a0b04308865f0a460dac111805880cf000419b405f800208d419b405b891e0d64248405996d207bc5754055955a29fc6488aa080a302240254007800e01ba00ac0070029013e003805a809b001c027404b800e012a01fc007007d01260038066808f001c2624043800e10d201bc00719dd00d600380d88057001c4a34027800e263a012c0071311008e0038984803b001c4be4017800e2642009c00700e900260098aab01e60022009cbdf05ce2fe4007c00708bd0026003800908be2fe2004c085001203fc5fa4009800e00245ef800116f2107c596800f00c211645fe80a11d39003e1718bf8800f001c000831b0626003c0098e9300c20094028826f044608cc5ce8017066a017c06880be802f014401283130b520264015801680270c6c00380011a4a16fc0028cb5066e3704248823305c60b9c03580ff09fd003e003800f009215cc05e831b0c56001413580a5196a0a240ea85a8801f126c01140078032025c189804301b600d424d800f003a009c02380a90c56001400980071b42057476740278626003c00e81fb000207f4142826f0086036c1a280590636026c0ee84a907020e5c01381271b320f8c05a864b0d1600dc22a8e83012900de06088890f7201544ac4027800207f413780e30626025c0ee831b017e11544a78e8b01c225144b6897b00ae185a007c00103fa0a14021805906260c6c04d8141001e0e041cb80270216236c39588b3119e230c03f80b2801f050400780010086036c038834500b2025c0ee831b009a0d9201ac00103fa0a145af81bd01c6036c1a28313012e077418d80bf007a00dc161801d01ae00d403f83970196336403540379a4a00dc74980ef0101013619280b7072a022a021c00f00b20c6c1e4400f80860ecc1198097001e2e745af829306260c6c076801d006e3494023c313003a03a201bc4071a4a3a4c00b401d800216fc0028e931d1e1514260400f80860ecc14982850466088c189809700020c6c1c080ff073a00dc007801d01da040c15680ab00ae125c16185bf037e00144b98e8f09f5007607e8381003a050401388b310ce230c10888e4803b011c59383390756007402680a681572d7c07780fd018603fc1c0804307660a4c142823304de0c6c04d809703ba00040768103055a015c22a80ab1512110c2a98e9d0ab902ae1c0831b1d2612d425b81db01d6044c05540eb89d20704745897281d300ac203408183b6020400480fd080d03461ca80d10212051c481405f80be2444492890900ae01fc39240278896009a06bc1010d52035a05bc4a901ea03a46f680b70a2503a62348b7e812b21f43b7894880d72f6c04a806a8197124c1bb80cb0405038607580c501d207a407040eb9b3203041c580c6807301f40838105007101be104806f1d7d033e0c9842880e709ec039404d8296013205ac2b10175023e04785c0803304d400c409b816a07e4067809a80831d946c0402380920aaa00bc0eb01f2005c040804104ba008a045c08b11c9029e0538a98821b121c63340cf82ce033a053ccb906fe0d642c0402783f233ac75488c910c6009c45b4015802a029a037c01500dd016e00a805a8137005404d40c9802a0322020c0150081042e00a85268213005428e4103802a0aea05ac0150169040600a881881f7005441340f1802a20da006c00d080503a600a885c81c3)) (q (ReplayFast.packedGroup 4 0x7f4137819701e603fc001800700a6025c09a80e3173a11f4008813d09fa02fa005c007007e03cc07c80ff0006014c00c81110016180c2e285eb001a00fc0cb8c6f1ad6246c6e388f8802306e474682a71c6e013a006c00f0009000e00b80470006003400c809b0036262c01380110f7222242b68bb11e02261c02b893112de38b423d8c7709c6346425280930c9601ec03c806d0a7a186410e83a700520be4187832b19020b0c306868505d5006e00d800f02aa003200dc0030036003400c809b002e010c0128f0112da2ec42e0892e8037005c0068019074200ac001800d037e0b0c1ca80570026026c020854900ee120c18740178182006401a8003018a0e54006809b1d4a192c345802f01a9000e0068007077e005c0018053078205cc1de845300ae02ec06e80d301f6003c060839309ae007406384010d221a2431c861d0cd600ec03980b901e2047c051801a803b135c0b9839901ca3ba462d4003800600741e08888803b000c00b80c1077e264c2b0800d02c23c046204003803e03fc1de801d00460f040008047001e005c006800700060e4c44180dd02c216644b5400397162d645878c591d3a316c11a8bcf024a000a011c01f001e0034019804500b9007e007804715510076023800f17b9005e00b83b10045005e00b83bd0099) (q (ReplayFast.packedGroup 3 0xc5b6400596ea000e007800301ee0032001c007002600fc00581870006002403080050aba37b42298aa71b8a07344434009801e001c005818714e2002400180870b72184c00a81b500a9000e0038013007e073c00c800300220d9a009c013030e07f2009c233046a061c0098007150e002c53881910b72184c02a81b5001e005600380208027061c0fe826f0026000c1c081410a2e012a009c00f001b2a9c005c0f30016012c0038003001a00640648ebd0023180c345889d0282012c06f8031005900360058187003203fc0068311012e0efc5ce83bd0029003607f801305fa001c04b8b9d0079002e00681870016) (ReplayFast.packedGroup 1 0x8005001e000a002c00101fe003c004800505c6001a001c003024100260018b76800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18412 : (runProg 6 (evenMask 217) (s18412,get4 s18412 0) p18412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18412 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4720,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1150 u24 24),Z6200,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2535 113),Z7585,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3615⟩,⟨⟨(R u15 Z320 15),(R Z5136 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,Z6735,Z1516,Z1516⟩,(R Z2779 u38 38),Z3848⟩,⟨⟨(R u76 Z613 76),(R Z5361 u124 124),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1990,(R (R (R Z6993 u70 70) u98 98) u101 101),Z1990,Z1990⟩,(R Z3094 u28 28),Z4142⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5742 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2242,(R Z7254 u98 98),Z2242,Z2242⟩,Z3326,(R Z4456 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4782 u84 84) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1287 u91 91),(R (R (R Z6371 u24 24) u88 88) u101 101),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2567,(R Z7740 u98 98),Z2567,Z2567⟩,Z3665⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5197 u84 84) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2849 127),Z3877⟩,⟨⟨Z669,Z5412,Z669,Z669⟩,⟨(R u104 Z2076 104),(R (R Z7084 u24 24) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3166 127),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z937,Z5834,Z937,Z937⟩,⟨Z2312,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2312,Z2312⟩,Z3420,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4854 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1334 90),(R (R Z6539 u98 98) u101 101),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2635 113),Z7788,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3737⟩,⟨⟨(R u65 Z450 65),(R (R Z5262 u84 84) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),(R Z6847 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2927 49),(R Z3966 u124 124)⟩,⟨⟨(R u15 Z737 15),(R Z5594 u91 91),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2134,(R Z7131 u98 98),Z2134,Z2134⟩,(R u63 Z3241 63),(R Z4272 u96 96)⟩,⟨⟨Z1027,(R Z5869 u124 124),Z1027,Z1027⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z7496 u24 24) u88 88),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,Z3506,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5061 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1491,(R Z6607 u101 101),Z1491,Z1491⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3810⟩,⟨⟨(R u15 Z524 15),(R Z5307 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u36 Z1828 36),(R (R (R Z6903 u24 24) u70 70) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u90 Z2998 90),Z4024⟩,⟨⟨(R u15 Z760 15),(R Z5696 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z2169 110),(R (R Z7174 u24 24) u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u63 Z3266 63),Z4348⟩,⟨⟨Z1082,(R Z6068 u70 70),Z1082,Z1082⟩,⟨(R Z2477 u46 46),(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3557,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4732 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,Z6223,Z1168,Z1168⟩,⟨(R u113 Z2540 113),(R Z7688 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3619⟩,⟨⟨(R u79 Z335 79),(R (R Z5146 u96 96) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1533 90),Z6745,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u63 Z2815 63),Z3859⟩,⟨⟨(R u15 Z622 15),(R Z5369 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z6999 u70 70) u98 98) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3124,Z4158⟩,⟨⟨Z876,(R Z5747 u96 96),Z876,Z876⟩,⟨(R u36 Z2247 36),(R Z7267 u101 101),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3375,(R Z4468 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z6390 u24 24) u88 88),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7754 u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3683⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5206 u84 84) u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6803 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,Z2859,Z3881⟩,⟨⟨(R Z695 u46 46),Z5416,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2089,(R (R Z7090 u24 24) u88 88),Z2089,Z2089⟩,(R Z3200 u46 46),(R Z4238 u84 84)⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z5847,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R u110 Z2327 110),Z7389,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3458,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4858 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1363 u28 28),(R Z6552 u98 98),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2655 36),(R Z7796 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3759⟩,⟨⟨(R Z481 u12 12),(R (R Z5267 u84 84) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u36 Z1772 36),Z6855,(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u113 Z2947 113),Z3980⟩,⟨⟨(R u79 Z743 79),(R (R Z5607 u91 91) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2139,(R Z7137 u101 101),Z2139,Z2139⟩,(R u127 Z3250 127),Z4294⟩,⟨⟨Z1046,(R (R Z5976 u24 24) u88 88),Z1046,Z1046⟩,⟨(R u110 Z2397 110),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u110 Z2397 110),(R u110 Z2397 110)⟩,Z3514,Z4632⟩⟩,⟨⟨⟨Z249,(R Z5070 u84 84),Z249,Z249⟩,⟨Z1496,Z6672,Z1496,Z1496⟩,(R u49 Z2712 49),Z3817⟩,⟨⟨(R u76 Z595 76),(R Z5311 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1838 36),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3018,Z4035⟩,⟨⟨(R u15 Z767 15),(R Z5707 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2203,(R (R Z7202 u24 24) u88 88),Z2203,Z2203⟩,(R u63 Z3270 63),Z4368⟩,⟨⟨Z1086,(R (R Z6116 u24 24) u88 88),Z1086,Z1086⟩,⟨(R u49 Z2510 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3574,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),(R (R Z6350 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2544 49),(R Z7696 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3637⟩,⟨⟨(R u79 Z344 79),(R Z5176 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1543 90),Z6755,(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u63 Z2824 63),Z3863⟩,⟨⟨(R u79 Z646 79),Z5393,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z7035 u70 70),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u63 Z3137 63),Z4176⟩,⟨⟨(R Z889 u26 26),(R Z5751 u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2254,(R (R Z7293 u24 24) u88 88),Z2254,Z2254⟩,Z3393,Z4492⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z6398 u24 24) u88 88),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u49 Z2609 49),(R (R Z7761 u98 98) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3704⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5236 u84 84) u91 91) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,Z6815,Z1659,Z1659⟩,(R (R Z2884 u24 24) u40 40),Z3903⟩,⟨⟨(R u15 Z726 15),(R (R Z5462 u96 96) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,(R Z7097 u98 98),Z2110,Z2110⟩,(R Z3225 u118 118),(R Z4250 u84 84)⟩,⟨⟨Z974,Z5851,Z974,Z974⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z7402 u24 24) u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,Z3467,(R Z4539 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,(R Z6571 u101 101),Z1452,Z1452⟩,⟨Z2665,(R (R Z7817 u101 101) u118 118),Z2665,Z2665⟩,Z3763⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5290 u84 84) u124 124),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1813 u100 100),Z6877,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2965,(R Z3998 u91 91)⟩,⟨⟨(R u79 Z747 79),(R (R Z5641 u91 91) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2146,(R Z7149 u101 101),Z2146,Z2146⟩,(R u127 Z3254 127),(R Z4306 u124 124)⟩,⟨⟨Z1058,(R Z5999 u101 101),Z1058,Z1058⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3524,Z4640⟩⟩,⟨⟨⟨Z261,Z5080,Z261,Z261⟩,⟨Z1502,(R Z6713 u70 70),Z1502,Z1502⟩,(R (R Z2750 u101 101) u118 118),Z3828⟩,⟨⟨(R u76 Z604 76),Z5323,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1885,(R (R (R Z6954 u24 24) u70 70) u88 88),Z1885,Z1885⟩,(R u63 Z3031 63),Z4046⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5731 u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2217,(R (R (R Z7207 u24 24) u88 88) u101 101),Z2217,Z2217⟩,(R u63 Z3274 63),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨Z1096,(R Z6139 u101 101),Z1096,Z1096⟩,⟨(R u113 Z2526 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4773 u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1247,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1247,Z1247⟩,⟨(R u49 Z2548 49),(R (R Z7733 u98 98) u101 101),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3654⟩,⟨⟨(R Z374 u24 24),Z5191,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1550 u96 96),(R (R Z6765 u24 24) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u127 Z2840 127),Z3873⟩,⟨⟨(R u79 Z657 79),Z5404,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2066 104),Z7050,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3152 127),Z4186⟩,⟨⟨Z922,Z5824,Z922,Z922⟩,⟨(R u76 Z2275 76),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3399,Z4504⟩⟩,⟨⟨⟨Z88,Z4845,Z88,Z88⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z6503 u101 101),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2623 113),(R (R Z7768 u98 98) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3722⟩,⟨⟨(R u65 Z441 65),(R Z5254 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6842 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2907 u88 88) u118 118),Z3946⟩,⟨⟨(R u15 Z731 15),Z5491,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2122,Z7102,Z2122,Z2122⟩,(R u63 Z3235 63),(R Z4264 u91 91)⟩,⟨⟨(R (R Z995 u24 24) u28 28),Z5859,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z7410 u24 24) u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,Z3495,(R (R Z4545 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4894,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1473,Z6584,Z1473,Z1473⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7846 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3771⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z5297 u84 84),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u36 Z1821 36),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2979,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R Z5661 u96 96) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2156,Z7164,Z2156,Z2156⟩,(R u127 Z3260 127),Z4324⟩,⟨⟨Z1074,Z6028,Z1074,Z1074⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3540,Z4652⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5085,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1509,(R (R Z6721 u70 70) u98 98),Z1509,Z1509⟩,(R Z2774 u38 38),Z3832⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z5350 u91 91) u124 124),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R Z1894 u38 38),(R (R Z6961 u70 70) u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3061 127),Z4128⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5737 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2237,(R (R (R Z7213 u24 24) u88 88) u118 118),Z2237,Z2237⟩,Z3319,(R Z4448 u91 91)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6168,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u113 Z2531 113),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3595,Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4724 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R Z6203 u101 101),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2537 113),(R (R Z7589 u98 98) u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3616⟩,⟨⟨(R u79 Z328 79),(R Z5141 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1520,(R Z6738 u98 98),Z1520,Z1520⟩,Z2806,Z3849⟩,⟨⟨Z618,(R Z5365 u96 96),Z618,Z618⟩,⟨Z1993,(R (R Z6995 u70 70) u98 98),Z1993,Z1993⟩,(R Z3095 u28 28),Z4144⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2243,(R Z7256 u98 98),Z2243,Z2243⟩,Z3327,(R Z4460 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4783 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z6378 u24 24) u88 88),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2569 113),(R (R Z7743 u98 98) u101 101),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3668⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5201 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2850 127),Z3878⟩,⟨⟨Z671,(R Z5413 u124 124),Z671,Z671⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3177,(R (R Z4211 u84 84) u96 96)⟩,⟨⟨Z940,Z5839,Z940,Z940⟩,⟨(R Z2316 u46 46),(R (R Z7319 u24 24) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3452,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4855 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1339 90),(R (R Z6540 u98 98) u101 101),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2636 113),(R Z7789 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3739⟩,⟨⟨(R u65 Z452 65),(R (R Z5264 u84 84) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,(R u113 Z2940 113),Z3970⟩,⟨⟨(R u15 Z739 15),(R (R Z5600 u91 91) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2135,(R Z7132 u98 98),Z2135,Z2135⟩,(R u63 Z3244 63),Z4282⟩,⟨⟨Z1031,(R Z5956 u70 70),Z1031,Z1031⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z7498 u24 24) u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,Z3508,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5062 u84 84) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1493,(R Z6611 u101 101),Z1493,Z1493⟩,Z2700,Z3813⟩,⟨⟨(R u15 Z531 15),(R (R Z5308 u84 84) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1832 36),(R (R Z6907 u70 70) u98 98),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u90 Z3009 90),Z4030⟩,⟨⟨(R u15 Z761 15),Z5702,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 Z2174 110),Z7177,(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u63 Z3267 63),Z4352⟩,⟨⟨Z1083,Z6103,Z1083,Z1083⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z7534 u24 24) u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3559,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4751 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R Z6227 u118 118),Z1171,Z1171⟩,⟨Z2541,(R (R Z7689 u98 98) u101 101),Z2541,Z2541⟩,Z3620⟩,⟨⟨(R u79 Z340 79),Z5168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1534,Z6747,Z1534,Z1534⟩,(R u63 Z2820 63),Z3860⟩,⟨⟨(R u15 Z632 15),(R Z5370 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 Z2009 104),(R (R Z7000 u70 70) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3127 63),Z4160⟩,⟨⟨Z877,(R (R Z5748 u96 96) u124 124),Z877,Z877⟩,⟨Z2248,Z7284,Z2248,Z2248⟩,Z3378,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4796,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1319 90),(R (R Z6392 u24 24) u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2594,(R Z7756 u98 98),Z2594,Z2594⟩,Z3684⟩,⟨⟨Z406,(R Z5207 u84 84),Z406,Z406⟩,⟨(R Z1629 u28 28),(R (R (R Z6804 u24 24) u88 88) u118 118),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R Z2880 u40 40),Z3883⟩,⟨⟨(R u110 Z707 110),(R Z5417 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z2090,(R (R Z7092 u24 24) u88 88),Z2090,Z2090⟩,(R Z3201 u46 46),(R Z4239 u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5848 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 Z2328 110),(R (R Z7398 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3460,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1364 u28 28),(R (R Z6563 u98 98) u118 118),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2658,(R Z7809 u101 101),Z2658,Z2658⟩,Z3760⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5285 u84 84),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1808,(R Z6862 u101 101),Z1808,Z1808⟩,(R u113 Z2955 113),(R Z3982 u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z5634 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2140,Z7140,Z2140,Z2140⟩,(R u127 Z3251 127),Z4298⟩,⟨⟨Z1048,Z5988,Z1048,Z1048⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7513 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3515,Z4634⟩⟩,⟨⟨⟨Z250,(R (R Z5071 u84 84) u124 124),Z250,Z250⟩,⟨Z1497,(R Z6683 u118 118),Z1497,Z1497⟩,(R u49 Z2719 49),Z3823⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z5312 u84 84) u124 124),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R u36 Z1841 36) u40 40),(R (R (R Z6946 u24 24) u70 70) u88 88),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,(R u63 Z3023 63),Z4036⟩,⟨⟨(R u15 Z768 15),(R Z5725 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2204,(R (R Z7204 u24 24) u88 88),Z2204,Z2204⟩,(R u63 Z3271 63),(R Z4422 u91 91)⟩,⟨⟨Z1093,(R Z6131 u98 98),Z1093,Z1093⟩,⟨(R u49 Z2518 49),(R (R (R Z7541 u24 24) u88 88) u101 101),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),(R (R Z6358 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2545 49),Z7704,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3639⟩,⟨⟨(R u79 Z346 79),Z5179,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1544 90),Z6759,(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R u79 Z647 79),Z5399,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z7039 u24 24) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3138 63),Z4178⟩,⟨⟨(R u90 Z908 90),(R (R Z5752 u96 96) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u36 Z2256 36),Z7296,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3394,Z4498⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4827 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z6399 u24 24) u88 88),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2610 49),(R Z7762 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3716⟩,⟨⟨(R u1 Z423 1),(R (R Z5243 u84 84) u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6829 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2885 u24 24) u40 40),Z3927⟩,⟨⟨(R u15 Z727 15),Z5481,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2112,Z7098,Z2112,Z2112⟩,(R u63 Z3232 63),(R Z4252 u84 84)⟩,⟨⟨Z980,(R Z5852 u124 124),Z980,Z980⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z7406 u24 24) u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,Z3488,(R Z4540 u96 96)⟩⟩,⟨⟨⟨Z141,Z4888,Z141,Z141⟩,⟨Z1453,(R Z6572 u101 101),Z1453,Z1453⟩,⟨(R u36 Z2666 36),Z7834,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3764⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5294 u84 84),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1814 u100 100),Z6882,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2966,(R Z4000 u91 91)⟩,⟨⟨(R u79 Z748 79),(R (R Z5648 u91 91) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2150,(R Z7151 u101 101),Z2150,Z2150⟩,(R u127 Z3255 127),(R Z4308 u124 124)⟩,⟨⟨Z1070,Z6007,Z1070,Z1070⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7521 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3525,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5081,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1503,(R Z6714 u70 70),Z1503,Z1503⟩,Z2764,Z3829⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z5341 u91 91) u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1886,(R (R (R Z6956 u24 24) u70 70) u88 88),Z1886,Z1886⟩,(R u63 Z3036 63),Z4048⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5734 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2218,(R (R Z7209 u24 24) u88 88),Z2218,Z2218⟩,(R u127 Z3292 127),(R (R Z4428 u91 91) u96 96)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z6147,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4777 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1248,(R (R Z6366 u24 24) u88 88),Z1248,Z1248⟩,⟨(R u49 Z2549 49),(R Z7736 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3656⟩,⟨⟨(R Z375 u40 40),(R Z5192 u124 124),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6774,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2841 127),Z3874⟩,⟨⟨(R u79 Z658 79),(R Z5406 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z7054 u24 24) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u127 Z3154 127),Z4188⟩,⟨⟨Z924,Z5828,Z924,Z924⟩,⟨(R u76 Z2281 76),(R (R Z7314 u24 24) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3412,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6511,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2624 113),(R Z7771 u101 101),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3724⟩,⟨⟨(R u65 Z446 65),(R Z5257 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6843 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2912,Z3950⟩,⟨⟨(R u15 Z732 15),(R Z5492 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2130,Z7104,Z2130,Z2130⟩,(R u63 Z3237 63),Z4266⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z5862 u124 124),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u110 Z2384 110),(R (R Z7490 u24 24) u88 88),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3496,(R (R Z4546 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4898,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1478,(R Z6595 u118 118),Z1478,Z1478⟩,⟨(R (R Z2696 u84 84) u100 100),Z7847,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3773⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z5299 u84 84),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u36 Z1822 36),(R Z6888 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2987 u26 26),(R Z4008 u96 96)⟩,⟨⟨(R u79 Z753 79),Z5683,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 Z2163 110),Z7166,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u127 Z3261 127),(R Z4328 u96 96)⟩,⟨⟨Z1075,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1075,Z1075⟩,⟨Z2454,(R (R (R Z7526 u24 24) u88 88) u98 98),Z2454,Z2454⟩,Z3542,Z4656⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5086 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1510,(R Z6730 u70 70),Z1510,Z1510⟩,(R Z2776 u38 38),Z3842⟩,⟨⟨(R u76 Z609 76),(R Z5352 u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1896 u38 38),(R Z6968 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z3068 u91 91) u124 124),Z4132⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2238,(R (R Z7214 u24 24) u88 88),Z2238,Z2238⟩,Z3321,(R Z4450 u91 91)⟩,⟨⟨(R (R Z1127 u70 70) u118 118),(R (R Z6178 u24 24) u88 88),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R u113 Z2532 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3596,(R Z4714 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z6211,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z7595 u98 98) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3617⟩,⟨⟨(R u79 Z331 79),(R Z5144 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1531 90),(R Z6740 u101 101),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u63 Z2811 63),Z3854⟩,⟨⟨(R u15 Z619 15),(R Z5366 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1999 u40 40),(R (R Z6996 u70 70) u98 98),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3096 u28 28),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5744 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2244 36),Z7260,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3328,(R (R Z4464 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4786 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z6382 u24 24) u88 88),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u113 Z2571 113),(R (R (R Z7746 u98 98) u101 101) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3670⟩,⟨⟨(R u104 Z386 104),(R Z5204 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6798 u24 24) u88 88) u101 101),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2852 127),Z3879⟩,⟨⟨Z688,Z5414,Z688,Z688⟩,⟨Z2083,(R (R Z7086 u24 24) u88 88),Z2083,Z2083⟩,Z3195,(R (R Z4212 u84 84) u96 96)⟩,⟨⟨Z941,(R Z5841 u124 124),Z941,Z941⟩,⟨(R Z2318 u46 46),(R Z7343 u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3455,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4856 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z6548 u98 98),Z1356,Z1356⟩,⟨Z2647,Z7790,Z2647,Z2647⟩,Z3756⟩,⟨⟨Z459,(R (R Z5265 u84 84) u96 96),Z459,Z459⟩,⟨(R u36 Z1770 36),Z6853,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2943 113),Z3971⟩,⟨⟨(R u15 Z741 15),(R (R Z5604 u91 91) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2136,(R Z7134 u98 98),Z2136,Z2136⟩,(R u63 Z3247 63),Z4286⟩,⟨⟨Z1032,Z5964,Z1032,Z1032⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,Z3510,Z4624⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5066 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1494,(R Z6619 u101 101),Z1494,Z1494⟩,(R u49 Z2706 49),Z3814⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5309 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u36 Z1833 36),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u90 Z3010 90),Z4032⟩,⟨⟨(R u15 Z762 15),(R Z5703 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2186 u98 98),Z7183,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u63 Z3268 63),Z4356⟩,⟨⟨Z1084,(R (R Z6114 u24 24) u88 88),Z1084,Z1084⟩,⟨(R Z2479 u40 40),(R (R Z7536 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3561,(R Z4668 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1176 u88 88),(R (R Z6238 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2542 49),(R Z7694 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3632⟩,⟨⟨(R u79 Z341 79),Z5174,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1535,(R (R Z6750 u24 24) u88 88),Z1535,Z1535⟩,(R u63 Z2821 63),Z3861⟩,⟨⟨(R u15 Z634 15),(R (R Z5371 u96 96) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2010 104),(R Z7004 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3128 63),Z4164⟩,⟨⟨Z887,(R Z5749 u96 96),Z887,Z887⟩,⟨(R u36 Z2250 36),(R Z7285 u118 118),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3380,(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4797 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2597 49),(R (R Z7757 u98 98) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3686⟩,⟨⟨(R u1 Z408 1),(R (R Z5211 u84 84) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1630 u24 24),(R (R Z6805 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2882 u24 24) u40 40),Z3885⟩,⟨⟨(R u110 Z713 110),(R Z5457 u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z2104,(R (R (R Z7093 u24 24) u88 88) u118 118),Z2104,Z2104⟩,Z3210,(R Z4240 u84 84)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5849,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2340,(R (R Z7400 u24 24) u88 88),Z2340,Z2340⟩,Z3463,(R Z4537 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1366 u28 28),(R (R Z6564 u98 98) u118 118),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z2661 36),(R Z7811 u101 101),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3761⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5287 u84 84),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1809,Z6873,Z1809,Z1809⟩,(R u113 Z2958 113),Z3986⟩,⟨⟨(R u79 Z745 79),(R Z5635 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2144,Z7144,Z2144,Z2144⟩,(R u127 Z3252 127),Z4300⟩,⟨⟨Z1051,(R Z5992 u98 98),Z1051,Z1051⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7517 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517,Z4636⟩⟩,⟨⟨⟨Z258,(R Z5072 u84 84),Z258,Z258⟩,⟨Z1499,Z6685,Z1499,Z1499⟩,(R u113 Z2739 113),Z3826⟩,⟨⟨(R u76 Z600 76),(R Z5316 u96 96),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R u36 Z1843 36) u40 40),(R (R (R Z6948 u24 24) u70 70) u88 88),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,(R u63 Z3024 63),Z4038⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5728 u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2212,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2212,Z2212⟩,(R u63 Z3272 63),(R Z4424 u91 91)⟩,⟨⟨Z1094,(R Z6132 u98 98),Z1094,Z1094⟩,⟨(R u49 Z2524 49),(R (R Z7552 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3577,(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1181,Z1181⟩,⟨(R u49 Z2546 49),Z7726,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3641⟩,⟨⟨Z349,Z5187,Z349,Z349⟩,⟨(R u90 Z1545 90),Z6761,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨(R u79 Z648 79),Z5400,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7043 u98 98),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u63 Z3139 63),Z4180⟩,⟨⟨(R Z913 u84 84),Z5819,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u36 Z2259 36),(R (R Z7307 u24 24) u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3395,Z4500⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4834 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z6495 u98 98),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2621 113),(R (R Z7766 u98 98) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3719⟩,⟨⟨(R u1 Z424 1),(R (R Z5244 u84 84) u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u104 Z2891 104),(R Z3930 u96 96)⟩,⟨⟨(R u15 Z728 15),Z5484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2116,(R Z7099 u101 101),Z2116,Z2116⟩,(R u63 Z3233 63),Z4254⟩,⟨⟨Z986,Z5853,Z986,Z986⟩,⟨(R u110 Z2381 110),(R (R Z7408 u24 24) u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3491,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4890,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1470,Z6579,Z1470,Z1470⟩,⟨(R u36 Z2667 36),Z7836,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3765⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5295 u84 84),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1815 u100 100),(R Z6883 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2976,Z4002⟩,⟨⟨(R u79 Z749 79),(R Z5659 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2151,Z7158,Z2151,Z2151⟩,(R u127 Z3256 127),Z4310⟩,⟨⟨Z1071,Z6008,Z1071,Z1071⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536,Z4646⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5082,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1504,(R (R (R Z6717 u24 24) u70 70) u88 88),Z1504,Z1504⟩,Z2766,Z3830⟩,⟨⟨(R u76 Z606 76),(R Z5345 u91 91),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1892 u38 38),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3037 63),(R Z4122 u84 84)⟩,⟨⟨Z811,(R Z5735 u96 96),Z811,Z811⟩,⟨Z2219,(R (R Z7210 u24 24) u88 88),Z2219,Z2219⟩,(R (R Z3316 u96 96) u124 124),(R Z4440 u91 91)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6151,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u113 Z2528 113),(R (R (R Z7559 u24 24) u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4780 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1259 u26 26),(R (R Z6368 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2550 49),(R Z7738 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3658⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5195 u84 84) u91 91),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6779 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R u79 Z659 79),Z5407,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z7055,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u127 Z3162 127),(R Z4190 u84 84)⟩,⟨⟨Z925,Z5829,Z925,Z925⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7315 u24 24) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3417,Z4510⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4852 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1331 90),Z6515,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2632 113),Z7782,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨(R u65 Z447 65),(R (R Z5260 u84 84) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6845 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2920 49),Z3954⟩,⟨⟨(R u15 Z734 15),(R Z5504 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2131,(R Z7128 u98 98),Z2131,Z2131⟩,(R u63 Z3238 63),Z4268⟩,⟨⟨Z1023,Z5863,Z1023,Z1023⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,Z3500,(R (R Z4547 u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4899 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1481,(R Z6596 u118 118),Z1481,Z1481⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z7848 u118 118),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3774⟩,⟨⟨(R u90 Z504 90),(R (R Z5301 u84 84) u124 124),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u36 Z1826 36),(R (R Z6891 u70 70) u98 98),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R Z2989 u26 26),Z4018⟩,⟨⟨(R u79 Z754 79),Z5689,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2165,(R Z7170 u118 118),Z2165,Z2165⟩,(R u127 Z3263 127),Z4340⟩,⟨⟨Z1076,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1076,Z1076⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R (R Z7528 u24 24) u88 88) u98 98),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,Z3543,Z4657⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5116 u91 91) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1514,Z6731,Z1514,Z1514⟩,(R Z2777 u38 38),Z3845⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z5356,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1977,(R (R Z6982 u70 70) u98 98),Z1977,Z1977⟩,Z3085,(R Z4138 u91 91)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5740 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2240,(R Z7248 u98 98),Z2240,Z2240⟩,Z3324,(R Z4452 u91 91)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z6195 u98 98),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u113 Z2533 113),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3613,(R Z4716 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4728,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z6215,Z1167,Z1167⟩,⟨(R u113 Z2539 113),Z7624,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3618⟩,⟨⟨(R u79 Z334 79),(R Z5145 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1532 90),Z6742,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u63 Z2814 63),Z3858⟩,⟨⟨(R u15 Z621 15),(R Z5367 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2001 u40 40),(R (R Z6998 u70 70) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3097 u28 28),(R Z4148 u96 96)⟩,⟨⟨Z864,(R (R Z5745 u96 96) u124 124),Z864,Z864⟩,⟨Z2245,Z7262,Z2245,Z2245⟩,Z3372,(R Z4466 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4788 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z6384 u24 24) u88 88),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2576 113),(R (R Z7747 u98 98) u101 101),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3680⟩,⟨⟨(R u104 Z397 104),(R Z5205 u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6801 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,Z2855,Z3880⟩,⟨⟨(R Z694 u46 46),(R Z5415 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2084,(R (R Z7089 u24 24) u88 88),Z2084,Z2084⟩,(R Z3198 u46 46),(R Z4234 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5843,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2319 u46 46),(R (R Z7360 u98 98) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3456,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4857 u96 96) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,(R Z6551 u98 98),Z1361,Z1361⟩,⟨Z2652,Z7795,Z2652,Z2652⟩,Z3758⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u36 Z1771 36),(R Z6854 u118 118),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u113 Z2946 113),Z3978⟩,⟨⟨(R u79 Z742 79),(R (R Z5605 u91 91) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2138,(R (R Z7135 u98 98) u118 118),Z2138,Z2138⟩,(R u127 Z3249 127),Z4290⟩,⟨⟨Z1038,(R (R Z5974 u24 24) u88 88),Z1038,Z1038⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z7500 u24 24) u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,Z3512,Z4628⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5069 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R Z6667 u118 118),Z1495,Z1495⟩,(R u49 Z2707 49),Z3816⟩,⟨⟨(R u79 Z556 79),(R (R Z5310 u84 84) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1834 36),(R (R Z6922 u70 70) u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z3012 u124 124),Z4034⟩,⟨⟨(R u15 Z766 15),Z5706,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2189,(R (R Z7188 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3269 63),(R Z4364 u124 124)⟩,⟨⟨Z1085,(R (R Z6115 u24 24) u88 88),Z1085,Z1085⟩,⟨(R u110 (R u104 Z2491 104) 110),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,Z3572,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4757 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1177 u88 88),(R (R Z6294 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z7695 u98 98) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3635⟩,⟨⟨(R u79 Z343 79),Z5175,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1536,(R Z6754 u98 98),Z1536,Z1536⟩,(R u63 Z2823 63),Z3862⟩,⟨⟨(R u79 Z645 79),(R Z5372 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2029 u101 101),(R Z7028 u70 70),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u63 Z3136 63),Z4174⟩,⟨⟨(R Z888 u26 26),(R (R Z5750 u96 96) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2253 36),Z7286,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3392,Z4488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4798,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1322 90),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2598 49),(R Z7760 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3703⟩,⟨⟨(R u1 Z414 1),(R Z5218 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6807,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R (R Z2883 u24 24) u40 40),Z3886⟩,⟨⟨(R Z718 u70 70),(R Z5460 u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2107,(R (R Z7094 u24 24) u88 88),Z2107,Z2107⟩,(R u110 Z3222 110),(R (R Z4248 u84 84) u124 124)⟩,⟨⟨Z973,(R Z5850 u124 124),Z973,Z973⟩,⟨(R Z2347 u101 101),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3465,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R Z6568 u98 98),Z1447,Z1447⟩,⟨(R u36 Z2664 36),(R Z7816 u101 101),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3762⟩,⟨⟨(R Z484 u26 26),(R Z5288 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1812 u100 100),Z6875,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2961,Z3992⟩,⟨⟨(R u79 Z746 79),(R Z5639 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2145,(R Z7147 u101 101),Z2145,Z2145⟩,(R u127 Z3253 127),Z4302⟩,⟨⟨Z1053,Z5996,Z1053,Z1053⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7519 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3521,Z4638⟩⟩,⟨⟨⟨Z259,(R Z5077 u96 96),Z259,Z259⟩,⟨Z1500,(R Z6703 u118 118),Z1500,Z1500⟩,(R u113 Z2744 113),Z3827⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z5320,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R u63 Z3025 63),(R Z4044 u124 124)⟩,⟨⟨(R u79 Z786 79),(R (R Z5730 u96 96) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2214,(R (R Z7206 u24 24) u88 88),Z2214,Z2214⟩,(R u63 Z3273 63),(R (R Z4425 u91 91) u96 96)⟩,⟨⟨Z1095,Z6136,Z1095,Z1095⟩,⟨(R u113 Z2525 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4768 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1235,Z1235⟩,⟨(R u49 Z2547 49),Z7731,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3652⟩,⟨⟨Z353,Z5189,Z353,Z353⟩,⟨Z1546,Z6763,Z1546,Z1546⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨(R u79 Z656 79),(R Z5401 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2065 104),Z7048,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u63 Z3140 63),(R Z4184 u124 124)⟩,⟨⟨Z917,Z5820,Z917,Z917⟩,⟨(R u76 Z2272 76),(R (R Z7309 u24 24) u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3397,Z4502⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4838 u96 96),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z6496 u98 98),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2622 113),(R Z7767 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3721⟩,⟨⟨(R u65 Z440 65),(R (R Z5247 u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6839 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u104 Z2902 104),(R Z3931 u96 96)⟩,⟨⟨(R u15 Z730 15),Z5490,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2121,Z7101,Z2121,Z2121⟩,(R u63 Z3234 63),(R Z4262 u91 91)⟩,⟨⟨(R (R Z991 u24 24) u28 28),(R Z5858 u124 124),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,Z3493,(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4892 u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1471,Z6580,Z1471,Z1471⟩,⟨(R (R Z2694 u100 100) u124 124),Z7841,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3769⟩,⟨⟨(R u76 Z498 76),(R (R Z5296 u84 84) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u36 Z1820 36),(R Z6884 u70 70),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2977,Z4004⟩,⟨⟨(R u79 Z750 79),(R Z5660 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2152,Z7160,Z2152,Z2152⟩,(R u127 Z3257 127),(R Z4320 u91 91)⟩,⟨⟨Z1072,Z6012,Z1072,Z1072⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R (R Z7523 u24 24) u88 88) u98 98) u101 101),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3538,Z4648⟩⟩,⟨⟨⟨Z300,Z5084,Z300,Z300⟩,⟨Z1508,(R Z6718 u70 70),Z1508,Z1508⟩,Z2768,Z3831⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z5348 u91 91),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R Z1893 u38 38),(R (R (R Z6958 u24 24) u70 70) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3056 127),Z4126⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5736 u96 96) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2236,(R (R Z7212 u24 24) u88 88),Z2236,Z2236⟩,Z3317,(R Z4444 u91 91)⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z6163 u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u113 Z2530 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3593,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4781 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1260 u26 26),(R (R (R Z6370 u24 24) u88 88) u101 101),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2551 49),(R (R Z7739 u98 98) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3661⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5196 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6795 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2847 127),Z3876⟩,⟨⟨(R u79 Z660 79),Z5408,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7068 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3164 127),(R Z4206 u84 84)⟩,⟨⟨Z926,(R Z5833 u124 124),Z926,Z926⟩,⟨Z2295,(R (R Z7317 u24 24) u88 88),Z2295,Z2295⟩,Z3418,Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4853 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1332 90),(R Z6536 u98 98),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2633 113),Z7784,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨(R u65 Z449 65),(R (R Z5261 u84 84) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1726 36),(R (R Z6846 u98 98) u118 118),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u49 Z2921 49),Z3955⟩,⟨⟨(R u15 Z735 15),(R (R Z5587 u91 91) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2133,(R (R Z7129 u98 98) u101 101),Z2133,Z2133⟩,(R u63 Z3239 63),(R Z4270 u96 96)⟩,⟨⟨Z1025,Z5865,Z1025,Z1025⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z7492 u24 24) u88 88),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,Z3501,(R (R Z4548 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4900,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1482,Z6600,Z1482,Z1482⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z7852 u118 118),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3778⟩,⟨⟨Z512,(R Z5303 u84 84),Z512,Z512⟩,⟨(R u36 Z1827 36),(R (R Z6893 u70 70) u101 101),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2990 u26 26),Z4020⟩,⟨⟨(R u79 Z757 79),Z5694,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 Z2168 110),Z7171,(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u63 Z3265 63),Z4344⟩,⟨⟨Z1081,(R (R Z6064 u70 70) u98 98),Z1081,Z1081⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,Z3553,Z4659⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5135,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1515,(R (R Z6734 u24 24) u88 88),Z1515,Z1515⟩,(R Z2778 u38 38),Z3847⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z5359,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1989,(R (R Z6992 u70 70) u98 98),Z1989,Z1989⟩,Z3092,(R Z4140 u91 91)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5741 u96 96) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2241,(R Z7252 u98 98),Z2241,Z2241⟩,Z3325,(R Z4454 u91 91)⟩,⟨⟨Z1129,(R Z6196 u98 98),Z1129,Z1129⟩,⟨(R u113 Z2534 113),(R Z7578 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3614,Z4718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18412 ok18412)
