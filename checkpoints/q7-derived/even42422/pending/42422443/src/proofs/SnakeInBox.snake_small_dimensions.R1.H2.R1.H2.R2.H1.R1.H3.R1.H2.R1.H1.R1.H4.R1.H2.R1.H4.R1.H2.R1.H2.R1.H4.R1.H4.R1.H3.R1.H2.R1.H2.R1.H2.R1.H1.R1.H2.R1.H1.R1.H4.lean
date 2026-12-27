import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 120959836651660) (lf 1062954526426628132) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091621) (lf 747687703466000420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187977) (lf 3359055) (lf 1187977) (lf 1187977)) (node (lf 59927477723173) (lf 6715398563727063498796) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441748167) (lf 1004406082942500914) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681444) (lf 120957419880486) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035389081661512728588) (lf 3424633) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730988573316399126) (lf 119859653066816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353181) (lf 9002641686692668473352) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410180968664) (lf 127556503011396) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 12818939916) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 846753699786588172) (lf 15369543845) (lf 15369543845)) (node (lf 9445859000902036996286) (lf 8560235117180634153034) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 123154966773776) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 1044957720237375526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 120957285662756) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 9298023798844391161900) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777879) (lf 1004423675799896124) (lf 1777879) (lf 1777879)) (node (lf 2040053) (lf 118758665027626) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 105564055560256) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 103363220307976) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16846119099) (lf 14764703824) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228684) (lf 1116994973108994106) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 680003) (lf 1099000914021089292) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1098955282677628940) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 9003056058540317540434) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3309881) (lf 4630814725) (lf 4630814725)) (node (lf 127554490237064) (lf 95667980976156) (lf 127554490237064) (lf 127554490237064)) (node (lf 12470512453668770955282) (lf 14966734898) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13577380161132323242064) (lf 7453376408669798318116) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1062958370959122502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 118759201898546) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238822162438) (lf 878296495806578716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33539064438813) (lf 9150593980134220103758) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 990868890009632780) (lf 1925349) (lf 1925349)) (node (lf 139105067049149) (lf 134155988795496) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 14965932052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 458772) (lf 1925227) (lf 1925227)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 129204227498123) (lf 113260167282716) (lf 129204227498123) (lf 129204227498123)) (node (lf 14832836805) (lf 14094426194) (lf 14832836805) (lf 14832836805)) (node (lf 7986896947) (lf 8560235096289913225252) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 3260781) (lf 11745239183) (lf 11745239183)) (node (lf 16443220133) (lf 138550679928886) (lf 16443220133) (lf 16443220133)) (node (lf 15101305051) (lf 1004423677276291154) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 107764756545596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118757994446984) (lf 1135014318951071772) (lf 118757994446984) (lf 118757994446984)) (node (lf 139100906021021) (lf 882810539452432392) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 6567806579146423091212) (lf 7047258149) (lf 7047258149)) (node (lf 909407) (lf 1099008059235991608) (lf 909407) (lf 909407))) (node (node (lf 6509830173) (lf 1080977171206242382) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 1004410480049553444) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478765) (lf 909835981346619412) (lf 68726792478765) (lf 68726792478765)) (lf 3490065)))) (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 129757137633420) (lf 765703202493775910) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104396091565) (lf 765702100364902436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885902347) (lf 3178833) (lf 2885902347) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 8264925065921484406828) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211661586583) (lf 1044932977064927282) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675407239156768868) (lf 846767994779959334) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 79724123619464) (lf 3219847) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161174) (lf 138551351017536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 882780298318872584) (lf 778327) (lf 778327)) (node (lf 8389615675) (lf 120959567364166) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 963870386754863158) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 1004406080392364044) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 990868890009927692) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 972892974139195472) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 9150512881256066826256) (lf 11745419399) (lf 11745419399)) (node (lf 62127843434513) (lf 93464864161834) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 801730898994544676) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 123156845821996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843417) (lf 1004411581708681284) (lf 1843417) (lf 1843417)) (node (lf 2007269) (lf 134151828045866) (lf 2007269) (lf 2007269))) (node (node (lf 945853788618670227) (lf 819744752043212816) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001394393243) (lf 123159932829786) (lf 138001394393243) (lf 138001394393243)) (node (lf 9445746397716005191840) (lf 115457848393736) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727329366109) (lf 120960372670546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224588) (lf 12885450816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 122606955347988) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 11006148628) (lf 66528037642343) (lf 66528037642343)) (lf 17248952513))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 16309248211) (lf 13154902084) (lf 16309248211) (lf 16309248211)) (node (lf 1153054011731837160) (lf 9002902910864219226148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611119757) (lf 3260771) (lf 11611119757) (lf 11611119757)) (node (lf 11289920815357025861650) (lf 131953073193006) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 1004421477716131914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 134152364916786) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 864780749122306076) (lf 1761431) (lf 1761431)) (node (lf 68723839311917) (lf 9150593986731289870426) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 6567779557548658819084) (lf 1990887) (lf 1990887)) (node (lf 139104664527037) (lf 8560181060790966075442) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 129749620613140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 13556596756) (lf 7181262891) (lf 7181262891)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 131951865233436) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120960776290500) (lf 14764728412) (lf 120960776290500) (lf 120960776290500)) (node (lf 16577896691) (lf 8707854084876131860516) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 16376021156) (lf 9150449853951027707962) (lf 16376021156) (lf 16376021156)) (node (lf 16980353243) (lf 1099000918718709842) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 115461338054716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 864785697394393132) (lf 3959660571) (lf 3959660571)) (node (lf 106115557073053) (lf 909801897895477256) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 9395699724) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 8117513251714218213436) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 1135026963804553306) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 909817291058266148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792429613) (lf 120952453726228) (lf 68726792429613) (lf 68726792429613)) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 1315106069726666786) (lf 100065222246416) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 61028197556295) (lf 122606687027238) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 11006312484) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 100067101294636) (lf 130304812884139) (lf 130304812884139)) (node (lf 9076798002144061472918) (lf 122608700391480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549875) (lf 97867943788586) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 171528109367350) (lf 9298276011418640646208) (lf 171528109367350) (lf 171528109367350)) (node (lf 1827031) (lf 7231862342004387381256) (lf 1827031) (lf 1827031)) (node (lf 16980599027) (lf 115462277578826) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 1135007172595253302) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 1004413776973873164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108203214782563847118569510) (lf 8560136003903971360780) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658034753) (lf 990910671452045392) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 9298167898639304491024) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 105014769614890) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 972867685371543588) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605194) (lf 3293533) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 8265123224305089069100) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 1062972120760156228) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 846770193803214890) (lf 8121147447) (lf 8121147447))) (node (node (lf 151734014066692) (lf 13087408144) (lf 151734014066692) (lf 151734014066692)) (node (lf 9224227824150620029098) (lf 131956428636256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 134149546344456) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 120960775323736) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 981890282822516800) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 122607492284436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 90165322481684) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 14966898758) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 8560199067492894195748) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973575) (lf 3178857) (lf 1140973575) (lf 1140973575)) (node (lf 12550824083) (lf 7084387493895012302902) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 1062972121162809418) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440295513) (lf 13556596792) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187757) (lf 122606687084582) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 7748371178268217606156) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 1044938474622779448) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 16107724912) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 860280998322323492) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 14764703764) (lf 15906726059) (lf 15906726059)) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 134155184308420) (lf 15571083368) (lf 134155184308420) (lf 134155184308420)) (node (lf 16577880275) (lf 6567806593440074252326) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1062972122370768988) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283609) (lf 129754989428796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959644171) (lf 981879287706239020) (lf 3959644171) (lf 3959644171)) (node (lf 16980091053) (lf 76972189450252) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 111060070252556) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 9003002003250161090620) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 1135039058432458864) (lf 1319057) (lf 1319057)) (node (lf 15906611403) (lf 945860936114782244) (lf 15906611403) (lf 15906611403)) (node (lf 13429788191944845590572) (lf 1044950569250865172) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 1417381) (lf 7600923328666862616592) (lf 1417381) (lf 1417381)) (node (lf 113813078204559) (lf 122606687223846) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 111061680865316) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3342675) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 9297996777246626889772) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549304248956297302) (lf 122609640030264) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980582645) (lf 108863060230186) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 131955220676686) (lf 33539064487979) (lf 33539064487979)) (node (lf 70925010313305) (lf 8117306057544056471560) (lf 70925010313305) (lf 70925010313305)) (node (lf 16846315739) (lf 129755928952906) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 1004423672578670604) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257831) (lf 9002920912068589207564) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 1099008059235991632) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 8264916049926136627228) (lf 15637733513) (lf 15637733513)) (node (lf 63227757748243) (lf 1062942977796333610) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974385) (lf 846766895268331556) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3408225) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 6863008546213539004462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 108864469598278) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 103366038880306) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 1008895936393117712) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 76969572204556) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 127558113624156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778255) (lf 1135012670153392192) (lf 778255) (lf 778255)) (node (lf 1613957) (lf 122608834625556) (lf 1613957) (lf 1613957)) (node (lf 16175145189) (lf 1044925280483049492) (lf 16175145189) (lf 16175145189)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 96218878664843) (lf 8265006121918684200988) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443449555) (lf 655423) (lf 16443449555) (lf 16443449555)) (node (lf 8255348851) (lf 990882084149657636) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 3342697) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 120959097602128) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 66528306077785) (lf 14764703800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10738647176) (lf 1080953531236483100) (lf 10738647176) (lf 10738647176)) (node (lf 12685107357) (lf 738665112055087112) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 120952453726264) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 16912449603) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 14966620196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 103358120001556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375377))) (node (node (node (lf 145136138895364) (lf 3244363) (lf 145136138895364) (lf 145136138895364)) (node (lf 33538124898317) (lf 9150593952646429409308) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426915254343) (lf 16376127604) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 103365233573926) (lf 16309182643) (lf 16309182643))) (node (node (lf 44532435656717) (lf 3277173) (lf 44532435656717) (lf 44532435656717)) (node (lf 30239992635415) (lf 9298239979323086733370) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 6051162634893771505672) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284712) (lf 13153992772) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550643867) (lf 1080958479508570156) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 1004393985764278284) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 120955675049996) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 9003074065242245660740) (lf 2023647) (lf 2023647))) (node (node (lf 15101075617) (lf 85771570872336) (lf 15101075617) (lf 15101075617)) (node (lf 14832672909) (lf 1004421475165995044) (lf 14832672909) (lf 14832672909)) (node (lf 132507057873069) (lf 91270471270436) (lf 132507057873069) (lf 132507057873069)) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 129755929673868) (lf 1062939679261450276) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 7969741127546529169444) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 6862972516317008347180) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415303) (lf 1004410480989077554) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675407239156768882) (lf 127554489745446) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10035389081661512728584) (lf 3449251) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 123158187999296) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 738665108095533064) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 12215148598) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9396019212) (lf 1564859) (lf 1564859)) (node (lf 9003074085041038983332) (lf 882782497342423052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2105473) (lf 9002956974950468698186) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 131951059927056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 127554355527716) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3391835) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763625100) (lf 113261241024556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272279) (lf 1044938474623066172) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 120957688315946) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 138549404860483) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 131955757547606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 107761266884616) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9298289549712696230074) (lf 15570108496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889489084556) (lf 1135009371618508858) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 105014366601236) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 8560235083095773691916) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 9003056064037875679324) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 127554490237064) (lf 6863008536317934354460) (lf 127554490237064) (lf 127554490237064)) (node (lf 14698602707) (lf 1564728) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323209296) (lf 891802891542118436) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284424723) (lf 117659421818926) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 1099000917913403462) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 120958225186866) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 819744752848519196) (lf 1237139) (lf 1237139)) (node (lf 68723570860077) (lf 9150666037728258162766) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1044912086343385100) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 134156257230956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 14631067738) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 122609640030228) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 12616957972) (lf 8255283307) (lf 8255283307)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482329) (lf 14966997074) (lf 16443482329) (lf 16443482329)) (node (lf 8255332435) (lf 9002956954059747770404) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 3309933) (lf 13892722831) (lf 13892722831)) (node (lf 12617924772) (lf 105565599039546) (lf 12617924772) (lf 12617924772)) (node (lf 139103322218715) (lf 1062964968028889170) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943320) (lf 108864268189756) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14496825480) (lf 783720897659125804) (lf 14496825480) (lf 14496825480)) (node (lf 12953559213) (lf 891817738707189768) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 765688907835981836) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 882808886426894396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1135020366734786638) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 891817740586237988) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 1044943972181000212) (lf 68727060930661) (lf 68727060930661)) (lf 3522833)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 9150359758868735950864) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 12819152934) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 7453250307880231714852) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033517067) (lf 3211601) (lf 5033517067) (lf 5033517067)) (node (lf 95119232770189) (lf 9150368781461153497132) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 1062947375842844722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028083) (lf 8117414160427787976742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 3375485) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220062870) (lf 8855446067257749012544) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 909801896485748744) (lf 778319) (lf 778319)) (node (lf 8255332443) (lf 129755660517446) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 981884785264377910) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 882810539720867852) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798663) (lf 1062926485121597452) (lf 7986798663) (lf 7986798663)) (node (lf 8658067521) (lf 990907372917112912) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8265123208911926280208) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192721) (lf 882810541734133802) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 909817289648832548) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957888517) (lf 3178845) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 131952938975276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040025) (lf 122608700489796) (lf 2040025) (lf 2040025)) (node (lf 2023543) (lf 801734195918815274) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 837759150552727568) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109995) (lf 131956025983066) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 120955406614536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329366077) (lf 127557442535506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 13087801408) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1564692) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 882795691481792532) (lf 66528037642341) (lf 66528037642341)) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 13154115652) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837160) (lf 909817290051633188) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 136351119769646) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 1004423676739420234) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 12616958008) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 10940022812) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 9298239996915272777818) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 738667308461096972) (lf 1892515) (lf 1892515)) (node (lf 139104127525053) (lf 8560199075189475590194) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564827) (lf 16107044899) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 129757338238996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 655380) (lf 16040960235) (lf 16040960235)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 136349911810076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134155184308434) (lf 14967079004) (lf 134155184308434) (lf 134155184308434)) (node (lf 16846332147) (lf 9003001990056021557284) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 134153036513444) (lf 9298023806540972556346) (lf 134153036513444) (lf 134153036513444)) (node (lf 14832853149) (lf 1004423677678944344) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554777) (lf 118759872987196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 11544059948) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472877) (lf 105012487913480) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (node (lf 2105567) (lf 8560262131081817030716) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 1004413778584485924) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 127550328799252) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277077)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 7084387473004291375120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435743043599) (lf 1004410480183771174) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 103365099356196) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 3227987) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 7084387488397454164012) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798001593970114710) (lf 122608834625592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 11408965674) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 171531867463734) (lf 117661569302606) (lf 171531867463734) (lf 171531867463734)) (node (lf 1827023) (lf 7453223270889304653832) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 118760812511306) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 864793393975787578) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624304800) (lf 122604942393356) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040927463) (lf 9002857861673805905932) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 1062968266563715152) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150666003643397701648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756624) (lf 93464864358442) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040911023) (lf 990882084149461028) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997285959254020) (lf 3342685) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 9298140892434703007788) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 1098986074036666436) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896983) (lf 909820588586516522) (lf 7986896983) (lf 7986896983))) (node (node (lf 1243008891726479364) (lf 927831143100301328) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150620029082) (lf 136354475212896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 7748542312855034740744) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419772) (lf 127557845188696) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778267) (lf 1008911880586788928) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 14965735444) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 945846087204503572) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 9150422815860589019164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 13557555274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663525096) (lf 9002920925262728740900) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154255887) (lf 3211625) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 102266795671606) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 1099000918181838922) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440295481) (lf 655416) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 860264503768612872) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 7969732107153134878732) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 1098981670956531768) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826967) (lf 16644595832) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 1004396186398179364) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 15570108436) (lf 16040943787) (lf 16040943787)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 9150566931048665137180) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 15839256684) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 765703199876530214) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 3539313) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796951) (lf 136351925076026) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843421) (lf 1062977062656868447) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 134153036005436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107389979) (lf 981891932693938220) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 860277698176778252) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 9395896332) (lf 15638241477) (lf 15638241477)) (node (lf 2056415) (lf 9003056046445689634876) (lf 2056415) (lf 2056415))) (node (node (lf 1581217) (lf 1135043456478969976) (lf 1581217) (lf 1581217)) (node (lf 14832722061) (lf 945846088077295652) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314358828) (lf 1044956066809085972) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 1351813) (lf 8265006115321614434320) (lf 1351813) (lf 1351813)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 11006509092) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 846771849111306380) (lf 105564659515436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 189124053770326) (lf 134155384815672) (lf 189124053770326) (lf 189124053770326)) (node (lf 16980582645) (lf 111062083518506) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 136353267253326) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555800609) (lf 93467615510536) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846315707) (lf 134153975529546) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 981886984287633466) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1044912086343999500) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 945832893065330700) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 8560280157574954451026) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 9150359765465805717532) (lf 15637717129) (lf 15637717129)) (node (lf 12470512453668972421186) (lf 1062972119015325738) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 62129722695761) (lf 8560172045895129923620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 3440993) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260750) (lf 102266258800686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 122608834707526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 107764085456946) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 1080953530431176720) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026797) (lf 138555109113976) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 909804095509004300) (lf 942187) (lf 942187)) (node (lf 114852675792886373586534460) (lf 129757136912476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614215221262) (lf 13825761358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 111057050353684) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 11140382740) (lf 16712016101) (lf 16712016101)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 129204361732267) (lf 8855301932278463594524) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832787653) (lf 1564752) (lf 14832787653) (lf 14832787653)) (node (lf 7852679251) (lf 1062939679261327396) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 3178861) (lf 3154239495) (lf 3154239495)) (node (lf 12685041829) (lf 117659958689846) (lf 12685041829) (lf 12685041829)) (node (lf 1567320846287716380) (lf 122610311200848) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 66528306077753) (lf 15570108472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118757994446984) (lf 1080971123422527516) (lf 118757994446984) (lf 118757994446984)) (node (lf 16980091067) (lf 860280996443275272) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 6272640659568023879692) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 129749620490296) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1004400584444756004) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 120952453529620) (lf 1941613) (lf 1941613)) (lf 3408145))) (node (node (node (lf 145136608681988) (lf 3260747) (lf 145136608681988) (lf 145136608681988)) (node (lf 59927477723179) (lf 9298167905236374257692) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106488855) (lf 16375513183) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 107763280150566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 9298276008120105762874) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304989) (lf 76974940848136) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315284696) (lf 115461874925636) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698127515) (lf 1135001675037114412) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 860280996711710732) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901)) (node (lf 2023615) (lf 7748542346939895201862) (lf 2023615) (lf 2023615))) (node (node (lf 1335331) (lf 8043483056850111528976) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 1004423674189283364) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 6567788577942053109796) (lf 16980484331) (lf 16980484331)) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 129757137682572) (lf 1062972118612672548) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507057823917) (lf 9002758795676143108132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 7084333445201925619756) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441649815) (lf 1004411580500721714) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675405039932162148) (lf 129753513033766) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10035389081661512712200) (lf 3539321) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 9126969352) (lf 794719) (lf 794719)) (node (lf 8389615731) (lf 134153572876356) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 1004400582834143244) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 76971183112204) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 9003002010946742485066) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 136349106503696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192783) (lf 12819185706) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 129753378816036) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582155) (lf 3473755) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 1062952873400983612) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 127554758180906) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 136353804124246) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942040) (lf 111059801817096) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2072701) (lf 15838576720) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224602) (lf 12885426211) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630403) (lf 122606552645652) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 9002956940865608237068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 9003074078436385194076) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 15570616456) (lf 7084369465202851627036) (lf 15570616456) (lf 15570616456)) (node (lf 16309215443) (lf 1826872) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 7748524313849688014884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 3162467) (lf 10537246853) (lf 10537246853)) (node (lf 63225878437907) (lf 119858445107246) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675162) (lf 122609103142986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 127555295051826) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 837759151358033948) (lf 1237127) (lf 1237127)) (node (lf 68723570860061) (lf 9298239990318203011150) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 6272631652368769122316) (lf 1876131) (lf 1876131)) (node (lf 141304224653501) (lf 846774591849726002) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 122610042732564) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 13153894420) (lf 7315742795) (lf 7315742795)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 119857237147676) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443449541) (lf 14497079384) (lf 16443449541) (lf 16443449541)) (node (lf 8255332403) (lf 9002983975657512042532) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 134153036513444) (lf 8265006138411358617658) (lf 134153036513444) (lf 134153036513444)) (node (lf 123709890977949) (lf 1062972121699680338) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445950812216) (lf 111063291478076) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1004411577682149384) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 945859281344397372) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1008926174237950042) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 1004411579561197604) (lf 14698504331) (lf 14698504331)) (node (lf 62129722662957) (lf 1044946171204288532) (lf 62129722662957) (lf 62129722662957)) (lf 3178773)))) (node (node (node (node (lf 286739) (lf 3260709) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 9297933711458680799248) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 14966636582) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 765702101975515172) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3244369) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191327264458147414166) (lf 1062972119552196658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114419) (lf 990883183661285414) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 3391869) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 9298167925027583557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 74772159561736) (lf 1843423) (lf 1843423)) (node (lf 8255332411) (lf 134153707094086) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 1008906383028650038) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 891817738975625228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1098955282677432332) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 1062964968028782672) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 9298140877041540218896) (lf 12282290311) (lf 12282290311)) (node (lf 1513271053890756686) (lf 1004410480452206634) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943823) (lf 90165322645540) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3244381) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 136350985551916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950553) (lf 1004418178778546244) (lf 16711950553) (lf 16711950553)) (node (lf 8121147507) (lf 801734197529428010) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 864780748316999696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109979) (lf 136354072559706) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564909216) (lf 127552476479496) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 68727329235005) (lf 129756465823826) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 927847087293972544) (lf 270351) (lf 270351)) (node (lf 178127595151426) (lf 778260) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196226605860044900) (lf 891802890870751252) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 9482761497348356702400))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503883) (lf 102265050841116) (lf 25841543503883) (lf 25841543503883)) (node (lf 16309182611) (lf 14966882372) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 7748542328248197529636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057755) (lf 1044946171204460618) (lf 68725987057755) (lf 68725987057755)) (node (lf 9150697582724241866934) (lf 13153894456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 9150666047623862812768) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 7453223273088327909388) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 972880879511109688) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826971) (lf 16107462768) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 134155384815636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 14093533204) (lf 16846266603) (lf 16846266603)) (lf 3178765))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 138548935098396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134154915823812) (lf 15570821224) (lf 134154915823812) (lf 134154915823812)) (node (lf 16443662547) (lf 8707908128071660404772) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 3457393) (lf 13892968591) (lf 13892968591)) (node (lf 16376103076) (lf 113262180548666) (lf 16376103076) (lf 16376103076)) (node (lf 16980353243) (lf 1062968266563772504) (lf 16980353243) (lf 16980353243)) (node (lf 136905775456473) (lf 120958896275516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644179) (lf 13087637548) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472861) (lf 1062954524547579912) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549)) (node (lf 2105535) (lf 9002983988851651575868) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 1117015863829921888) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 105014366961700) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 129749620490260) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293461)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 102264245534736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 1004411579695415334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 107763145932836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 102266124582956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777753) (lf 122609103093816) (lf 1777753) (lf 1777753)) (node (lf 2007283) (lf 103365502009386) (lf 2007283) (lf 2007283))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 171531867521081) (lf 119860592590926) (lf 171531867521081) (lf 171531867521081)) (node (lf 1843297) (lf 738665111048454152) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 120959835799626) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 12483584058) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 1004418175020449804) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 882782498147827724) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 1062970465587003472) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 94568469331996) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1004418177033715754) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1062939679261130788) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 9298167914032467279916) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 1099000917779185732) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896951) (lf 990885382684540970) (lf 7986896951) (lf 7986896951))) (node (node (lf 151734483853316) (lf 963859940119330832) (lf 151734483853316) (lf 151734483853316)) (node (lf 9224227824150619963546) (lf 138553498501216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827459) (lf 738667307118788620) (lf 827459) (lf 827459)) (node (lf 114852675792889672658288700) (lf 129756868477016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 107764957872148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 972867685371379732) (lf 16175145191) (lf 16175145191)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 9297996768450533867548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832836819) (lf 13556768842) (lf 14832836819) (lf 14832836819)) (node (lf 1990771) (lf 945846087204864036) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3260777) (lf 5301739535) (lf 5301739535)) (node (lf 16308920467) (lf 9297996782744185028662) (lf 16308920467) (lf 16308920467)) (node (lf 1567320846489067610) (lf 122609640030288) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 66528440164409) (lf 14093533240) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563860617) (lf 1008895937198424092) (lf 14563860617) (lf 14563860617)) (node (lf 139101174472891) (lf 630578720997998600) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 8117306059743079727116) (lf 1990819) (lf 1990819)) (node (lf 9445872510601273245884) (lf 945866977925742648) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564815) (lf 16912449571) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 12819136548) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 15838576660) (lf 16846250155) (lf 16846250155)) (lf 3293453))) (node (node (node (lf 1188959098322862084) (lf 3162443) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 15838576735) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 8707628905994274553894) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 1099008066416705644) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185305) (lf 108864805060676) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 1008900885470511148) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 738667311078342668) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241445) (lf 115458116829196) (lf 15638241445) (lf 15638241445)) (node (lf 2056383) (lf 8707755023276515573828) (lf 2056383) (lf 2056383))) (node (node (lf 1843361) (lf 6862891436130552741904) (lf 1843361) (lf 1843361)) (node (lf 15906463885) (lf 1004418176631062564) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 1062970465587003412) (lf 139104396091627) (lf 139104396091627)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 1876133) (lf 113259361976336) (lf 1876133) (lf 1876133)) (node (lf 999912930287337614) (lf 1004421475300212774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 115459727441956) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3211609) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 8855301941074556616748) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101272279) (lf 882810542942093372) (lf 15101272279) (lf 15101272279)) (node (lf 16712114405) (lf 11409162282) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 89619861889040) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 138552290541646) (lf 67623924949035) (lf 67623924949035)) (node (lf 106389051217826615441096736) (lf 97865662087176) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16846250203) (lf 14093533264) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 1008908582051905594) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1062926485121916940) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 972854491232206860) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 8707854110164899299410) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 2483200005) (lf 2483200005)) (node (lf 11141415048) (lf 9297933718055750565916) (lf 11141415048) (lf 11141415048)) (node (lf 12470404365078690807826) (lf 1099000916034355242) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 111225898279995991999184976) (lf 8707745998485074772004) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940485) (lf 3473761) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 1004418178912763974) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 11946033202) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 1134996725959720976) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026781) (lf 8855401038958056620110) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 76971182817292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 134155183489116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 13826023502) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 122609103093780) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 11408850964) (lf 16712081641) (lf 16712081641)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 9150449837458353291292) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443482323) (lf 778320) (lf 16443482323) (lf 16443482323)) (node (lf 7852679219) (lf 1098968476817162276) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 3195245) (lf 5301723143) (lf 5301723143)) (node (lf 16443220147) (lf 123157516910646) (lf 16443220147) (lf 16443220147)) (node (lf 1567320846489067548) (lf 134155384815696) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 66528305946681) (lf 15838576696) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14496825494) (lf 1116982328255512604) (lf 14496825494) (lf 14496825494)) (node (lf 103916399599773) (lf 12818907144) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 990907372917112888) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 981897979403911246) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 122606552809508) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 103359462211604) (lf 68727060930667) (lf 68727060930667)) (lf 3440913))) (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (node (lf 59926403964941) (lf 9298239962830412316700) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151126) (lf 16376389748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 11140726822) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 113262583201856) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072797) (lf 7231754255613330292744) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933528) (lf 118760409858116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550627475) (lf 11678277678) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 765688908842614796) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 945866977925791818) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 15906611341) (lf 1044940127917113380) (lf 15906611341) (lf 15906611341)) (node (lf 139104127639725) (lf 7305658340891777351716) (lf 139104127639725) (lf 139104127639725)) (lf 3359007))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 1062970471896088716) (lf 1099000915631702052) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 93469494558756) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (node (lf 11068316684945203691532) (lf 95669054717996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 135804116164807) (lf 1004418177570586674) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675407238955417700) (lf 134151559610406) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778331) (lf 846751500763037704) (lf 778331) (lf 778331)) (node (lf 8389615707) (lf 13288210502) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 927841589735833654) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 122604942196748) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 945832893065134092) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 9003056054142271029322) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 138548129792016) (lf 12282355879) (lf 12282355879)) (node (lf 53331750412305) (lf 801734198536060970) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 134151425392676) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 3490139) (lf 15944059559941) (lf 15944059559941)) (node (lf 25841409253391) (lf 119858310889516) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711950553) (lf 891820491177246788) (lf 16711950553) (lf 16711950553)) (node (lf 2072821) (lf 129753781469226) (lf 2072821) (lf 2072821))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976714764448) (lf 9127460872) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 68727732019293) (lf 16375513168) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282651873420) (lf 12886237248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 122606686879764) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 9003056020057410568204) (lf 1908841) (lf 1908841)) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 3473723) (lf 13221568645) (lf 13221568645)) (node (lf 15570600072) (lf 100066027552796) (lf 15570600072) (lf 15570600072)) (node (lf 14430134419) (lf 12819333180) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 8117459195324550135844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988677) (lf 3228003) (lf 11610988677) (lf 11610988677)) (node (lf 11289920813158002606098) (lf 123156980039726) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 1004418179181199434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 129754318340146) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 878304192388087836) (lf 1499287) (lf 1499287)) (node (lf 35738221912093) (lf 8855446081551400173658) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 7748515314347014651954) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 127550328922132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 13288128532) (lf 7315742763) (lf 7315742763)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 123155772080156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443482309) (lf 14765514844) (lf 16443482309) (lf 16443482309)) (node (lf 7718199347) (lf 8560280132286187012132) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 16376103090) (lf 8855301948771138011194) (lf 16376103090) (lf 16376103090)) (node (lf 1810651) (lf 1098993770618060882) (lf 1810651) (lf 1810651)) (node (lf 113643749955258445145505848) (lf 12617121852) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378251) (lf 837764099630121004) (lf 1946378251) (lf 1946378251)) (node (lf 16980123837) (lf 909832137216704520) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 990895278289190972) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1080983768276009050) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 909832139095752740) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 118753162035220) (lf 68727060930605) (lf 68727060930605)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 95667175669776) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 61028331806791) (lf 1004400584578973734) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 97867541135396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 3342673) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 6863008545114027376684) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798002144061571222) (lf 1099000916571226162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 1062940778772955174) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662154376) (lf 3416479) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023607) (lf 9298239982621621616704) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 90169080578056) (lf 1827035) (lf 1827035)) (node (lf 8255135803) (lf 13556645962) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 1080963977066709046) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 909832137485139980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 846753701128798220) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 1098993765584617552) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 9150593946049359642640) (lf 15503646887) (lf 15503646887)) (node (lf 1513262256791076880) (lf 891817740988891178) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943791) (lf 945846087204667428) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3277149) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 138550008840236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 1062957277017636932) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 1062942977796014122) (lf 8121147479) (lf 8121147479))) (node (node (lf 151734483853330) (lf 10939924496) (lf 151734483853330) (lf 151734483853330)) (node (lf 7010609527555859234970) (lf 138553095848026) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 129751499767816) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 134154512400466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 963875884313002048) (lf 778273) (lf 778273)) (node (lf 178125514752004) (lf 1826836) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860044900) (lf 909817289648668692) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162371))) (node (node (node (lf 882795696314450053) (lf 3375425) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 58827831894059) (lf 8264979100320919928860) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 13289119814) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 7969903257133114802212) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973579) (lf 3506535) (lf 1140973579) (lf 1140973579)) (node (lf 16308953267) (lf 9150666020136072118318) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 1062960569982378058) (lf 53332555816989) (lf 53332555816989)) (node (lf 2039929) (lf 13288128568) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 9298240000213807661152) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 738667310071709708) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 990895278289027128) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237135) (lf 16107044931) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 14496235540) (lf 15906726091) (lf 15906726091)) (lf 3195149))) (node (node (node (lf 13356032135) (lf 3260743) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 8043708243428550230044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259268) (lf 15570108511) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443662515) (lf 9003074047650059616292) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1044956066809110620) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283625) (lf 127555966140476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127827) (lf 927836092177694764) (lf 6107127827) (lf 6107127827)) (node (lf 12684992669) (lf 1062924286098661384) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 8560280145480326545468) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 1135030262339436640) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 122606553006116) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 134148203872276) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326229)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 105562780467216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929432590) (lf 1004413778718703654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 14965932088) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028069) (lf 107763548586026) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 7748371176069194350600) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980598971) (lf 127556905664586) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 13087752250) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 1004421473555382284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 7748542315054057996300) (lf 15638257863) (lf 15638257863)) (node (lf 8657838145) (lf 1098999263142838352) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 1409392645) (lf 1409392645)) (node (lf 15637733541) (lf 8043555121041219354652) (lf 15637733541) (lf 15637733541)) (node (lf 50033618214931) (lf 1044928579018416170) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 1098968476816965668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 3375457) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 9298276000423524368428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072694859) (lf 909835989198389318) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986798647) (lf 11945836594) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 981874338628845584) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9395404812) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 134154915053656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 516111) (lf 1116998271643877440) (lf 516111) (lf 516111)) (node (lf 1876165) (lf 122608700391444) (lf 1876165) (lf 1876165)) (node (lf 16712016103) (lf 990882084149297172) (lf 16712016103) (lf 16712016103)) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564352197) (lf 14966931530) (lf 14564352197) (lf 14564352197)) (node (lf 7986913395) (lf 972867685371740196) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 3309929) (lf 3154239499) (lf 3154239499)) (node (lf 133603213598867) (lf 105565330604086) (lf 133603213598867) (lf 133603213598867)) (node (lf 1567305453124927516) (lf 122610042732624) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926621122617) (lf 14496235576) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14563942537) (lf 1008913529384468508) (lf 14563942537) (lf 14563942537)) (node (lf 12685107373) (lf 74773166194696) (lf 12685107373) (lf 12685107373)) (node (lf 8929278100447367282850) (lf 8560027917512914272268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056891) (lf 1098989367538040888) (lf 1056891) (lf 1056891))) (node (node (lf 1826959) (lf 16912769148) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 11006631972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 16375513108) (lf 15772246187) (lf 15772246187)) (lf 3326221))) (node (node (node (lf 1188959098322862084) (lf 3195211) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964965) (lf 8855446047466539712540) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587159) (lf 15839518828) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315699) (lf 11140530214) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 3195253) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 9298167921729048674362) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 630578715964833800) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360920) (lf 111063828348996) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361547) (lf 1008913530458210348) (lf 10537361547) (lf 10537361547)) (node (lf 9298023808194401632412) (lf 1004392886252634124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 118756651761676) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 8707908145663846449220) (lf 2023663) (lf 2023663))) (node (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 15906611397) (lf 972867685841567780) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 6272640672762163413028) (lf 16175177963) (lf 16175177963)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 1004423674323501094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960495) (lf 118758262374436) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 9150449846254446313516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885015) (lf 1004418178241675324) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 115460130095146) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 94568939282476) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 119861129461846) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095537184) (lf 9127264264) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250171) (lf 14496235600) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 1080966176089964602) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1062972117002059788) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 990868890010124300) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 9003002015344788996178) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 15570616484) (lf 7084333436405832597532) (lf 15570616484) (lf 15570616484)) (node (lf 12470512451469747699730) (lf 12819251250) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577380161132323242088) (lf 9002893903664964468772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279629) (lf 3490145) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 1004421477447696454) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130775) (lf 115460666966066) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 774708756574732316) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 8265123242996786741326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 945832893064839180) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 14362001443) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 12818448404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 11945787412) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 9298023790048298139676) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443400389) (lf 1826896) (lf 16443400389) (lf 16443400389)) (node (lf 7986896979) (lf 8117513238520078680100) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 3244397) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 131953610063926) (lf 16443138213) (lf 16443138213)) (node (lf 15101305051) (lf 1004421478253002834) (lf 15101305051) (lf 15101305051)) (node (lf 70926621024345) (lf 16375513144) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14496743560) (lf 1134996726765027356) (lf 14496743560) (lf 14496743560)) (node (lf 139100906021037) (lf 1004400582565707784) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1062968266563715128) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 882810541331480612) (lf 15772278987) (lf 15772278987)) (node (lf 62129722712109) (lf 107757508788244) (lf 62129722712109) (lf 62129722712109)) (lf 3457297))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 33538124849165) (lf 9298275991627431346204) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215052822) (lf 122607492333618) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 118758396592166) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407757334) (lf 117660629778496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810589) (lf 7748263089678137262088) (lf 1810589) (lf 1810589)) (node (lf 1153058410315186392) (lf 120959433146436) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698111123) (lf 13087653934) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1004396184787566604) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 134149814779916) (lf 16443547813) (lf 16443547813)) (node (lf 1958079) (lf 972888576092667978) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 9297861653864642740240) (lf 319523) (lf 319523)) (node (lf 129757137682628) (lf 1044925280483532836) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726061) (lf 7453232293481722200100) (lf 15906726061) (lf 15906726061)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p30151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b2229c3a908a50f2e1d283ca8927144424944918a221242247c511091d0c161c2830486130e1418442d984160b62137c20904dd0f261d283c8878b0e941e243c7874a0f1a245c51109151236288848c87270e041c945298a1a14a2264c50f0991131628784c48987143c26144c78a1e131a293c50d0a4d149628685248a57143429543cd874a0f32843c209210d401e2889006a01b0e1480650d98c56194286bce270e5238823ffc7ff0375435601f83b2a1a704cc83483b2a1a33f040ae4839920620e2867c62b0c9504360f8810ca19b05e40d050cb8d0a43261d990c790ca23ea862c117214d430e0f98396a1831fb447d50bf8bea18042ab43cd80de168c1e650bd81d2039401643b387360eca85dc5050f2e147a85ccdd11dda062c6bc50b7870e03847fa50b582d2065a3fdc85b0ff5427e0f3909ea1671c5c19850b1a0860652291c5050a4542be31386250aad42b61c28147060942ae45d890192062402854c7670ede1d32853c39b007e04c483483b2a14b2a5c52e8a53067628ea851c177016e0682850c79b0c121d3a84fc5050f2e147c81e8fb8a1270e9c2eb8556952f424c54f833d152d0cce1c18332a13b06f40e381589043171c042853d04a223344268820a13707140e98158a133425484bc1e9038e06922d0c5a10b3a1e02163c203058d42560f48158a1270d041a38ae8a1230a146a3508f8e2e0cca819c79b20651f2645a87c8a11b051c1854feb874a165c1e44395870207cc1b3839490533fac414508b81a60aba330c58d0cc20bec29e82250f82233219ac383066942261c187170669421e2eb809d04d90af61c382bca10b0e040f68392a107357c6b5827b1af942062af85b2a0ff0ae483ec6330c5e155a83dc475093541e6100808504a50e663d58398a0ef347c07b8d68a0eb1e1c39a50738292123a7e9c39f0b923f4c83943b180760ec2839c2010116094a432c8b510c941c60de81c702c141be08c803d201241b67ff81308fdb22d43f6506b873606341da903120d3219c3f7c84d0fdd419e0f787730eca13ec295481d8a8e152439148158a82150c39147df8f5614aa09cc42b03ca1e4c282861d06fe034c18b88b7117a245447787fd1052244c3ef88ed20c60abc08081030c82190c124858900aa021401785c70ab6094c40f881d116a23fc3dd88c7102a003c29e822502721ad40dd876302ca1c0c19a50658f5607e41cb50638c3a0dfc06982aca0c3243448788eaa0bf0384085438f8f120de40f38349071d417630e85e70c81416e28287930856148282cc39b076315941d85023810a408a7f0c5631fc1415e32e811702620b1c7bcc10f0fc938fe82487990f0114b63d5852c9067022c128410f920e20ca084c10f03820422296c50d03f214b20b1c1630ad6159c7bc41639c7a158c71f415f82be06fc0b15055824e114a829c7c510bd40ee1bc903aa0a300d41d84ead8402080c756504f909e413648a8828a09722e43fac90f0fe9412638987110aad411e1c087a5073141161c08398a08706c4080441f8a2603b420f50418e321124262503f8a0a079c81d8521207b215c45fc8c1117d40ee0f38390a073051c0f98160a06f1c3c0b98320a06b0e0c38f90338c4a1e020d4c1f90731069e0d381bd0351407e29e901f0be140c608b8132a05f158410a502d8b1e01741e0502b842601dc814c8090f8b24243e247018c56193a10bc281042d1bf638087670df9409e3cd874ca04b237c4055023805e03dc05750218f62217280fc8db120e231280ec7290d0d403e0fe8039201d406e2e285eca03307cc0ae501783d2057280ac3b10be2404e43088df91fe237a083c19d020e032a808c72b0d0d1ee63dc88f90d0d403e1418216a01b1b2c0a9830890eb21d4483885c876b15a401f83b4a017046409950098ad6085a803c6cb02a6123a802c1e10376147c3fe8915116d400e1d0865b02321102800c1331fff20343f5c8e70fd53ff60598875120e1f327fdc6e90dde1e027fcc6290c9d3fde0e081bf057a1ddc1854ff58c560af2329c091019517ce286852c8bdf1bb437a87808a6317cc29885ee8c9b19343b486529fcf17142f848199066241c47a48138b663f9c40940f581ea206220fc635083d0aee1c382ba8eab144c31a84228ea71d4c3b287549fb301b40164007800e000c7ec4ff3828e05627f8c513083d20660188dca8f831f0440c4fef902e21c645a88709fdb1d8c32189131fd724544744fe991ea21a648388748f631ec44344fe7920e23427f2c3fb1cb5382e2e385c51c15206e483881a9fc721ac43b4fd58b8e3f527f0c72b0be13f7e0a481d8912b1ee444a4fdd800e00047edc587077d234e2d987b38f66234a435c7b310d53f662e283d89faf21e447f88929fab236c2f84fd387b23f463de881e90fb21d448388da856f0e1c15b47bd8f7a21f27e7c90710253f3647f881c9f9716242d94fc9820a3f1e45e8fc591de1f7a0a8c14d02a200b27e1c14f029600b27e0c145028600b21cbc381072d3efe06981029f7b143c1ee841e836f06dc0d8870906461cdc7ddc843122a242a7dcc379071d3ede05480fa9f6b357c1418ea69f67351c712827d1c0d3ec61418d7e9f5f157436d8680842707f41094fad9de218ec777406b80ce01ac0ec43af87360eba7d5c28504f6357a7d4c27b0502381a7d3c1e70719) (ReplayFast.packedGroup 6 0x46663398780a32f07b43d48396a32b188c156519384fa19028c8c5b30f6620228c7c7bd1001463638f8334a317034c30e906ea3130d2c3c58fb8a30f07748c18197868a065a8c2c0d30201460e26987890a4146063cf90c2a2ff095c3b28769066a07248a0517da2821dc419a517b82d245e63848322a2ef1e9c29551758ba209a27efc5111fbd45ce3d390caa2e31e2c8b6516f8f5219428b6cfb90e6e233c428516b84960c8a3e7c0b30b661ecc3e7516982f6449a87cd0f90c81459e06281a2a1c71e4c871905aa2cb0f3c20a5163815245628b0c2b7057a18bc136515f8ada457602083ad042a456e4088866a2b3034c125810120c6455e82687d8a2ab073c0ac51539f860c2a8a8c0df082d453e269910ca29b1c84264510d83c210ac054905b221a22f40d88fc502011ade302855684a3182c32641978e1205a41bd84d30f12078428288b71172210c3fa88cf06460c840cb81990e6e1cd480e80850b8e197408b85ed11b6206c087880504a20b1c35b8621118d452e2159106a293051c18451038c36440a8a3c0d3228b3ee48898100a2871c6c0be82d7066d44fe30e913ea283095c15d513fa22e23cc320513d8fea1ffa89dc3e9080544e63fd89109ac70a0c6b1513782e61c3c191513587ba130a899d0e30a41410e8218198a263444c7dc512f89f214aa865c1ef219544b62cb841aa25705ec263512982d6134438384baa24f0f7426351258ace0a0c80790250be144360f0910ca24707a40d1512187c2027a88fc7091fa6187412590f791d2413442190f7055906de3848737036e242c82682aca23b23c4321511b87ba44660c28721098d445e0ef91158f2a3ee2889c7e110ad44463cb8fb8a21f1834351874ca21b416c885d04b033144260b58198a20f1e5c7dc9105a07a1482881c0d5082944064738642a1ff05a40cc50fda18e1a2287dc7571f7123ce42c88f2a1f343cc29150f783620c8a87ac52121e722fc47850f18c6a0aea877c49d079543b60fa852aa1d7188c157506ba0d6190a3fbcfc50fed43a644a8862a1cf1c1c25c5061a0c21cda872c51f21c71cdc870c8cf1171437e82d90dd9f8e040a1ccc3810731436e05f81a2a19713ec2955091918e22da030c05f00c20762846c7bb1001422e0f990449f9310ac7e4905aa0ff06ec464506f82021904835c7e311e541762b490caa0af02e4016505181aa040a81fce150ad2389a819c78909a6147a818cd7b1e7e09f4752502f91ce1902811c62b0571212e42588c2a03b1cd42b1873682730e0c09c482184022082802c505200940561cd9014a0130e14846466183fe19827fbc38720fd3f6e10190569fa71e1c82e4fb78ac640727d3c379207d246e0ee8fb692331c4c819491781163f4a48ac2812121244e1bf908a8fbf14343ef490f83fa41ba486c39b20a1242601f906a90671724419490784fa408a481c7a90c9d23fe0e18ff683531e9c0d448f9873a3f6a477c03d201123b60fe902e820f010c08348c1807e40c2107c1fd041d0e461bc8390855b0dfc15642538402094a12ac20104a909461008250916b078c7df45218a0a14821dec39d07790f061ce83c085ff0df417f422583fe0892111c1ff04450abe1bf82ae85530dfc15443d9873e0f62180c37d06010aae1bf82aa842b07f410a421183fa0842164c2030591229e1bc8fa6871b0de41c6438b86f20e2a42dc03f075d0eb61cd83ac887f0e8421f43bf873a0efa21dc3a1087510f61d0843c8977141c25d44158a1610523f8c85b0fe1216642d88589097216c425483190b620c23f1c85b0fc506ee46081ba8ff323043fc488591822212426c8c1114d1f8646087e0828321340a0400f909a003a408c84d10211f5e42687d68f9721343e54837909a20da3ddc8b50f7522c645a88b08fab22d43ea4897916a225a473c8ef11d9220e4778882905b23bc416482791de209a44dc9031135233e487890c9147243c4514845921e2112412c90f1049231e48a88c68f7f24543df48a1922a2282440c9151101210e48a8842919b239c47c48af91ce22ba44fc8e7113d20fe473883e915b23fc456488d91fe223243cc8ff10f11f4647f87d0913b242444e488b9212222a41ec9091079201648388048f5f241c3d74891920e22423b1c9170ec5232e48d8762919324643b148c792261d8a2c8c8cf0b2114f6464853c918b231c29e4805918a14f2401c8cd0a792006465853c8377200c0dd47fd900206ea3f8c80503751efe3fe81ba82831fc40a0400f8f7e003a3ddc7bb001d1ede3db800e8f6b1ed400747af8f5e003a10bc1fd0ac6085a18fc37b063d0c861bd832086470dec19144b98a0e12e223ec50908f911fe284847e882f142c20b43d7873e0f5a1edc39f07b50f561cf83d488830e84220451f8a0a147a28ec5050a3942ee0f390baa1670e0c859439983f20e62839c51120e5424e1049092a11f0e0c847505b83ca416a81dc7972075417e0fb905ea0ab19e482a43b587360ed2807c567201d40de1bd9036a05b0e7481650418a1e41027fac3871fe90ae61c382b8857f0e1c15f44238a26108a133c20904cd09ae104826a84d3082413444c18a1e13021f4c3a707d11076289841c8837144c20d44218a261082183c385060d0c2e1c2830a861b0e14186433787060cda198c38306610cbe1c1832e8467081c119426d8412)) (q (ReplayFast.packedGroup 6 0x4a7c5b08b5316c62db41f78b6b1fba2d9a96ec40d077d3f7620680071fc63f7296dcc4925b30fec6394b8f96f64aac5c752d78ab616cc62186e10db631942328c78a5ab161c2d848e5816623947f348f9881a23e2969cfe307b1207e40f87d524e14b2e9658c6ca583302c9608bd4a5a3302c138929b189231cc61283fb04ea2e02967c11902614b3632785bea597302c11c92bea5931f2403c52998e524a62963c6f30b7d339e08c8383070a4a0c16c866f19cd4b16151829b25871744137529b87060e141c382692536099a960c235257f07440e18158a57b1f2495c52bba4b220a44895029807a40a2956d2ad04294ae602b8078a56f024413752b5810a02ba959d29f070a0e1c2c285870466018c5b152b18eea0e0c3bf8385070e09c495785470bb208cc00d8266a55f0e0c1c3827104ee09a461252ad901e219448652ab87060e1c954c5d7013a09ba66cc5c907b12efe66c818d177d4a9e07b8c5aa51b1574946486f887e225443751918ac2464447652a58ad60852951c50b01be06ea934c11724d14a3632e928ca543225c407529f870a0e1c94ec5a300de08ca94dc547003608ca94cc567042640947f35297900e203c40588690faa237c1ec80af085217b28adc56d22b54a562c383bca5271204948c06507954a3e04585c907b54a3636c8684a51721941d952898e920dda943c80f0faa02ca942c3fb03454a0e1c183852503049c33c82d8a4ff083c93780aea4fb20c4465527b87060e1c936527987060e1c8ba52778cba045c93b830f24e549de163883524eb1fb40985273826243043425271810a02ca937c7d1101549b60488266a4d700f4934c1311ffe23b2933c58700ae0f02932c03d02623ffc10a52638b2e0f2a930c667023a10fa92fc2130d0a4976466880ca4b7197434252598c3a19021bdc37b0e12231a92bc795228b078c8a25255a4aa495c58b84291441495e2158425143949565118b19084e2cc28adc041075a456c10952538412081c15c4a1983ce079450c52518f52422a8ccc6772331493e3848736a49b0b54094866d05d1473e01690bd239d492e01e820ea4930aec15e825b0456155a923c1f5029214a43b38490a48b1e9c2f9524383823fc2920c7af0fca04c28cec0df233948fe3b387770c95220e0f280d51106148a91ec1f3072540a603c9029042948ee02a9239806a01e41d7d053075d3f660ec81211fb148de0c28721098948d63cc86990df543863c490e0a25f07d43ce912ea467444c1c8523182d21c2419047df83f21f7a910c789099a14828d4c7a30be545ee0f28427235107de1a6824b22f502f60fb80e1017a4882917c4d30331200e4088802a0bf0d3c1c9454f9f8600b41668308817b07dc1c9905f01220d8c1a7826d0102153c10480bd245b3f040ac522b884a29a2885c1e102d6133c885851e956735ec1418e22947b35a41418e10946f28dc55984cf147928de26684d3146d48a69148497165a133459d522994c6134c59352279c3e3cd41418d76a44b1c1c8994fb19c4e3ec47a1412586ca4212090c12502420762911c4430915488615d91b78ed24112888c7a920892d0e0bc835903412d065128b3708522c6a519c26b0c5a46da517c1e7109e4442514ca29169a28cc2138b42945328a42158429168128a651784251451487e31a80ed084148565129215166d487613a8bd4a24305dc0739120a437384c6b582751d29486619d9217849644da90ac42b1665484e191920d1f714846125833b0e1e05cc888920f864648364228850a417024490451bfa37e0eca904c5d104d5481e82782ac904f079c888482384960cec1448823104e413442a82ad0eb23ee2902cb33240728942138b1aa403078c8318795209a213c1c851d38e1e474a8d1c8c72345410e0ee87e10ff2410a8ffd18323fb3f1c080517f8f2607948bf423181d208c415e47fd8ffa04028fdc043019547e6221848ea3ef015411251eb8c6a47aa8fac2b7039e0c328f9c7070e6d220e20a8883117947c60a48490a1c3147c8708734836f092c0db51338f1244ca8f7d0bd057947b61d483a7098547ae07682bca3a7092c83191d3064547a61259062a3cf05e40d2505789fe071c0a281432246459c82b51e5883e421c87851e387ca060c26350d182be01fc86851db87ba476a8f0c78703ba179c8efc0a920dd47760398102a3b71d943b491d9898e475e0e48ff0a39741143b38769239544e689c8198a3ab1fe442451d3908a20aa871c4f30a5540be2f3842b0f12416c87188bd0eba40ba8e8c55f0765473e12c82ba89770c8c25d884d109147360e484c6a31f105c20a8587231e0f6a8e5c227057a073c18551c98886401a8e3c5a300de0f2a8e2c4430795470e0b68320a2fb0d448be51c184ae43c607690f0a37f16cc8dec7b310bd46ee0f79176a3370e0c8cd51b9868e46aa8dbc5d71fe1449e38a9126a36b182432751b38fea06628d8c14702b9441e0f39106a35f226c45d51ad914622e28d5cfb903321fe442b51a981aa04028d3d15b076545fe30d80d520dd45f68bf8257072e06f40e0917ca2f305a48bc51a582ea05dc0165179868a45e23fecfc50ff9468e4748640a3271874069888711021f8c41888e92325468630e80d3116e22f48268fc511ce464e8319193020123963eb88e4a33f1b0c3c0519d8c4610528cdc71b0666) (ReplayFast.packedGroup 6 0x4b9c11a8c1496cb16242c387bd26123054642803d00622c6c11a8b64a6131614984451987661462642c7bd0b0e162484d92e7182a321411a926916354c26288851307894c1e288851319260f346084b1b8a22144c58d4cbf812209aa28dccd70a3632fa982c7cb10e54c0e258851a91ab1a1446a85ae9723144c6728cd5198e32f431d840d16312dfe5bf92e117213f260f28fc8a5db33442588ce496972d2c53e4b45969e4bb45a2530184f2064405946818e521a0297fc65b0d092d2e5a584cf169d30ee141827518754bf620692ee8b5b16b442f52fb8ba209b258dc5890b0e2f3c1e68be49003079c3cb8391207a42ea3dec5110a2616242c38ba7079a2ee23dbca6b099e2cca28dc50f0a26103458a400d89620e7c483887b0f7a2254400800d0881146628885130b12161c60983cd1951104e1cf92f3023a1eda208c50d0a22140c287851316362ccc5968b250826104428d8519096a12cc23d847920fd4be6288851318460f3466152f7899a1a2297ac5d10c294bce2588bbe8b5b1ecc2d652f18a1a1444590842516454bbe02e858f077d4b5e32d92d720154bb62128b3894df143c289840d096229ba3dbc8950f6d1ed63da8879195d4bae32e86869ffb3ff41ed52e989621ca459752e78a22144c95747b98f72218a972c11702614b8e05987d30fd604d2970c50f0a264b7e04e85d707d14b76324922a96a700fc5a940dd8036032a06cc0d901ba1eba96dc5110a1e4ac296cc13125af430434352d586120c2c16792d1845e155a965c85b1817302c433519581be4652961c1e1256a1482960c89d10bd481e06f8623240d44068808390a57b1e4c215905b256b43cc3215101a2022152959c7cb2571235646688d4a517144428781110232045c5ca8b850cf2114a46bd28b11ad4ac61d49054a55f01941e352ad8e42061419a516d8f161c1c8b652ab86b6423a915d22b14c14a9e3d086fea53f045c32e81311ef20b2294dc3ad0b6346f42d852978abe49ee37085b28447017411151ab850623ba8d3c53b088141e680780870b8a4a5a812c325210d4046800900e9fbb02b41eb842709ad339e0c5900a99731c542604cb7853e0a8c1ab826e9967021c0574caf810e17141ec4b6d8b0e2db2653c5c704fa41e264ec58923ed313e2c385b2985f48341c64c2b9132302e3f78130980341b48074bfd8ede1d9c5f8c6a50e9d2f9e624915f17a92dee2b68b7a97c715ac32e8215058e043c4034bdfa3121efc4274bd183be46aa5dfc11d0cce11025dac56d174701041d94b8f8b8e17c2482c8591209238646688e0971b1e44372890510b20e425b3c79107212a661a58a9896c712c42204b618f82219a54bc539058d14d65b38bd5171a0b6c54b8535250631245d58c61188e2d845b188fa971b0b7c63c4a9785be31e46248a9718e52e2e145927a952f14d454b8b8096e73f3c1114a97a5060b6c54b4b6b807e04645a9c1310fd6218c1da4a979886311c14b867d07061db43bd83811756318401f865b02324afc11d86f918da1b6c54b8685218204ca29ac5350ad2312229acb6725060e0c1c28b6b18f219bc16c82df02222fc45d1803f0abe1594299853511b207fc1c183850cde0b6400e82df17fa2dcc6008b5317a204c43f28891087e11cc1fa8be701161ebc02e926317c52dae5ef82df19652d9e5b5856d0ad6159c5c58cb3195e0b745a98c9d176a30ac01e8b6704e641b49254b7b808208525b5d15d18912d9e0888ce696c721941da4b618cb640425adc6db0d092d4e1c183870ba24ada483c08709620f6a46ccb6725824b2c2b08c0b253e0e141c38b7b2556241c03182330a8e4abc62d8b530b8e30bc5df8b6b11b12d4e965863b25821584618490796f60f3c9608b5b120e0a0c13b8b8e920f176c5bd8b5b16a64aac96092cb0ac2302c94f821310121ecc62d8bbf16c620243d9880f0faa4b04965856118164a7c31d8bbf171a241c6174b5b8bb62d4c95592c1259615841f78b6104ee31249568b5a96c3176c5a992c12596158410991a7194e2d825bdd2c125961584605929f16f632e465b863b0b8a30c41388277253630ba618c2110bdb40942f64b7ba5824b2c2b08c5b177e236440882110bb64b049588c0a96db015c96e4b679fba4b64605929f189e4b2c5bd8b6d16ce4b042b0821310121ecc62d8bbf8b0e18ec2d84b7b98e62e047ee83ed07ee2db45b392c1259615846058385070e2dec03182330426151c403880f10d21f546188c2524e22efc0428c0b253e313c9688c5298633f741fb8b6d16ce302c1c1838725360a4413780830166319c0c88c4696f72db45b392c1259615841c1838716ba4a9c109880f0faa4ad40578b7b01064b0a5c6d2c125961584605929f25aa2e325bdcb6d16ce4b04965856118164a7c5bd8c2f16b630c402b80f720552db67ee83ab2582302c95e8b6d25654af6605827125364b0413a8c24994f4b2c605929f194e4b042b08213257a203a8d3d2c1259615848d34fdd96ce312496092cb0ac23f741d952d18b9210341ec4fdd90ce20445b392c111da4b2a5b3d2c1008200e45b392b31fba3122959cc0b04e24a6c9608b7b04ee4b427eed2c10082302c5b6c3fb07de4ac49684b6b902208425b3cc0b25964b0401992b3007201042b0821110121ecc5c092db25ae31225a9d2c1006600e402092cb1816))) (q (q (ReplayFast.packedGroup 6 0x13d4294533f8b0e464299ec2e905a20dda31ec7930c7a148a99dc15306154ce62e28c3096e72dcc40353379f8e03f2111c58f0445228e4518850a4df13fc89140b1807202c49378212a66b05ac89c91f2a6670f2407482b6a6630c941bb532f864a0ba2995c08f2655414e276874c920b061419b407ba0a601ea1c6c38d120a1b9a242c06d090a0f2a996c7c300ed037600880dc96c32d8496e532b8336032a994c49d07894c9e3b487770d3e16ec37c4d1180623442438c81710e240b285dd0bb207a229a992c589237d4c8e01180caa64313f43a6531f8242114a05ac227201102c605a800301614c760328feaa637414c4865319a156148a98bc17906654c5607082b68c7b22f4473863c8c6f0acc31b5313807e197482e531180ca0f22987c03b0b6316c41d9530d8266002c059530b822e10f2984c09904d54c1e159826897e31dc43b48bf0a60705d409444138406104a8dfc55f237d30c62b38c30a02300e48084c0180723002980c4a72351473e92991cea49341f4924482184fa208280ac56520292d6e2ae8b5aa5f3021498046818ac61a02912c4cd244949a601e92689107109c44152bb8c3a4aea559cab31e7d45fe214917ea45f07849175057837e415a89fc795227d447e1a1911ea28f078c8a34cdb8b26336a60dc1e518352de62678b78a5e300f410a52dd8abe43528d5c1fd23554a5e2c4929699cf00dc67352d780760eca951c37f2545459e0f98158a29f13fc8b3510f89fa443a8a5c34d229d33160f2914a829f053c6625231868e445a8c4c3452461460e0ef9188a2d307848c1512789da449a419c4ef22d10ec61cd83b08403080441941a9870206a2477c1fd11dd229e3cb88a6a4170a4c90543958f3e0e52610c05b18414a360de81c9021549860bc8336a4bb157c48651bb8ad20eca8dcd16104cd469e1f080e7083941ee2c985950f01139627291baa0ab024404682baa0032ca450f842716293e9e0bd84c499e307bc293415b83d2056a675c7770ee219ec8574ce180da0f1a66fc1c7037e068a66dc5cb0ade155a665c59b0791332603481d8998b08b41854ca1822e197a61ec62d0aad307e27083dd183b476c29581bd0382131c3b88ff09837034c21591fd20b530660f087972371305e3cb8fa68f57179c3c38640882f0354214861b082d07e60fc87ab0a51303e048826c97f71da43b8874c97331e948454b978d421bf25c8c61b25792de60b58a62967b0794213922094c707840cc49079186216481d451b807a4b5a281ccd325c230f221ec65d058d0f36286850f165229942698b2e877b0f340e281cd0a06241c22f851b077a2e5c66f846703462ebc675818d0b4e335c537843d19910ef6483845f167a0ef42338ce0877b0f344838475175e04642338baf0a320f34483851b167a14440e281cd1732068c531818b19420b845fd8037180204c467887e507da1ec46658cdb081a0ef259ec3cd0a362cf423a84cb0a2207140e68b790346298a5bcc4750a1a14442878b1f099e2c8259ec90708be318a28dc90708be0f341fc851b07de1df43b585110a26169c1fd864916f2336c6708ccb19e218ec206847516792de65bc877d0ed6169c32483bb0a22144c5c8847509622c4c9788cc496f314442878b7908ea2c7a5bcc77d0ed6169c324850d0a1e339466a863b0a2e2d1a28dc503120e0fe467583ef1992117c66f84b1079a0eec1f7851b19912d8e08c8b62920f241c5d74b5188ea4982483cc4d0abe00fc1d988671022241c96d82df137e04644768bf4937f157c8534907989a157c85381110dee227e08c8117190d1bde288850f0dbf19b4229465f807a400410a45038a06119462645038a06116463145038abe2ebc06cc03f0232302c1d9405b975e016c609855f01b1103e25891a7120d016e2078c1b00b630742308c1f079a07140e685a718324c0c60b83ef16f2068c0c6843d8efa1dac286851307da4b745334411881a12c458a440f80b6307422b8c130abe115c60980d9981e429a02dc05b182610445d7405b975e2c942af83cd16a20e7428c850d0a22140c28983b310ba219c43187b111221fbc466889f24ba307c60786f7183611d421f843d137e2c4c59083c10cbe1c2c06c805b025a41ec36f816b03c206ec3df88c9116e103c29046f78a22143c1d4905508ba1bda607c5110a1e046408b8c1b2562303a92ecb25079a157c1d988670fde21743d885190a1a1444287925d163e2c841e084cf001204b292ec3cd0abe1444287847518360ea482a90c5181d2c9601f8bae8def303c9468c22882312543b5850d0a2207140e687790a1e169c5928c1f0822305c1f78b79034606345318a6714ca125c26687b714da1a6437b4b25879a12543b585110ef2169c23386f725f22c9422d8475183510461e68b510a2207140e68c1f0822308c92e845f16f2068c60d818d08ea298a208c4950ed61de42d3867d0db21bdc208525d87de305c288850f07f2307c22f925d18354be661186d91839497623a84b1163d303601892b8879b14442898c51079a3032642cfff0a5d305615d823296cb063c39692d69637497410a47bd8f8a1f9a297c03d026114660e981c502ba426c5b292db0b0e4b9c65e87bd163604642c493070a5e04c43f587ed10c623ec60a92f908ca146260ac52f0a722d6a58dcc15007a2c6a60ac5890b0e) (ReplayFast.packedGroup 6 0x20baa20c5b50b7241221dec3bd18e14c060fa9300a87f16f4a1ec7a10ca14b0e2b6813582324992097c135000a04ba7a3c79325852d3e08c81171e8d2d1e0c681911b8529f61b1906494b30cfc53e4a4f949e296253bcb47169e134453b4ea59af609d4752451b8ad6146aa1dc55f25ad48460f39210a1fb097487e46378ba618da736c56d1cd950662ed9418a70b1b0c9c24b0b8f1a2c2a9b3c6c526cd45463119150a60f174c98353638d8a4d8a7d3c7191f4d4c5e38d931689e31c54278535f8d864d7a99dc6cb26753f661d28fd8a8730b8c3a482e8a86f2cc459584cf14d13ed679986dd0dc23d027d9cfb3286a3ed413a8d7c999701946655369899e2c02456c8ad10c143f60c093e4a1eb15a401f90fc9c1338246c54eaf8f2643d432048f391e64ff231bc59d0c6d3826704827d1a9538d69b48aaa9ac738d413b8d629c6b353c13e8e0c9b1738d46c582751d5d50d67d982771f6950ce4799114a7f3079c0f08a5691e723cc9fc4cd98116336287ed0fd0765423602e908c9bfb015402b8dfca86309dc748542f8ad63d0a736c5650abe39b2a16c5610ace15b47bb542b8f624bf2a14c55f218940fe81f856b0ada3c12a13c63b1a5d509613b8dbc9d433a8413b8f34a847196c3434d1b9a5e343c13b8d1aa8433c9413b8e9ca83f1a9434990aea80f0cf4a034e9b8b8a3a6a03dc90d006a01eaa0ec03f20b949fe042827524fd342601e8d08a837159c10a54198aca058aa0bce1b050635caa07d2b105d13a9e753940ea82b388c75282771e7d504e74b82771c293a6670b82771d313ea6a048a5715360d045714ea79f523a9c1398e24a8233a5413e8ef09f5709e47d58ea6a81f3a5477882771c2514760f0851ca81b210c90c540b966e0c3c56f5409a8120d1c19e8a94a81328d419d8a4ca80f05a45e8540583be0e32a01c205043600b2423c847105a4652a00c24b23294ffe26789c2a7fb1e541c853fb9af61b6c6bf53f98f2a1902799ced71e661b6c79b50f98f2643e29fbc1e70f2e148c81e8826a7eb1a6c37c53f387ba10729c6c7950c7e4b564799114a5a34de496a4af7a6f2054c99d936725a129ee859938d211d293e53d833f0696293a53dcaf7067a29ea8bcc12708d9095e12b835f05392bee383816b09a212e2425d169109645e2529cafb067e0d2c5294afb94fe0cf457d53f186ae0b629b7d35f09424dba04fc1c7039e027c7e04ae58efe1df42e9826f15ca02540ec53ef82f6448a9f6c42715f94fae10c93e986e20a8a9f3c209040a0a6a509c05d044927de4fa89f7068a284a7ddcfbb22f127d619f834b13e94f961ab8334a7c7079c291460f8c1e155a99bc247047e01f411950a1a66e14825f8c771214218245f890aea7c30d8c86153af85964ebc199438d8d620c3c1c64bf186e22fc29efc1bd0a554f1e32293c6a7bb171c61842cf859e19ea9edc5b90c0a193228ec1690a394f4e10c8b0d86de0a8a572c09927a5296652c8ae5068a2c329ecc33f14994f5e071841c96171e3c3c88b0a871b1e441c6502b80ae00cc81553d5888e123a0a7c14f0a9d4f4e2e9826ea7a315c49ba4b0f8ae64dd2573c59b0789296e5878a5b068a2b9a850c3710d2642829d6c66f27594f3e1048205053d27064e989c9092e27029e6c219048d4f2e3c88795166d2b0e24b8ac28213030408453c9892e2bfa9e3c56f26e94f163b887770aa619ec226802ca76f1dfc3b8877d0ed24eda9e1c08f011a07629e0c04b01954efe03483c8a77b174c13553bb813207629dcc4a902bd4ede2d08232a76b2cdc24b8b22a7670b6c19b509983d242640d2807f00fa05d40bb802d200b081410582e283e3125c09f9004821b02040f8915502194ec616592ab275f071c18453ada39611b29d5c1c9066d4ea6104820b136224144c953a789ce13029d2d37913014e1e0df93869f773eec92753a3826e0c329cec18527394016267816b20094d2e0df8308a45f134c9a5922ea743174c134539f803603a48b0539d89ce41029cdc0490ca54e663b887690e9e0ff43a8531786b20b4c98b4fa789d63e9a8fac209040e082c8fa539792da25ac2ab539583ea438a9b5c6270c521ddc9af814909424dac24890af003e0f229c9c3fb0c994e46103820504794e3e0f284270a454c26198930906654e360c0826aa7171a44990c7710ed24c829c4c0bf09fe4a340d15387839e042a990c60726414e16222848ea707181c3a6538188920f74260537f8b9618529bec17906b20b2c199537b89fe069a9bcc20704160c1a9bbc5d3197d4dd62c985be987b18c461e53738ed21ddc34684ab0df54d7e250935ea6e30b4c199536fa6d6155a7d3c4491f4d4db60bc92aaa6cb1da43bb9364a6d70ea41d2848aa397082c1d486790aad23fe8e5822711fd4da65548425154525de4ba89770aad4d9e1678308a6cb1a3c37c5363859e45229b0c70f02e612e298ac209040e4c529afc44520e54d2607781d88a3b4d2428e535d812a09aa9adc21f047d44ae08c865e89e313c48955359908607da9abc32504d14d563f08848a6a71e3c2915351859640329a7c1530619465e1b29196a69b04fc23e534ba096147a9a4d04b14c54d1e032841ca68b138429253438eee1da437c50bb89a60d2c85d534189e61492882c1a7146943fe0f0834121fd229e3cb9105114d14a63c9852289eb)) (q (ReplayFast.packedGroup 6 0x6e61d385770371000e26c800311de4d1426c800311de2c7c3b384df23f206fc2934b1f8a16142458988ef183e000a486c17f005923be2858505162e000c4778443111523be00183dd0006139c3b044c9839210642644003887a14242838003163d22ce0fa9244800723bc26c8003091e06fc45948ef89b21d9c9a0488d8f3a13e42924003887a136400188ef09e6149429387670ed206fc1d4850b0a0e142458f8b15138611142488ff107862232477c4d9038222ce2798526911b0f7c2ab4493883610743bb81cf0925222e28485051641222620d841d0ee247323b0c4c109861dc48eb475b830a453226cc75b0a0e1414594875b0a16141458b84d90ec222247f8841b0392120427384c2911313643b0877108864e9a3b0c5090a0a2c843adc4f3094610b426c8c1d094606ca38cc7190e3a155a335c6291fe11366284850b09b20f7458984d907ba1274a5144fb8f364e0a26cc42d094610f226ac507165112669ba85bf0b2e108221ec5070a0a2ca221dc5950d86155a217c11124c9085e02480ca8373173c2ab40a5912e23ea001c003014a15cc2bc82170c9a18ec0dc42178af231d20dcc50b0a0e141458c8b31183e2caa052c00318f602942c0857317fe2e6c2bc8cf30ab2141c28281b9030e085c677872909b222cc408900e842f141c28284ef09f62ca20dccb9b007233cc14181b907d641e466641b99736142c2838cef080a06e453083dd14c906e60c68bc6814b000c2c0857317fe15e4679855918f6142c283850500960fe41f78cef199a1ca41ea887b10ee21a4457888b11b613642178fe7030e03c413882770ca630da001cc4b18f6156405280030372085c1d6885d087a224421d443d90ba217c3d8888b252a10f46718cc119da120421683ff07ba06ca21ec50b0a0a52920dcd15f037110b62838509163d06e62bd8bd68367142c2848b128007029463d85590a1614140d980030076085c87483b310be222c216863b087a15ec5f9845517ed000e63d8559000610ec44a88630759000e63d80a5036606e41fe8c7b014a06cc0dc85590a16141410b8003076a217c445842d0c7610f6671845519d9085e28485050db20eb496084988007142c2828003085a18ec5e440038ab2142c2838889111621a442f83b300060f5c10b41b98a1614145ba857b173a18ec216888b10be0ed45b841b3814a169c106858303660ff45c141b38ab201041d9885d10d206cc1f88c548367142c28394a6814b31ec0528c6f0ade15d40dc885d10ce06cc4348811087a2dbc5ac83d516d20fcc5aa91ab16ad10f642f888b10ba21a4285850518ea0f5421780f722be2dd41f98be8842f0fcc5dd41b98ab224345b78b59008241620d9c863115e31d4a548c68814b31ec6378575014a2f5a0d7c11705e210f2052c0a50cd622340208bb510ce204410b8863115e1fbc0398507036606bc0dc85050eb603ec3ed87f50ec2179c5d684d5033204ba3b0cbb510ce20444778bac8eb746ac5d640a580e61d842858507035e06e43ad8c030cd62ed4446885d10ce21a43f78811191215bc5e488ef04e218fc47887e101f6246c052827504fe23041eb8c39194a322c8128cce9913300c5da885d10ce20443f7886900e62f1c3b0850b0a0e06bc0dc875b11de09c431f88f10fc203ec48d8275014a09fc4608c3707ae328c6448325210e3332601cc0319e615ec5ff50e9876643a421dc5070a12196c21d4c038ade15d460154a98a0e1414a5454ad812600b2a55c091005952a639484d4911f02340498ff087ab142c28385c507a901de03b87cb111d4a5628585092529529e04383d6a94b18ec21654a38a0a142c58b54a18f4e1492335c50b0a0a2ed4335842e911b142c282888c8113206c044825302da1eba333c667058d527e1469208a35f17141ed447f8a5246bc23f549d89a60d2c662549b8f261482453c1e7114d52669d092a91fe11ade2fc86b6a92301bca48549783ea149aa4ac3730ea5524e3d386290a560704210406b80d608caa48c5a30791497e2b5925e8ceb19d43388780911b2ed4335842c90c33fac2cb93bf00de3fd2219c4330cd7223443046698cd619a43c0548f83ba0d340548198a7031c649c0548d86923ee28efc1dd23bd522e0f1833b1f7148d62559234a1d7037c87554898ade16fa35dc6bd0d76155a307c21905d917f62fe860ea90f186c2148640a467078c919548583ea0572919d2330205520e31494818f4e1942a3fc79303ca10ac291547d82920572a3dc4a902b951e62e783e8a8ef167c3c05475a0f616faa39c599047951c683881a2a8df3b6476e87291dbd2b9e8e382bd0c6a2b9aa36ccdf02b951ae929802d217a018c15e5469840e0afaa33c1e3286551960f18fb8a8c70dbc0d3527d8a160dfc311927d055d51864b6897f132e447c4ed545fa4660402926c07d0aa7154c926545d83c644c407d524d8aaa4934016545b80d2106aa2cc4a919e1515e11e85990b7d22b62cb85be89bb22b426e4cf189f633c2a2ad1310209514e4b5896d005951462a493be8dbf11c436f8468a89f1c240d5544d8a7e151c30a4069879601a47f8544b83ba0d340549334a893173430a54478d4e511627e87529f5b3eb477352138ee21d9432741ab8676092c3ca861d03560ab40d681b1242506ae415904d108a213c19181ab2229510e8ca919d110a) (ReplayFast.packedGroup 6 0x1dc43a849ab843e0aba4cbc37902d62f7a360c6c1061526163c4851e92e7034c89e948e92b700d44ad496d8c264faa483c42b0c811d6e1b387508753241c9f143a39262109c21589bd0eb6274200cc01907460ea43539352929b086414d4801912223d4a1143a59d26384413b8edc817b0794601402b9d26384413a8d68804f079486e401987460ea400c84a91cd900664e489db017a0e9c00c82710432274c0138801213e0c3c19f89850042265a013c4cb09a625cc4a6402186ae0b2c171401980560084013801928a60d241d3909f0996133426989c523da253205ec9db139226ac0f983931356494405e8365069e0d8c1d2894d13a2452c4b643a593a224c41d29460a3cf0d648f350b5868a42d20f6c349213d05e60bc81ec92e747b4266897320cb0324a3143a7875212541d39064938316f412143a7a45e13cc4e0849526350e961d283a7084a4f5c4de54a99c22456c76654a58f2a190aa43c1e9034250d60e3815ca6370e8c1d486a108d948be24a922ea49f1c1c3c58734a45f0e941d49454a41b48348c4511181522f42750cea11c3d0c1e360830690eb21d4657431186fa0de4188480383fa159c2e28803042541961d1846899132e644d545ed8066159c2f6821294271e24917496185960c1c182876f1911256e98d807892af1dbc3b286fa92a3163c5094947843208f24a0c5db286923ae35387528eb70e941d393d2817b1d6c05e89aa8f57032c7d9475b93560e544d5875b290e24c4265940d294a25444b081f32222256c214861b0f564a544a047ab8f0e1eac47888eb117e233c82d895720ca0ce41a7924f128d529609289aa8eb726aca4394a50eb5529e0508cf28eb74a544b68399126250344e489bd03ba276c1a680a90996109c8b488b90fea33cc5bc83a70752265c3ad89c4a94b0e544d547f78fee2de2927c5e7249d528e0de8396a90f26ac0929486a9373ecca2954999f8e45eaa43c9ab290e009c00c92950195521e1d383a30801065e0cb9168a8f31ebca34c7c300f151560a4848ca85b0d14927540d8c6a0e941d380ed08454f5612593baa7a718a420d51ed82f647b29ddd17b22ae46523aac0ed0ea94e9e0f481a482eb05d40d241ed83da0d940d2532fa65e0bb29b8c4ff03454d4e27e846e8d3f1a7c37e50cd86ba43329a7c59f0d964a429a4c4a120e544ce26981e122654d1604d83e8999718a466542a1853e0b8415053418b9617343c04af9a7864d2252dc6110bfe155a52cd07d0aae174415d4a5194b62964528834b15f1296619e8a589cdb13cc2344e3d8d7e4f5271dc7770ed21bfa34bd42d1cda38f42ad8e3a8d171a2c34b8556a10b0da4842533587be3fc2960c20900ca0e9402194aaa56b1afc2474fd18ba23f42874c54d21d14a561b1923ca4f7157c2c485b0837319b40dc52738546024414e5245851632fa907c03f022e4b2a8fcc7670eee19428ecc1130a5d3f4697d8269012a0af2100ccd91fa208028ebc5d105261852869c03f21a547360f991b0a35b038415e51ab82921afc252848e99db05ac676519f83c2133c29051658ba20a4c607516383ca4d4a867c79b219d4536254949691a319744684fab86723eac8414915922a389413f8d7ca2731b2c9a7481f903e329a889cf431afe09f475450e984b63fda21cc58924f50e8602b83a10f621ebc21c9266a18f15242a185bea11b1fb4097507983c60d1c0549454a07b444c07f5025867a445a679c169068a0662677c4d1266933b60f084cf293646b425c4ce384ce039ca4c4ccf900e403a5c5cb8b17cd333642b88850852186c06a916501aa10a442b88550fc2239c0809487014233062ed8404994b14448cf4ca381924f4a645c7a70c16193a0d6c57b048d05fe32d811924e504160bf844b098503fe07f81ad02091cc633f85e30e6132260e3833298f71e2c0b584d117a131d619e911702d2483a637c82510551e963d290c283e31e3c0f84c698f52430a62ac71b26e1312e1338095277530e634d86fc986f187460ec79328fe10ac95a4c038f2651fc21591a097ff07748b14bd78ace2f5a333c11d0ccd2fde2db85bb0aad2fce200947908112fa6a06884e97af00e45e4c28320f12f1e2a385410b7d2eee1049468975b0b341824b9da34a06825cdc1ff00aa49025c1c5670bda403a5bac5fd0e9d2d1e5a38d37031e35aa1d6c3ad218e2d6a468c58905e216cc4688fcf021e089400482c696e7075c28681c50a26042c92a4b7182621ef403c4b6f83fe42325b4c5110a2624325acc40d162711d45894b1b8ad62c6ca114b578cb61102590c17f02512c7e5b982128d3b51fc81e93fc8d1b1a743468556885b42bc3284003885a2c7c251800283670b748064003800606ca486c5970789149e29381bd08be243258fc0030a16141c58a842d03ea10b42708526921b13143b2852489db13b48f1488b8306243226ac0432959132617082df066510f689c8734885b528c001c4d5087a10b43b4876507ba106c7f884c909120704001815c887b10f44454003885a1354001846323b510f660f842d887a10b43b0c4a302925212264c41b09923fc226ac76109ce13523b0cb1f087913562828761163e13523b0cb2107ba110c3b04b5587ba4762590c88b163f13cc58f849d0a492c7e60f842c92230f741ff48ef83aa108226fc91110b23ee226cc5972521)))) (q (q (q (ReplayFast.packedGroup 6 0x45123adc79f0d4e1d6aa71d1a50345538604e85d704d5436e0f590daa9bf07a484e81a097fb03ac01645fd86b617f412f8bfd0aad5376275817b274d437e21581e521bd51de0008009026142e608c8440912f225c4714bd1a00a0ce44a589a721722f424c2c707099a231c45b898490e321c44a84a598b32081ca6e459b8b3651da00cc01914b11a2e00c868a94b7006452d45fd803217f28f7c01923dd43a600c90e897ef00645fb468d80321a3226ac01909a92dd600c8b748e33006438c443b803210ea445c01911152e7600c8b9c885b0064216546b803251aa8d2c0192349510600c94408d77006435d51538032454a35bc0190d6d507e00c941e813f006404f52d180324b4257bc01915ed500e00c940297e300645f8414f8032053a916c0192459426600c9098987b006461e4ceb803233aa66dc01919b5473e00c91cea4930064924454f8032153a83ec01920f9415e00c9056a1a3006486850bf803242fa857c019215d3fde00c8ff69c7f006471f5049803241227e1c0191f853f0600c8fc082a300640a8402d803200b22abc0190aad537600c8ffb0baa1a32a6dc7290a61536680290b306ea2512a6bd00506c624b2a6ac36712f5534e80294d306e23d144c854d39e8a2592a68c4f32299533e20084570981382610282091c1153362628bf2a9971dc432854c98636269c4e3921113854eb62a193ac9427078450954ad8f1652b2a52c61d294931ee1a58c7aa0a71c54829469d83ce1a7271ec49f1c79531e2b092f0975b078c9fe414b82962eb29c0c4e7270131760018c5c9867000c61950bd80320a9418d90bca143079485053c58aaa4f129d6c549275949fe01c927ea98b092c1ac899ca98708141049421a842386aa30d4611d3953063038fb2a97f15942f551d382e6474aa5ec2050412381a071c0e31fe1357e6af82731a8d24c63c98930a973078c9c654b78416081c09b8304a9671e742538524a95f209c827d04f055d47d64c981691291241e282831b06fe082c1038797104e215c42781bb23ea231a414c61d0f26418c4148906a957092c4ca54a39292134c4d9540d936624b421389aca7ff503426993fea81b254c2668954a7ff13444f253e78e061c1c38493a8a747213c826885706fe034c0f1891326db0bf40dd43218f1651948c18924849f0c841278322a3fb21e466c51f58d564e8a8dbd1fd0a410c1e1058207060d45fe0df8396849f093c330506b814250327a2c20b040e42b2758c7930c3641ac8bd47ab84e208140128209002e1eaa4c3c479126925f603985a70485229e06493ce863725f4a51831b262a52bc8bf8427296e24ea18dd4a312fa261c105820704124c549299023056e1ddc30b87690ee224ec06681c9038247d419b904512561e4c1028209125a079c18d892706763a7470d827728650c6e49681e7125624a428291b706360dc449e88a706de2492453c70903ce0df4282816922d2134c45b88a710861efc179832086370df4105820704123d14758831b1d1146de19c93ff2965333630a8fb2930f25f44c389a724a6082410382b7177707048db4987a9460794078850512fa52ac10382090f2e2eec9b693e72962209c6669253056e1ddc30b80cd23ea52e44c353e7a7ce2eeaa5dc20b040e04dc17c830512c94f9e10582091d7a0c6474e536da96e27325ddc97d29462eec10582070412494c81182b70ee24eac4cf517fa956081c104902313c12eee3cb81e52956082c5dd9107104e33344cc873b13ba133c266894f26da278a666c4cb19992eeea55820504120ce45dd89992976259c9f3829d0142176c8bf54bb840a0824a5d917f04f60a0470654bb840a082413c827f1c19528ea51897d2956277ca5b89eb0c36142c105820704124c5492982b7127252bc3bb87690ee203340e481c123ea0cdc4c6899d297241144d954b986fa082c10382090f2a078c75e8e9d1cfa0c6e18d831d863a0be417d907ea96f081c1049022a96b1aac18654afa94625f4a5594b5295e24e2a5ad4a312fa52ac215842913bd52ce496892b067a2492a58ccc5220e52be2128932a4c3082c10492609777082c104832f066207243b88bbaa95b0cfca3254ab81da18d45dd53978aaa15142a8854b272d528e4be9253040e082415b81c10ed2438aa30cd7304ea386aa06c5db279d42ce105820906be42ca9ffc0c927cd44061b89100a7eb02849e75101840a0824309829c8e77061488044f7841608241ad90b283df07bc27b81a28e731cec3ab8738a1ef092c30e90f70c7d4f8e3b78767069e528c19953d78902471a637c333065e175465f46f1a0c631bc14446eb8dd61bc43c0531b966a299c2688b28a45f4d3c804518b8ada157c711513d9e3a3c9c6e5890f1c3542e69ff89c696df163c5b74b47968e42e26c7cd8f1ece06346ee4a1b83c2077c0ee8a1aa203082c1048721066d32260ef81dd125927262698736937b073c0ae497f8f2a4402498c1e5075310ac8c543a7a27a1ddca1f43a38f2e0ea200cc3a3003202048f643a3803212ac1d18c8900310e8e0af807300320e8c98089c8874724c40f183a707461e5c2918e6d117a26f47e2940d116a25fa8f6c4ab02bd44f63d085bd0df126ae30e89aaa1bb1e649fa4e6d81aa109c86e938e980702a45efc24b1abd276e2c7811916dd274e45a91571225274641e8808938b) (ReplayFast.packedGroup 6 0x24ec4e6816f09e2211c3fb835106ae26721a8d00506a221cc1b1900506ae264a439d00506720c6c3cb9107104e451c26584d3099e215c050888510e626644d1899b233a1e6c304871520a60f3c203845f098121ce39d90b313d10d468028339128a536439d835112be25249ff91068fef211c278816f139a24ec439898712960794802833906361fdc48380a9230a3f1445e885522d2209c4dc89930e2e4ea23fbd0050672133c3fb910712d1261e18d80d3200a0ce44ba899d12aa26cc054873b03ba53948c289e50f061e2c3c887db02d627bc4f687f50e2e066430384cb0d321d32439c84709e205bc49d9005063621cc4ba899d12aa02a439d835503ba46144f289ef0fb605ac9ff891f8fea523a439c02502de005c065884709e2401419c820504120794439893f128a1cec1aa895312be2504912487383ca401418d8873120e02a48c28fc5117a45a448f83671345247e802873b06aa27a2483c9670e7625c2439d0050fee0d3c4b347f783ca401419c831b01521fdc8c2484789e205bc49d9005124a24e4495873b126e133c1a790050672441c49647d786ae4012278c16f1276401419c831b06fe13c44238925126624e40f081690a46142c06f892d27ee209c88388570996134c2678885037624f449b919d22a211ec38a83cf0fad211e278900506c6211c278827102de2734483891f0c1621ca48fc1fb129224848c389b8920f440427848738636401419c879727ea451a423c93b138d1f061b190048a470e24a6b44f1804a05bc00b80cb12760c6c29187c10b1613c44ba89550496211c0fb44f1863607ec278824b127e247c8c344f18636212c8ca84f1105d148e0b7893b200a0ce418d8925126624e449381e102d2092ca219195079e20bc41588bf110a4a8c422915122d61d5c381870f0a42148c49b84cb08f61f5e260844312691f060b7893b06361f044ef897512aa092c0ee80a9232a455c8c247c18636034c012816f002e032c80283390f821f5c4a789ad12de1e5ca7247d7a00a0ce418d87d7127e25a43cb8827220e451c42b884f099e029c3f08885209a26dc45a47d7a00a0ce418d824b27764654054904d145e25223e0d00506360d9c2c5895f131e25ea2c5c31b0412253c601896e82df40141b2816e89e30c6c31187090f12079428280d306fe22fc3f08885167a4e3c8bd9051233a4544017805709e2162c23c88cb106226da2c5d02d0782162c93e44f1873e021c8028339063607ec439886d0fae003c43c80b302da4a3c423916a82df273449d900506720c6c0b78933127224b428586230f2e4fdc413910710ae213c2658885233a45441e78361127a133449b817b0e76130c4958443130e0dea1b0d00506360d841ba84f11256249c908893682df401418d87c1135e05bc4f789df06c20dd44ce89750496510c8ca83cf105613c4422921913c905be18d9005067208141048797228e02840b789e306ea53044b7416f8636401419c8797228e209c42b87e1116a00bc427904d110a441c9fb8623233a45448ca90eb010e05bc25989b682df015c1cf90050672209c42c879703ca141418d80d306fe07ec4658479205a21cc436800f10f24a3c0b7890713074e8c4c149afa00a0ce418d89ad13720d841ba899312d2092ca219195079e20ac2788845242e26c23e0c9af138e269c3c4900506720c6c4139107228e215c42784cd0142221482687c113ba27860bd926e8f830c6c8ce9151232a43ac947887f0f8225424d7d00506720c6c1bf89af1366277c3c5850b0c46451ca328857109e21443f08885209a233c45a919d232a01cc4f0899d06ba498439d89750e06279413e88c723e612d49d149e1840a081c1bd86b1138227b24d7c31b200a0ce43c489af104e441c8a38857109e13343f08885209a22d401789bb136f46748a89195251e4acc43f49af83ca401419c831b135a26bc4c9835d0e7625a44d89221244a22dc45e904d1f8a465413e917a935f27844d789b693c30c6c31193e70f1214141bf90050d62232c1b78831280225a24d7c20b040a1a84174430786360dfc105820722720c1c4d789b7092e1abc8489162931f02a49ea493ba9d64f744f094ed13e224ec4ac81dd0636401419c904313ce1cec4cf870902d2263c4da836312f202a48b593552309263e49d895903ba0c6c311850b200a0ce41bf820b040e1e2c1908857109e4a8c46381370d564e8c186898ea08724ec4ac81dd0636034c802833902d61c1c2689043136a1e2c63d917129ca02842ed93cf12f1410e802833906360d8c1a78979133e02a48b59043109153b69ee893b29d625640ee89e1200a0c6c8808979015246143ec904d232a092c1ad899ea7bb44bca7581a929da53bc9ee8926a9df2494644892d127a401419c8205004a082400b827101960ddc39d89370e0e13446b1917092cb40141bb873b0636034c1bf85450aa225c449f897b12de25a4283870702d607748c186230f16265c4278137118e1aac9d192d112c953b6a7581a9004a005c9ee80cb200a0ddc39d831b01a6082c10282070412317473e8e9d1d7a386c6b9827512e224fc4bd8969297607744cb53dd840a0824138860b1d3a386c9ee8f24a9d745cc4e654e9a23e24aaa73d11f1339436e8028339063624b44d891d313253326277817b21b501b60368cc8a8971344a2554e58152)) (q (ReplayFast.packedGroup 6 0xc8c06981890002519c92b8827295e215c42788550fc2413447388b520c6529401780550b8e09f4044418983ca034c3c9861d110e22048c988310fc623a483182af0206040492c864300aa00bc2e380898ab617c496488e2800305bc120832306a607e40f2831b0f26141430e9103082e06241b680011d5e43e425984b506d5000618d83a907a20f4c1cf80d303f6000482d90df18362e4445b802f00ae156c2c388a10be2407c46d870b01120e8425c400186360ea40f284cf096612d4000917b06c23f1445e852880030e7c0f2831b01a61e4c282861d200a0ce41bf8001186e14a4736855b116e00bc02b904d1086231c40f824f055d00061dd87930a0a0c6c30e837f0416081c24a80010c863fb447888e90d5611e4951904d026e0bf415740018ab6161c7f388db11c623743d887d50f6649c42d98001092e0f021d4c3d303ca034c3c9861d20c64eec417904d117e1f84474919f02064964321802f0ab623921b6c1f9064607940b787930a0a0c6c1028209017a468429084b3096a0d840508d6306d712541dd831b0c3a0dfc1058207257619048d188f10d5611e4951813705fb0bf4186849113110d860f2831b01a61e4c282861d06fe45ec3fe87d908f6413446382af05fa21c20c4c32302de09041a9910303f2079418d87930c3a062441788f120c64964321855b06c24a3c1b4887b234222bc26d852086c30c6c069861d105e0abc20b805d20c6440c045879311e24964321855b073e0d841b4cb8f10fa4a3a1b0c187063618743c988f10c86156c2e3882f055e14141bf820b040a00940fd801704e209f413b80cb231e3524332866111910d4e802831b13c626b41b5836d06aa25bc4a78bff133106260f2831b01a640143f081010312278c4d6836b06da25bc054894e8313079406987e10202040c3c988bf0a4251fc282837f2206105c043835308f606ec0c484db115621a48d7928f10510d4e069861d06a623a48269063055e4a3c7f1902c86a7187492c8643235e3f8c93343238482401449e832306ce24b2191c241127a24cc0fc831b02de187480283392962209c0f3943310ae213c42a8885209a239c8ce9195294a0f3c2ad8361124a13c4267892b251e092c4348fd4848305bc0fc87930a0a0c6c30e900506720dfc1208933064652c49fb882703ce50cc2668727092a215c4278937118e22143559151077611e4911893486470c6c4968323124a45a445e88e71fa6535c493424183f207940b7879306360d4c12083a901a6187432088f10fc2040c01788e9209a22140508eaf09a6401419c92250e4a18e410285450aa2082428586151f660da418d450b83ca1e4c18d82410752034c30e864111e21f84081802f11d241344428eaf09a6401419c922504e20da64db83688483142c18d84d301a6437c039861d257a169c10282070481142e2f3831b0c3a034c3c983690a16447418d80d303ca081410385a70a46221c3f1810300e60902291c31b01a61874285882f055e418c2ee85e30bce1e4c282837f03f6440c20b839f011601742c6852322f6306c3ec84cd0e4e231c8c786b50d6621c22c6c31b105e418c881808b073e034c30e82af0b1217742f187930a0a0dfc0fd90df099a1c9c947918f119221dc35688d28a472124802833906360dfc0fd802f103e49c438487cd11920224127450b8bba179c0f288bf0fc222149108103020200bc88180871ff90da6802894f135a0da44b743518bc6179c30e81e501a61e4c282837f10ae213c45f87e1209a51fc29081030202418c1578727005e02142c48351118d0d4e18d816f0c3a07e406987930a0a401419c837f293a519c92b94b127ee209ca5785e70bc61c9c42b884f10aa231c3f0904d11ce163445a9063294a00bc04283518da21f3a0fcc3530a160c6c1a880d302de07e430e90050672148c4a4895f28ce495c2ed85e701424f3c49f4523a00a0dbc1a9850b06360d44069816f0c72401419c82050a8a15441048615272e3ecc0509257134d0d4e28581f902de148c802831b13de25541b4835329ce25d2291c50b02de07e4a2c900506c618e41028545004a154410480170196333449f450b83f24014285836d1295142e1a881f912961c9418d80d302de187480283390052007c10280250412005c1ba89af28ce495c2ed80a129350d460fc892528b224e2191d00506360da41a994e9124d07e618d816f0c3a0d443fb8933127224ac0fc8927064624f43c3852302d20c6c06f850b200a0ce41058207191224b47dc8857109e4a8c826837b026e0abc35582fd061a24a2191d101124d07e60b4831b0c3a401419c911f049624f4a2191950f3a0f3c415904d108a213c4748323204a1d5c381870f125a190449b85db09c613040fc84590e991fde0b783510fee077418d80d3108e04043ec904d20c60c6ca559396908f00a400f8025002e02a4a2947d78636034c30e900506721f5a3fbd00506c6269c802816f06720c6c069861d0faf519c835925686a30d443eb90b313ad1f5e014801f004a005ca29816f06a213c418d80d3200a0ce4054925709ee0d3c4dc44f1830e401419c831b040a00941048017127a0d7c1aa80cb124e24b44a0913e86a31cec0b7900509e20d5c1a844f1863605bc30e80d323c21f5c9cb43518f0e401419c831b126e249c38384d10bce41847e9416fa00a) (ReplayFast.packedGroup 6 0x82c103861d0f2a445c42b884f209a210c4899063035227a428390370e1e06ec18e88c7026e52d44c841a9863618748028339183e27bc21581a9198907de802836306e226e20dbd00529aa25a2014c029125d016627783c08053000401481b700b218a43058ff91916229c9e787830142269c120831b01a6401419c8205040e3ee442b87e101f601cc11e4059836e00a413880010816401419c836f06ae01644da8959133e078c3c58fb902d21c2442b88510ff2233c0fb89e707ba307c4f584d314c6272405085db09ce10120fbc78b1f7221444678857109a1c242688c7b225245c480e901b10fa0bea02cd005005200040db835706de09c42058339063601644a28993222e527442b884f133a21348268c1f20c6266c48b912880b31e1c18d861d200a00a400081b706ae0dbc13880d308160ce41bf820b040e1c240fb81f903c6445442b884f10b24134489805912a6141c0b981bb118e0d8409b86ab061a250a02cc31b0c3a401419c81e3222a213c826891310b2215c384878701a605a402c8c5d06360dfc10582070376231c1b081370d560c344c5405982d2401419c911510a2233c427884310ae21343848787063618741bf850709a2265c89488c7203a01641cf824e83f31e1c18d80d3200a0ce41bf820b040a07ec1038921129247d44d881dd0a0e13440fc87f9109a06ec67990b52252439c08980a3014e0bec43f88371022003c10780590276199c6fd42fb99b232bc7dd41f98e121e1c18d861d06fe20bc42488c91226462435582fb274907de3c3831b0c3a4014000836f0672307c12081f7105e212442b9063122644544d9842b060d07de802800106de307c120831b0c3a034c19c88bf03f244540fb904e83f326cca51905a83ef4014000836f183e0904384878706361874069833906fe445442c81f712aa05a40fc800303760d84a5b898c83f3000460f832083ef215447387870c3a10aca4e925906a2190a0dbc7c100534014014836524a20004802831b03f20d3c0db878712f225644cf81dd015207dc8ea8cf2836f0c6c1a982fd183e0ea40db8959133e27ac05481f723aa43fa0dbd00506720c6c30e85e7205e06dc4ce43a98636034c2aa82050a8a1544103854b12f225dc30e92bd12fa437a1a9c31b01a6401419c837f0a0e1c1c1a98979127e259c30e81dd02d60f4481b83a9209a1efca5d89128753401419c820b040a0ea21e8d0050672082c10288430753242c1d4907486a70c6c1a9944b02d6179ca47899f26b21fca1a9d00506720c6c4ac91d312890bf680283390636279c4cd89710c3a179c0db41f9804a005c0658725000215142a884cb0fbe4ffc1ee840524a21852014c7250002401417e835303f200a41bb873b27fd00a680283590c52132c00f854b00520f740bd84c3238a106a1e0cff106d707240e081a283f30bf41a9800103f20dac27791db10661c0c4d38001200a0ce40f191710bb63fe21d4c67d05d10dae8028359005300a400f8025002e514ca64899483f30d4c4a590050e4a0ddc39d9397015207e44d989b10f1205ac5e841f981521cec0fc43538c72000420590050672009400b9173183e032c1a98969127e25c40f1878b1f7231ec268870710ae21448b8884d119e44a480e836a86a71e9c60f91730c520d4c4a489b102d61344a4787f3114244a41e78ff10382438a1a9d0050e4a0ddc19c820b040a08240f1878b1f722144467835312a60ea488883c102ca1c0c19b43c192821cda1d4c7a7003e152c1d4435383c6401419c87a7003e152c1a9916d0753132ca4990ef0a490d4e102820912810bf63928001200a0ce418d820b040a15142a882090c2a0d4c7d987ab298602840c383a9183e432c833878324c20f0430e85e705fa38947638dd52972045c2b0865e8783401419c831b136a279c4cf81e317d23ee21d4c1870636034c802820b040a08241d489b506b2078c4cf824b104636f47038e910bd232821d4d00506720c6c2f3842b298a1bc21a9c97912d2401419c81e3222a21544738205040e08fc2d38352874302a48ff41a98352519a183c5050636034c1bf900506de0d8c1ab894927ce264c8fa830723120c744c0436d8f76203ca0d436b995e21f480d4361a6da232a1a9c78706361874014801f004a005c31f85e728a50c8e30a87aa864327ac49c87d713650bf686d8968848307940ee895483530c6c42a88e7294a275c2698350831307a4a36416f83ca0402044c0d321bd00060008089139900060c49005035213dc1b8837313764e5c4ca89a7125e000421381e3200a0ce418d816f04961d5c3c89195105621148b5921902d2254c4aa895d09c652ca0d4c189125e000480281a906b20dbc12089e31372268c4bd842703c605bc4f78783219509064dd9173000224bc213940d12ea26740f1878b02dd06a64a589d7125e06244dd9005067206a439d83570482215c1908189134d09060ee900506721fe41208969136202a426891088483259405481f998f6270a0d4c92f00020c6c311842703ba000c80283390416081c1bb89a7132a271c3c5832102d2322c42b884f25461ddc1bd8137061a260a0c4c92f011200048028025002e0d941b1834f019606242c589988313109c4e381a9139905be80283390636092c9038fb8811300044978429137500068028339063605bc30e81f90482))) (q (q (ReplayFast.packedGroup 6 0x7f42328cf51796196c11d8c050ad6146ca11818d11ea2e7c44883ef16c6334205fc1fd017e11e4394840f07f608ec6024479817e07ec0fe846509e102fe20781fd07f60fbc05f865b0e522f2c6688119007a30ac5b140bf83fa0fbc0fd846516d2143428785131986337466984b1081a400459f80bf09a629ba207c725099607340e283d0849b21a4448840e83fb11e426581fd08de313484d824d007e4b6c2598c8f09c60ecc2b684f18476301a271c117181512ce96d856908f608ec8ae8bda849b4b6c11c8bb3179a2ec45d3856905e209345d1823b1749093642e8fcf12a107f60fe8b25189907f625981fd09222f820fec4b3176e07ec22c8cad023211e41ce81fd213614bc11c87e50fd6304c7e7880d00ba088ca0d924b0f5e0a941268cb104e2020c9048c2c896712cc8af84e289cb14bc16e889e89c707ec22c8bf5174a046496544b984ee2e3a0fbc52f025e04640fb44b597ea4b3c5d244b385c21a9c26581c5039a06941a9447996d211e45f284918476426a23dc11716a511e65b4915f1951105e178866687a7132c3b9876b27050f460d18352879b061c1a943c18f6e2cb21d4c1870ca50db623a902c86c317443a482910c290d4e286850f26360f3426784cd14d90d4601c925e864706342068a60864346bc0058b56863f15ac97541f997960e740fe876b0ee6132c3a6850f0ace0c7c22b8bcd174e2f0c394858f0cb62cbc5e184b1177a4b841f781f917510c7e3b5877309961d345e68729063e2f120fcc1f90b8e407a18fc50d166a145c5e0431d892e2c9a17cc65b0cba0be45fa430d8b8a171c5f592e117a50c1e288850f191a4ac4672421185020844406880b119a237c343853b1fc10bf66038c7109961df43b9876b0a1a143c28983fb17de1d343248c0524aa1ca431d80bf16950bee945926485f34b6c5ed42f387f61dac3b984cb05531d34286851318be31dc31d872916890a1e4ff89fb099a27f20b6c16d14d9093e9148a4e84834ac464c423181aa186c2f3906e83f707140e9815c83f307ec0fc92e11876301413e8bd283f34bb414181f883f72e7c5bb8b9504ee12c45bf41f997d612c45fa41f7831e327a0dbd2db190506a631582590462153a0c9d3db215e10b432785b50d6d05c63cd91b482db4f6452b41658d724d3206dd3e3275e0c243b2917e81af17dc301855680b317ec30686ba80530e043d48674804b046421f40178ad21ca43dc90588003401419c831b0052000449e836709ee0dcc1b8892d1256249449381df02d2005c424885721f645aa00bc001005224f427b892b0ff2009400b82c31e8a24a2012c001005224f48028371124e0c6c27b892b0496082c1048e90802f07ec0008029127a40141b8892706e62494104820504160ce448e8025002e032c1b3892d03be0c6c27b892b049605a402c80db01ae059405587bb106a205c3d78807040e05b40b892a5042a14cc16381931b160bc473a419380024014014893d06e2249c18d84f71256092c10487491d5105c60009005005224f41b88927063613dc495824b297905b610282070412176c1418df71c120bc454b822482cb35146b08193007a045ca1c87af1aca201ca0d405980024014014893d06e6249427b892b02d20d9c1b88927049e0c6c125892d03be0dfc10582070412016449481651ce2309c0fc416586360dfc103820902ca0bcc0dd4165840e082460482f1185101660009005005224f41b9892509ee24ac0b4836706e2249c127892d03be0c6c1bf820b040e44e41828935026e14240dd400183ee00a418d80d30002401419c8025002e01641b384f706e6032c0b68171127e251412581a928ca213c8268843055a48643ae895322d6059489341a9a00a0dcc3c8879712ba4c044aa417183ee4e5c01481f7200a01641b384f706e6009400b80cb02da05c40db81a910ad06de802833928ca209c3c8899d260226820d4c31b01a61f8448d8073272105c605481f7200a01641b98025002e032c18d820917bd05b60b6831b01a60dfc1058207041206dc8fa8949132602a4125824f16fa35846ad81bb05f204dc182898082db078c0ee894880b300a4802805903c607744dc836512bd01660fb802912f640142a2855100b2268c39d8359069e0c8c4f4895f12f602a44dc831b01a6401419c816d123601cc0b888570ff22de44f787a7272905c68028339040a081ca328791138227ca0b6c9e912be25ec05489b9200a0ce43ed8fc50fea21545bc946513de1e4498089f280b307dc014897b0636034c0009005049609040b4817102e605b44af89e906ca26e40d480590fb23f148268855055a1d64a4541a993720004802833913e206a488a4059a00a0d944dc831b0496248c069833903f618a427289ef104e213c428904d104a0aa402c882301f60a1c019805506d9016605083dd00b1090618d824b01a608241278c3306360dfc1058207037604dc120830513210906103820904820bce17982f91ce5093e18d824b200a0ce44178849055a1d748b54241a00a0ce418d837f0416081c104831f1ce221240fcc1bb05ea3aaa0fbc0290636034c000900506720dfc105836f06ae0dc40fb89a312be078c0b481f913e218a462e943f13e61e44a32885703760904127830f1d6d093e10382f305f239da120c27129a507e60b481e30636034c802833906fe) (ReplayFast.packedGroup 6 0x38022f1c5c502320e7c7018d531cca177604380370cb6158c5b744759c9e39347298dff1c8211d408c865b10de0db22d9cdb11b5e36d46d98b591b59168608c8c008b3739640c68d4e8b1b0f94261458b955a2a9424b8aa88aa3134c2668a648a9f06042a2c17d005914de226846a8a4707048aa4387870e05240f48fdf02b201fc8d245198bae08243b387770b2a1aec96640db85960d3c06d4513a126174420144f58f3a13d2288c4a12391143e85e82be8a1b00dc0c6900a8a1715747e545098aba2342282c8c120d246ea1aac71706aa1d4202dc09903b100a602d802880db016c036450380b62962278c05b0b35139602d86ea89c7016c57c44b580b64d02259c05b0bdd124602d8c4a8863016ca3a441780b64f0a208c05b0ce9103e02d866880d7016c03543d380b641ea1e8c05b23310f3602d8fd88243016c09043bd80b6466a030c05b00c10eae02d891886c3016c2d0435380b638fa191c05b1ff50c7e02d9034861b016c3c041d980b60762183c05b0ae2193ca3a41eb83d64e2217ec05b0cea4c7a17dc6bb0df501de206805700ee10c217cc05b040e1cf43a185fb0b42155a0fbc55d03ee1a12154c32505963052120c53707b1016e02d8bae83f714ec1ec405b80b6216c120405b83f6016c24882a880b707ec42e810f05f62f6484d805b18d608d463e8c451842117416f8c63082e3102154c8670fde0bec120803f00b631ac603845d096907ee84d82fd04760bf417d82a918a209042b4885d0736426c17c81fb180a0c3411c8bcf03fe0bca0fdc2fb0f6207ec84d805b18d60fc45f592fd04722f3a17ec85f0f660904638851921021b6c62241fd8cb6276a0fdc1fb04820eac02d8c6b19ae118c22a81fc85f7457c12042a9a5ce426a0fdc49503f5090602d8c6b189a0fdc3be876b0c9e016c6358c4d04820fe45b94241989a0aa466b824105f63352154cc4d00b6118463542418552313466e865b00b631ac1fc8b9321364b9c65d84751782046401b8241087d0bee02d845b18d50bce2c788048553016c635846303f5090608c8c2a83fb2f0466e8cd516d632aa0fbc8d311ed075e32e82f1261620645ad41d382322dc20e6cc550aad07162fb864e836f285c4fa8a2682172d844a840bf8aee0d8202dcbaf017e042c638805b0ac24bc4932880f02221fb437b84e503ed042e05f8c7100b61584265810b175e49a4237915d036d042e26581c5039a2ebc08581d3170e068c0c682a9192d074e64d80bf18e21df43b583fb0c920bca085c0bf175e31c402d8561298e49a4932880f101a04643f688cd025e061c0c6810b05f61b6c1fd86890e520c1a02dc1d3038a056402d81d3038a07e40eb8c4c80b702fc0fe8baf03ae31c42658241192211bc65a92db190619745ad88f5021e016a120c0bf0ef21dac37c8c710a1a143c1208c45063e0bf40c3810b0aba1b6c34484d109a62d22085c4cb0ee61dac5d083fb02150bf618f8c45048231f405f8baf18e2157436d8b5b025e1a2432d865d0fca1cb4394810f05fa0fec183431f988a090405f87790ed61be45d78c71099614340e281cd0a1e02840c681a3063e157436d8a7325ee29e218fccdd055314342898a6706a60f4c9154241a5ce2ebc47a88fb0f621fb418f82a9192609045c3823507de304464b92fd19290906288850f031a00dc09692e50232090463f431f91f61fb447a87b1175e1444287831f1742063401b812d25ca046464792b119d10c7e9738cc3046a0fbc6118cdd25fa334a154c8fb0fda23d408780bf0ed62ebc63884cb0efa1dcc097818d031e0bf41fd864905510bf605f8baf18e22e2416d8b8500b74c2c178823500b507f60eb80bf18e22f745f081fd180e0bf417c8b77175e06345ad8211a11a23ea0fec1d3038a07e6232815c83af2c9405f8c710abe0ecc43188cd03ae07f40fc83bc83fb2f7405f8c710ed614343bc850f0df2301c36d82f9165a2ccc2668fae83af02fc638855f0766219c3f783ab03ae132c5d781fd00b60ef423792e525b608d45af41fd817e2ebc638855f0766219c3f783ab0996084423792db21364b9c97281fd18fd084605f8baf18e2157c1d988670fde04bc0c782df25ca0b8464041fd90be1ecc42e8fcf0a3216cc36d8c8f19860bc44a841f997ba02fc638855f0766217c3d988670fde146494b85b317f21b6c60384590969075e0e281d300e6056205fc1d3038a05640fd81fd08ae07e405f823b17e9042e3a68352817f07e405f810b07a2075a0fcc1fb03fa115c2328b6903f2330c5dc8cbd007a02fc58d41f9847207e41918211017e0f340854211807a1de40e9830b03f607f422b846519d233942b58729042a0844407880d1016327c3f688cd11be1a1c18f84b90caa321c61a852f064a044416c432383f207ec0fe8457099607140e685130bb60fec1f6810b03462e54663832319a907e610681fb03fa08e422b8465178610440fc43cd87a207ec0fe84650ed61dcc26585db0e9a0f34669850307de171c8928ba0879b0f3428d43d183f607f4232876b0ee6132c2ed874d0a1e12c459741d783f607f4232876b0ee6132c08585db0e9a08ec0fe84cb038a07345f583ef07a1042e0fe840f07da315c62f84b103fa07141fd81d70a1a143c289810b200110460fe83ed16d2143c2898bb9178210445de447990022d8a207c0bf03f6)) (q (ReplayFast.packedGroup 6 0xfe413885730b4e011c127802d05b201441c1911904be0cac2ab83d30b0a1e0c368803d0ace084c403880f10163f3c43487ed11be20a480d839f07aa171440185f10e0a1bac58f822506fe187417b8fec8da31b4472c8e4b1caa38e4258818f14e9093e0608001019202ec1f783f904e215cc08282d1023e453424690d120320704924826f0b82151c2df86391862396471c824f1cad1bde138846b0dee3e5472c8f970a3212e237bc27105da0a3c79286f70cf2049c9f846ad80023f0c18586ad0e171d9c3bb864e8def3ab437b8e011c8639747058e290b1e0e742b187290ed516ce0d483ef07f22064138841308ca115c2d983699e4a0da437bcf27097300f42b382131016237c25c8eb525323aca25cc56709721ca479043699cb2392c72a8e0d1cba12c41b445dda6ea18e47878f252672386a2d9c1a908ca146614782ec895f050c0944351806e1fb43ea930c83fb119c22d84610fa600dc37b835108ea396c7008e431caa0e7c0fe4351921e3c720d4c81903de08e420985dd035212bc233845b08c209c43e98639263a515439b870b0dba14641a8890f0a762e0c7c645198b661c9c72a44af8352206420241a98bba20641518357279e0a7c2b980470a324aa40d486c1095d177640c82a306ae4f3c14f82390ae61f3c2ee83eb25be4aa494680e1057a410483e45dd90320a8c1ab82390ae6177435686c08bbb1f3c078881904e208e4209931d080a4e1c2338461091a1f4c3bc85b31cb6390c2ee8e548ef300f4107880f0fda1f543bc8829a59e3df23e7c81905460d5c11c85730d5a1b04414881905460d5c2b982390d5a1b0400084af90320a7c96f84af013a0a8c1ab92a904e2104c02387cf08ca1c2c3e9807d006e00b408881310fca1fac448880d16ae083c72a4829903209c489e84670809208e23084048f9f15cc023829f04b23f040ae81bd0382493492446c188be4a0417446ad828e1b022d0c6ad1e7638842d08f288d5b1ab40c68f191e221f3c70c481984e2104c1fd83f707da20643fe47bb838243422cdc3f707f6119422b87d30f76166c0c68f97121e3e2a3e9cd4f1b42243c6cd47bb806e1f4c98680b30fd6021c406820f0f751f4e3e987d50fd6203c099820f0232395240fcd9d1f223dfc72b8037031a021c943820e9033182c40bc0811003534492a46c18d820c2c2ca85be8ffb3c8478786ad1ae51fde6b88d731aee35d45ac8d6e8ee71dcc77547e38fee2a8a3edc775098d149e74c8f0a8a2f388475182771e75136e28b8a6683df1f6c209852707de0fac1f6823b0ae61f8c0f792df053e1ff20f7c4af07c63e9c664817b09b600040f785570b6a49523fec1a7067219f496f802b154e07ac5038359152a0ba41b2949505822a6c55790370f16078c61747f7884e2aa23f1ced91dba1f8c3948a3d146a4fac53647e39db206346b444db9c5a3d646c28f5b0f5e0634394880f1162136a3edc23b1da6149c11c8413263a3b3c7688e772856201c70887af8ad64bc20fec0870b8a158c0fe4527847608e498e85730f5e0fbc1f583ed1dbe119422f873b0a4e1f5c14f86950d4216fc31c94a112d6155c2e081c50ece122c2c58e3118623d7a3ebc20925be175c84992370d1a410495485bf03923fd23e7c1192021149e1f583ef07da117c39d8465263a16dc2ca848b0a4e4b7c14f914d0b163b5a293c04708ca117c2c985b50a96151c1f583ef07da1cec11c841307ca149c03e802d02221f3c92a91ad196e38d23e7cf591b0a38b47ad818d202102c60c6856701610bee25582fa8f5f3b4c20987af08ce0fdc1fc8e371ec236347ab803d0ace2f223d7d31d1d9e3b7c7688ed908ca117c76b87af1da91f0646f94da8f5f10343d7473b84e23ecc39d90868f770fb472547b991c217aa3dbc40d14391ebe5ac8517248e2c5a3d5c5bd0f034c0492a4779807232ca209c0810825190670b8df90b1e1902209c4131b950bee34682fa88271de428a92550f0211942308dd71ba2104c3cd86470d661ca46ea4413a63a1e046e382391b76017422b8dcd08c2374411d8da908ca375c28a92550b6a00042b981c50aae104c3278dd527161ca4359441397560fec1f686451a6e37241e880870072104c6df47818ae608e4000851524aa16d43be92510b7a480c98e87ab038a155c9af87808f571d9c8f887819b9e370424b93c9061e2b6a3bcd4d124aa494498e94d11b8249542de823904762c0c6dd8dc70ef236a23bed0090ece1b140e285568ef32c5c599840d061e37244a883ef07da3f3c69b8ccf1ba91dce7728ee916b23b8a0e2c62503891dae32e901e8eb309c48b0826728c20feca1042a18c160a8420292a90e7748dc96f45b388ea16ca39bcde71f1236747c985a11cad1c9e72d85b30bba390a385cdef0def368472e8f990b423e3a378ca1515da109c57746eb9d1e3a243978e8c8da3396c72c872f1c711ae6508842715b11ad69f68a168d67289c58e842716690da62b1872906d11ab6043818d006e4b8a343c0370ceb0bc47ed46698e32131a190c8d903fe31cc6298c6718f20c846304665834e2d1c51a46618232063401b824d0fca04ca324c65b16c519067138e191c4a37e47108e1d03fe0c822f7c1d902aa11aa2f1d11925610c862b185c5073e12c432d88c50a7a21e444a83208bbb04641cf85c50bc62d6472e8d4f0bba) (ReplayFast.packedGroup 6 0xba215ccfd10571104e2c38412902f161c0fb4803864e026497d47fd864e07623fdc54325ea10041ad90868fef1cfc3a2830c8fc719dc39147d385aa0b9a317c62f20fa4c5c13647cf812a03ba3bcc7790f9e3dcc36e8f6a8f9f1b6c3708f6c8f831aec37c47838152295a3bccf531ea21b647a645098db614223b9c3350e3e07323b5c7270ede43723acc08f01951cde2bd92f486d30da46c84303843e23641e88303096a155a393c69b0f321d3a0e6d005043a0732382c01d28d51bde24f91c68dd707240e081a48da31dbc3b286f889731b4425c8a568da30d241a38a6c8c8307040ba45e394d20d1c58245dd83d23f7a2d8c69505d90b5e16b855686a71aec1a944c58e86103a21ec587087912e61a68b08887b157c2d844138abe4c3a1ead2a10f5d0da636d8d9286231a349a1430782ae05540ec41fd9aae1b6c6ac41efa34a07620ccc7290e5e3bca07ec16b0e0e10f2040c05f268d0146040800101fa16dc2de83d500a208ec11c8413263a15cc02384ab102e07bc18390d1038206647d981fd0eb24b7c9ce9092860f06647d9809d03fb101422d8f250bc6386a0f7c4ab07f20fbc0f780911e4a386ca1084b90d423c9a0f7c0010d0e032a07ec3d500a2104c26281fd01fa02040f794d1015d07be023857300020fbc1fc8639047601f40f780cb005a061c3438111025e11942cd87e91cb639743e08e5883df484c2da809123c6177432785d90ece155c9b78695281e0da207ec08103fa0fe48a6800107aa13140fe83f924260c44232902707de115c260849501fa02842da823b03de08e4209931d0ae6400435992510efa0bb419c86d124061e3c8858307025e28643f5880d0c811b46000877d0d81190638384cd21c21ebc32046c196062b741878b32860f109c1838a108d5b0e0c168841700590c461ea84c503fa484c1f783f90b6a08ec11c8573062211ac04080010efa0bb417486c123960c9431285d8862307f426283d524260fbc2da80510ae6011c040831100021a542ab85d901221ab207ec1fd07aa014411d80472842082404880fd08ca0204356c6530d0f3f0480b40fd83fa014411d83d5284202441fc80a1098a07bc11c84130ae6011c03980810ca61ab40c39173232e0ba4176832525020ce460791b908d6071406684950f0604bc3f3883d01fa17be5088a25061e285a07ed145062a17bc07e81e5160517be7e288bd22c62c0a0fec4c524a208e402883d5098a020400085b50ae6011c0fe90230c563fd48f781c90382073c04a90d108c2115c09485ef0a9a0b5c13645efa12610122cdcc85249507f6209823900a20f542628081000208ec98e857329a2166c32790af271607f22cdd4d10f3607f62f781fd015e166a2f8ca0514060c3c50541fda9a20fac05781fc8bdf3ecca70840508ce13fc176933105d116ce23382ec898b13141ea823b0472104c98e88170b65178e2b3828324ca04646ba45b38332505c79241998332166e7928e1b1e4235cc807818d06a2203a262c5730b7e152c2a38b0f07aa014411d823908260fe41f78817010201f426294211e4a386c2b384b924ca3c9c08c845f1e3913160238653197e303c0f49057234a405c8f781a508ae0c94257448b911613121eac3f7229a0f54303848b291216549e3823901020fb41fb83fb00a208ec209931d24aa16cc2cd881f23e2162a2d9d4611fa249e438b830d0e8a1d0c176448b87aa17ec04080010ae61aec91a43d581020fb41fb83fb00a208ec20985730916513430a85bf0ba21eac1ea448b80a202042d9800107ee0fec11d857308ea1914323848b05d20bb416983d106ee072c0e181a28b6715cc928944d173216fa245c6a10d2a11d4a2685be88eb16d406b43d5a8c21ff20ccc3f907d607f2060cfb3015f1f8c50340518332115c0578819047208ec150805101824a34202829f25be48dc26292a90ee246b2150c0bb080a027414f405180a2000411d819908ae119405782390ae6011c0ab881700fa16d401682e902460b540c985570eda43a407785ee833302040cc800100a2205c22f82390ae608ec2da877d0d820d5c176419980a2206440b921300a24c7440c80af08d6066411c857307aa05c448182a100021a5411d85b50aae11d420287d7053d11d6a6890650d660fbc26085d920020a3c12f8773149e27dc26684271e523cc45898f088543030485b82a087ab02bc235862b0622030415043118ae6000434a90ae860f0c3c35a42f78e3213020ccc48d091607443b3876f0eee1ba418340afa63a116c2309455082608e40f7881900a2119c22d83f909e611841f5881704760a8c19c84e709fa132c138931d05ee020492886b3200202bc23a8e1d16b2385a057c003007a492c407880d0fda1f5441f92cf23b204c409783110016045450d90e711521fec3f8819901e602ba17bc7f71e26387c5eb8f3480a308ec028424f9cfa35cc79386871d7906a62f1928080a3206413881ef0472104c98e8573008e06a41fc83ef017603042d986ad0dee117c028824f051e0b8a127c24f007a0bdc403880f11221fb44148f211e3a4bcc75e42f7807a084c2b38f24849f39647218e4b1caa383472b8e2909622d447eb928e80a30fe41f780470ae602ec06086ad0dee0b741fc83ef008e15cc05d80c10d5a1bdc337845f053a1a843538f250182000406480bb07de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8e2ea8722861752441854b61a38e25820b0c1c303a205825afd0771da52d661e9855686174cec1e28ce10b3e0c2a15fc63501da0afa5a8c4ff08e12d36236847109ce4ac25a5cd231a62341423d8d1c8d133c146e2929f1d751a0e00489c280eb00d403a45338d1214cc34147bd8f7a04ba5a4c5e70f0e512a5a2c4e716a928ae2688a2a8d7f1afc9534b2d8c3a43e2585cc3d08351516198833304c615121c8d3fd07222c2c5a64ae9965a2ba41a28b109477153451d4b3f89fa102259ecb09160613345804b2586e22c92596ca5314b9263e7d4898e964b184ca234b1f8c763752589c6a108e12be60ce819b03b12bde1ff842126892bb606b86270b491be63bd876d0df12bae2bb84b50e7a1852572cfb3064a2452538c27114e1280e501803f007634da56dc41d1776106a56cc41d0836487c0e081cf15c91f063cc87c090e70e144394ab79ece367c0c58de88eab43c48438754954b12fc6b680391c2912fe02084be8a27151c2a0851295330d8c15148e585da23941744a93884229e63bb87710cf630f253ad02125dd29ce2798470936326c414f4a71a9c23eca491c923081129be9158a6694c7496c342865b1d7d297e3308f1694b30d2c5714a558412049c940825d0059292e01c8d369477150c30a499193222a6a517cfb51e663b6c36c8ede943330f42104a0ba0fa0af2501cd6d006e371225fc03b1a8d12f625f84bd080122161ac888493ff3b546b48ed11db219846e049b7905226da2d6c55f0b5a0eca471c51511c50be630682f893fb0d1ca7249fb884a3ac24fbc1c1137900664f2801893eb40145ce482f851e20ba23ac9e708e9141601f850493e7494c8f749f18a8243a24f7c6cb15ed27b62a693ac93d7279492449b393ca3fda38dc71b136527a6145939a8e6f0784819458d851a1cda0c1c1830b1919de0a3909486ab1e7c1aa40d793ce035a196c6770659200e1488802829b053471e49e7821a00024f2d3150001180630085f513c70434000855686c3087c1b0497383ba25ca4efc03117350eb62b483ac93bb0d1c88847318f1a1cc20f8c37d03e1276e0f4947084eb36a46de82751a6d275e4ca8a9e939b385478182831ad927266d48dd5050634da4e3c091051e4adc01682d782fa0b5a4e1c03f2595208632e882093834ab495849b193620a8a289c54d0a250fa620183e91377139c204492f925e081c18249b9853e09bc14f8325054526de9bc91528e4f0dc4393426184c20a7a16bd00505ae0cd23d0c7a10df125264a48b02936b0b4419749b385a60cc24d8c3572552100a16bc25f05ae0cca4d7c8c905d526b620882f682a3054424749a78886130a4d1c33d15e91b7e23481210dbd26860a8848100e1267e5568a9b061e2a424ced4410619216e42d830c93370fbc1f9846e9333384c8ad8ee0932f0d14549499594760d2c55b4993867a2a624c8caaf069628d21c5c791071517663b785d892eb46944ba462595364fdc55443118c4a189c188436191b20d824c7ce951dce39e4771896f1dc926367768551a636154453684cf165d222e44584c28fb7072c3ed432d865a048c16c48158f124392194c32906ee05ec40a498b859645224c4c791280d261e365815326f24d9c2ab49838d8e1692246c14d091926066bf8e2704ea3aa24becef91e4e372c23d8ebc92f735b470a82751d2d25e61bb82cb066d25de98292fc886710cc96b49758a9e0dda4b8c09b11160fa2311c03102fd037e06f8623295d25be2e4808b081a4b4c97e49598baa09a24aac95512b2292c1a18a5e92d72e04639828317a9231616d88c492d33a4c76e827b1d950c2616d830892cf35a476e82851d9525967d594112105257ea098f0292bb0264136826b02fa18aca35495986760d2452a4955868e0d341a08aea92a7254c584834315c5254e1a4833b15e9253e612827b18e5252e709915f1dc109ce612827317a909fe90d8d5f04fe09e4703493f84e249e449f4915922a384c6b582831de125265998add280a299a4a2ce1122be3b324a1ce7f1e6e075c76049418f361804216493f984a48745c0493d9d2e35b413e8f029277157c2ad8f0292733a4c76e827d1ad124de01f8da8926b159ca1749338b9e3fc2497c829061124b6414914892570f4420782e892534ecc1bb4927a9c21002014c3810052103c237482b87a220aa492c5cd0e45248e270913a924308ec0af42a985d20aa41bb46cd89421b34422c40f10892416482823c923b113433d448d888e123248cc56f11a11b9e3c686e685fb0bf423749078ad215b4a0c8e6e906f0cdc38d8836920b166403549038ade5224a2687450e7e10c2472c2cb06ed238e5a584d3099a29c2470c7770ed21bea437c6cb029d0c7e1c1830d063e21ba2ecc5d90875237638d83368ffb1ff424846c38f361b0c18648db91820dda468c4b50c292326940846e918b1c8448248c185b60cdc0c0817d2805047e0be81d9023e0cda45ac65301220d6413346c389e20f2c36190be915f40348e348a787c23fc244fc7652995221e03683ca910b13bc40a487390520c32382c01b0e0921c62e6886f8e36155a382c0110e09216e65286c70aad21262ab85539f82154a423d16506b2194a422c41108dd20f63459342906f1c7c2ab483589fa101a417c19f0ca520ae208812890531b243628556903f222c26348198d1a) (ReplayFast.packedGroup 6 0x1d3a373d0ab0dcd24164828246920f2cec584830f15c1058e4838162980f30ac8014c05a6ca4c9c61e4871a00a21c2601cb0527ee2cc2600c21f11b23fcc84e806a906f0b7441b4bfd9f52423c4c843af894251f203ac035075e01d25fcc4cf18312bae96282d105c529ee53d92f494ff2d341744a398ede1d9457546c7a55e4c443639348932b26541a4834714fd1c7691b908704da1c742604a37946e28e25fac11924d52fbe0e7812912a12fae8c58e150ac23c025f4cea51c45111e011844702a109ce1398c4697cb089c8f54741800200b43a080ca97c33bf48af8e1e977b3bfc8af8e2096eb3c6c79e84b11e5d2ad66b98f0f1b962ef47904a0b89ce478a181c303174127c61b0823285af04a40de815c84df008c16b826e8b4b1d9c2d2488597623c82181c30312591e8635d87a08f0f1f2400480788e834694094462f8e822212104c2090c5d07b626681ec84631e1c11849c78dc64dba4d0c9e514151c7e05c91208daf175c36b425f8e3e097a4c2c78b291925ae49f896a8ba727944f842b58ba60ad2366c7670d991f5e2b887d68ff708244e3455585221fea2a9c5550aa51df64f3877c92e700444d048d58aba2352283c50713091ab61bf89728bb31ddc2ec40298f5200a2317c62f277903f626880fc8bfb082c356430384160c0a118c429046113de27b85fc956340145ba4941928219322a2c2d30a8928e655a8ab109a228e25efcb0b083a0b544a84bdda1860e4c3b4924297b725249bf419197ae06440c78d3897b3386c5d9d15f1df10066a268a3b00310da61b48d808a1f089c2874ab797662ada5ebcdd91e9e06346c04bd392a23fc253dc5d114f645d25e8cd8322be352a15ac2b526b92f3e113933a979b1b6c28546e38ece1b8a5e5d0c10a6521c643883349793051c414c82925a12e2620d841d0ed22e224d6c1d50efe3fc23edc5490fb626b25e2cff1083a18c41e54bc38cf2049c5dd451b8a363c725e0cd6b1b863b9477686611dd12ef63308f1c977725445dccc3d1fe12ede2b0818d22552ece5bc8d8e976334ac07b8d78975f08a48e748dd93660adc0e488dc975307242108970974f25442104ba59b3e396493f8eb497473be48ad8e1a914f00b44a888a6973f3c046e98f4108f63b125c9c95109aa10724e2c9c525392b9e6d4915b1b89271687889c481d32b9c07480ed078d2dbe4d9914316dd27164e294910a7e4cca5c4c1c10a5510ee21d91f095b34aa456c4b79831e064469e44318e7a1d0c21847bd8f7a01e25b7d0bd056d2d7e07b807a969700d401f8d0294c3456c77a4a599c4e456c78249c5a1e252444d99451056d27060e481c1034126be9af8a5a934742f415d485b8aa238848ad8efe82db05b442d8a59062e0d140b6498f960a2ce41a58a6893072b1c8758b16884b2ce459a8425163925460738bfc80cf019c21048c1987a23024a4c769138916963b485a491830f0c4c14331a0921d42197c331065e1d949ef4883944e2ce42148b1c90b7268c58448478292123c3b38846898705ec26148478ede1ddc42d47739fde2542175c2eb08de27044d746e38ede1ddc3bd885a857f487c8e382be8daf0274195826e8d6b0b2c4c5876f06610d061a0834d15e91a260868001062250f2338c34f0f4919a629d85ea85fb47b417e460194ce109c53042fd85fa09121d0c1e5074117763c793190f1e1b8a05bc0b7174514760fa8ff289f300fc01a8d06886741243a742fd847a086417e81e9021a00045c442fd847a147416d90ad05c20bf42198523257e057c2ba925106723fd424a85b50b4e043400085dd06ee412427c86450fee1d2c300867108dd13e63cd810d0bde267c8138ff90c9e132c27c86172742100c4a48b9322260f3c5838afd0dae220a2eec10d0bde280c18b897d16961a2491d80f71ab914762da823d05fa10cc84e857524a20434000877d021a267c2f785051f5212e43b98717099207343cd85d10e9d14166b58ee701ee3482219c433030e537c17082db1b823b3476f85051d6d10ce0af849524a2147419c82e116be043431c8dc11ad210cc50b89f9031a427a28ec10d16be37046b48ecb031627e217ec947047a01242da857524a20434000851d0c8a191c1fa866905c20b6c995884707fa181c29192bf05f9147611e9251021a000438590090cd22e7c490849500920b8419c9213014216d42d3810d01ba032c3298b6f0bba23043cd874d225e469c2658b931292295c57186b50a3919a611e9251021a000484e8b9f009216d408680cb0ca6024c3b9898f0bbb043406e8feb0c522de217ec8370cd20ddc0f485dd05f92e8e1b794de974320a48044b9f9722425205bc0c3016e2e767e0909480b7025402d4b9b802a4c8a5cacddd1c723d8c9618f649727427c4a44b91818a02e47e04b89a0ae05625c3c6db0aba188a54ac95315362a5419f8aae932312e44c84b698e522da2219cb5f1d9a3b4c76f8d690ad210ca1c6c1e307192e16a20902693fb034c4fe47838f06285a5c1cff1161603ac1e5472386561c8a5bfd4e1080d2df67798ef10e523bb25bcc21701ba223c1e44b6996d241625bbcd3701ee372a5b9cdd51b7a09f469b4b718d6a2c0a5b7c049265627a44944b69a02652fa574c46305d91a8e34886a30aad097e12f93e4921b18ac4f9406980d22432529ca5315d1274618a89d10429)) (q (ReplayFast.packedGroup 6 0xc0e25586fc85d718c420d85a30b2e08fa139c4ff0dd5060e174932f250105de043802f01ee090499640718966057a027c23f06c24cda014c04f07fa00a2027c0290bea0fdc027847500520fc43228647021a00040388ff1135a07240e7882b12a101c601484f30c1600a42fa810d00e224fc0578c5a80e3191c32280290bea17ca014c58b0ade1914323810d0002246401480130036008c3038475114e3fac03883fb07da115c0bb80010fb62ad42a8890b1e2a1edc784417782ee448a038c10d0002162c32386450b6a2464014801b0bee004c01188a708ea30cc139841103060c0c4d1807105d50c0e96f809108010bae4848401012e113c17e4273821a0004011801b0026191445386070c160e041c18c4924f20bac4b5827301720dda175c10d015e457c5f640718ade0c0c119402988ea0c7c30580711866181c34a86450c8e00a4422846f070a0e0c93c844506ee0baa038c3ed077217dc038426d8e0e133440a40718b16182c2da8645021a00042508fc111d201a413685dd0a4608dc038431f8b6a19143238475063e0fec1f683bd2246014484e43bd8c8a191c2c593d3135a3fc40348481081e07240e0928508dd09b608680010b6a15bc2ab86450c8e09b41fd8c3317ce24aa18fcc3317ce2112136c26d021a00042da856f0aae191432381e922460ef4a71426d821a00042da856f0aae162c136831f089a115c0168c33009f01fc027431f821a00042da856f0aae16f432286470b16422c18f877b0d8a19cc3668607077200b44ba8128863f191c84585b50ade19140868001063e0ddc1e887f711d24afa1e8c029251211ba136c26d0ade191c08680010c8a16d438c85570892410424583bd83960ee4422426d821a00042da856f0aae1a5408680010b6a15bc2ab891904da30cc02687d3005909b62b78647021a00042ab86450b1623bc22b83b907da0ef4136827f146a2adc05789ad1fe20f4461548ef821a00042ab8bf3094221141e588ee9233191c876490b880201445d8490987f621122eec58b257e177423282e88bbb191432385dc91d3162c32286470476119402883ed08ea0ba44d683d091c70ce45bc91048bbb0f4423a43bf8ebe1772120c8690f62015c2068241077d23764718a769027134c51543318b7a1bd42db83310d050f0636d83c08e572df4550872a8ffb429462344bb9c4235e41418f3a82e705cc25d470d90263272162c70d058a470a218c22f174105d62bb817508611a0e2b7944d0d0616fa3b5c7a721b10d760f4815d021a00045c89486818707a4086800106ba433485180c31f811d460f484ab02ba2d0c3a6c10d00022e42369c0e9243d0ad620d82b508391a0e37a86ed1231190602f8522838f071c0e587fc877b40142a783bc8c67153c8444003a23e000c2f3878d0c3a0d0c38486330da643da319c7090f1a0dec474890b0c7e1b6c39942b985721daa2fac3f71865162e49086450c8e162c2f9c92b08e9056e82b815a8b17191c0e185f30b7a182c23a858b18662f9a2c5c1d118ca162c0e183fb12d6172e11d81588b174e142c5458d8b2e15c49634555831628d22a2c18f025d01d63418074898b4a4494991aa816702147e687d111be329c0598345171d113e04d830688671c241a2913286eb40f45d642b9a00a1e642db85bb08650ade1ba80c91859098e3a682630e261c445fb42638da21d320bac79b0ae21cf42fa8645098a2d62072c175057215ec4a489e520fa1a4c3b8876901ca093e27e875081cb15ec0ba82b91292279483e939f049e0adc07282630a450aee76c8dc11ad23b3475b89091dbd098e34982db008a4f12127c57b13ca05d415c907d0eee1dc44a4869305b619ec3a5862b0c66172c3b491eb0032098c11d883d0aaa115c2928a2f14523b4c1278dca84c71ddc3b8869305b619ec122826308ae23849e342638e9615520bac57b02ea0114026826305b60d6c17e858d11b9098e0ba80450af6148c84e8c55134105d62bd89e502ea41f44a4869305a60d6c17341758af62dbc4f982bd02fa308c0e792ab0b1a04a40ba844d01ad05d64f9857b16de308c0be82bd039e04a4955858d0382098c8f580190b6a091432885a502ea0aec5f9845518150aee22792ae82eb115c60540198af62794024801902ea45942e880910e2e0d6c114810d042e0ff41048640845308a411585450aad0066024857b1292415400c810d042e0ff432082350456035c98b91650a460aea320c2b913e60af41ac8640803315ec00c8a3b25ea26cc11a8522929318ac9bf4175821a0fec1fe860721e215ec4f281750ed241f4349894905b625f4876925482eb012482a82bb1346085c0e0837302e9311610f91ea84a7171c1294c41a41a460a61dd2d5294930de14892f4986b0b5433d40ff9f8e03fa619c23704760bf2617ca25015229aa616c501034d019e94e8067046503be5558a0708562aa202fc05f01dd1ef601887bc985707245f7437986fa0de456b4c298786271a2d6c5390b592c461fd83f90ea521c6a2692f510e129764118402932b2654588834d14b9309e5828a69165631ec59c4c2380460b4497d4c2184322642550c72d03323d0a395cf3b0e563cf2391c3d10e460c324cbc9971541306601780371a0930562b1855b1e81304e2c482249823171c74d474f8ed21dc43a74c0b82860572604c7170f3a) (ReplayFast.packedGroup 6 0x1cc19143a7874e1a24379858a93eb0d245b849f3929e0dda4f2d3432879234e2b8840f0aad22be45789c4864712540af408f99b615c4a4483230aad0236046808f060d22ae2bb87430bf613c42ab43238b9a0c8a42fc4a128a915a62b491bb20ba217c29c88d289af22ac26b444f812e113a4dec219053926d60f1945e935b07a44de49a3821a000403f807d03dd01b603683c69343077407e46b58292405a27bc37126c61ad427b898a933b01945d3483d8d4a1a4c4f54353907a0d4a4ccc5e71d5d05d63a4900502e9265e7158e2f096238ca4c9c563284525f66eb86db1ba525ce3148b5492d70bac94893d28d070fc4335416182c21a0a0bac16102e90cc60b08330889f0584227405b82c2016a391c1610e4524160b08904908f058442348d182c223424aac1611471253e0b08af88dbf058436f47f782c21fda443c161110d0c1e0b083069207058448146c382c21b0a1a9c16106a501b60b0806c89e3058427844e582c21392271c16109c512d60b084b489670584259449182c2124220bc161082d10460b08410881f0584207406b82c201aa4a4c1611fbd0f4e0b083d282430584090406182c20182191c16106450c360b0830c83b305840ec493f88564fda351c16b17f10eae0b0810d0002409c1d586a28a070584159850292570c3c523491989a607848b4904b19e5236602b895a91af49b45bf4837985e2ab23fecaab015229a217cc16105f11ed648a89988f0f05840f484170b951dfe4aa8a351326265a393c7170e4d01c60b080708ef71ea432741ef82c207a40f7428d851a0392322c1f50c89192e5d789f28c13182491f81610c121e6c4ce864a8ccb2454332476d82c20f4c1b082448e8f1ca4422470d9f82521237cc1f528f51ba608688008d1704445a945cb83d227d22b0c1610ade1bbc37485b7096a1a2c468454f8e8e118c1f8846709e61a84086858b0ae22f1ca4493750c2a165c10c8271083649545d14535906e0dda15ad21f29c20ad224ccc29178909ae0b0826a873b01f40ac43858c5201a49e943838fde04ba1c0c35f18110cee2c4870c864301f403f854e863334bc79f8f431e5a2e1c6ea41f98ace158479f41d581a605ba0e8c6db1bad072e2b587868387063409741af873e021c3da41a5884201420b0cc43038631b40b081cb0386172a0b0c16118f2070c63681a50eda1dec36786fb175606bc11d846108ae2d746338c610062188c3dc8563096231cc1f68c52835f058463c8bab0d9e23645ea856b0f5e201c406810f119a4bfc6309283035e30fa0b0c6a1038631b40d281cb047611940b041cb834a15cc46c821f0efe07543b6823d00a2193c24c41c3834a07440e181f9039630fc5d5928318c223642c481a518f2157436d92ff11f623f43f68811298e2f5416d8c4719ce2e041fc83ef07f60c820e5c8d91756072c0eb8c78839706940e881c303f1069646c83830386072c1c283811256310c19d853517022f9c61f8b8b05e22eac61281d718f20b84623831915a20864547894f068e0d245218ad50e8e069219dcbe7073a31e419d82e1043224621cecc490076310c495855f11b2235c5e6433b84e21be45f380a1188623641c181c303960e141c082df05c230fc0d08c47073a0bc4522833b14851be65d58be70142310c49585a711b20e0c0e181cb070231e437c86db03ae30fc16d81a10ff9246605081c303962462495cbe70b9731b40e881c30b9524660d08a35073b0e745d5490b80fa01fc016490992a21072477cd7d01ee3c920a8c6e302a123a679380f71afd1ee608c8c068d0300dc018803f19f917262b18844873b062c62342f3873a0bca1e8c3d11b6200c468a42af8c3a0aba0bbc9f70579003602b8176800f11946eb80071b5208ec6e9855d08ae373432d84611ba22eac11a8dbb1b82162436d86811baa0fb41fd8dc91a6e00342e485c11b7a043414680e504d248249ae8181060d1a062ae865b0d0223dc3d98dcb0c7616ba003c4651bae15ac2308dd108ae37343dc8dd300a2102c47480391a6e0fec1f78dd51b921ca40038fe9284523a6028856b041a196c10a8b1b101a1ca44668dd50d0a0fb401486cf05d616fa3dcc4651bae15ac22b8dcd0cb611846e887b91a6e00e410a880d119a23a434247b987de0fec6e58dc91baa18ec2e287290f72508a474c6db1b811e1e01e87af24ca1e1c4074845822e197496c401f8036007a3e9c69b0fa505ce38781728c67401431941c78392071a362cf451791047e1c1811e888f005422342cf8d8a0b3a14bc7a71ff1006614b80189057050c981481582fa26d23fdc1c915ed1dd661e8b82872340ec1c847738ff632fa105c20b17bd141e0218b92803f007c4b944eb8f12141a261c20b178501a62cb8068879b1dcc977417b82f613ac4f3883307ba1dc43ba84c3020a205421181e913ce453c1e680b926e120560e0914f12a11f6e0c2872127c91f4e1b882b88f6f1b7439a46eb89a645a4219884b1172176c12487f5294e0a7a010c2190041193e32880290c9d1b3605090a0862316f418846738b4e091a323d37d15c5191625490d084d7016c13545f5a8ae091a0c8c19117ae36240c58dda8be716644a340e181c226822eec7df08c214b223aca71080511260f494e287a300cc01e8d0c877b0ef43c7879116050ef65998797160d0c7e581842b1609))) (q (q (ReplayFast.packedGroup 6 0x7163859213075622140868ed924a21df484e8a39043217c44948964803f064c03b8461110a00a420292130e1602c42dc85b5021a12ec0e28feb078a4efc43094910036007c232838d093a0a7c0578ba4838b12ec4428e211e12159c81540b188c200a479d8077a9a200a40e282870162115c14b807707de043400084cb0cfa2e141508187025e1f947968f1911221922150c4cb07de00a490984c10aa10a5e058845709960fbc01492130982043400081c50cfa2e1414b8551021a0004058845700960fbc33581c917de00a438585d701ef0b6c1394077838a1ca405884cb0052028408680010cfa2e1403b84950b7a2cec58e94d1166a1e3ca4c938e8163115c0e2802900ee02c4477828701ee046432d80311f6e49d447d40f7816201dc6ba80f71e390a1e22b8029021a000426581c50cfa2e142dc85b505420fbc14342a181622ddc03b428785ee37346ea92e91b91071603b80b108ca07142da85b909960434000845705ee3c9c5ba828720021e9c876428789420e120e2c3ef11d104ce01e83e88163064c232813301623412099c1931a6102c6014819301620fbc22b8d2f0e52158c6948d250cb611e2052c0a516c502c60c980291a5e11940c98cfb0162115c69440b19a0a046401b818d02661fb447d8d310e52264a03bc4650052064c03b8d2f0162064c03b87291a6102c6014810d0002132c058407788ae132c0c985b9005216d4086800100ee11945c282a108ea0a1c3d387df0a5645cc380864f038a484c0de872b19d64d5c494428789961c2c909872b009a132c086800105b619ec2ab84af0a26043426582871472043400080b9173911d610c807685430434014800109961194058cb85144d019e033840480ef115c26585b9005216d4086800108ea11945c2851b1ff201dc232802905421ca46eb8fb11afe02c471342a18052043400084cb08ca2e1422b85b9021a00043278701038a10146758a71141a0a844dc407788ca132c086800107de0bdc03b8729144d01de08686391bae3c9c78d8b75006201dc80093291e19146e014810d0002132c23a8465170a0ee422b85b90b6a1d9c3d385d307de0bdc28982870bae146c3948f270c972dd4800451b8d66146a2ebc0b903260434000866b083e07240e0814f1209174e1dc846508ae132c01484050ba6019e1f080668ba71e9c3d487690eca1d9c014810d0002132c5c284950b7216d42e9848b0a26112414345d389961cec00d801d0ba60a7c325838c8ba7132c05788e314124fdc502447588ae11940148dd51e5a00c423a4513902628b42678a3088eb37547a18e2507d31ebc40787ed100e224458d900309a2402a033c45700cd0646291842080cf00a40c985b90b7a16d4232847521e23fe43cd87a9052e18a4909870b021a00041f4840512e60f7c2ab867b059e019c4a3823d05b625940d38a35146e064444285f087d30fac1f444758052484c38585b90b6a0434000847523d6487c20f806f212619ec16a83b9005911d601481930b7216d423a8a5d0432538223ad2130e160e341f4c5230cd50e36a7090930bae144a0c9c5b9005216d411d823903261c2c909838d02ae055423a829f00b60fa422b805110460f7c8f590930a2726e433d43e98b72064c03f807d02ae0554014823b071a11d414f805b021a000401692130e1608e42da83e923d60a7c2018513212626e448e43e982ae0554014823b071a11d414f805b0a260fa223ac47500521c2c11d845700a20fbc9a4896a88eb0e3411c8193047616e42da810d000202340aa815708ea0fcc1d7896b00fe01f4000802d05d2048c27185d3109111d603f807d005a055c237844b075e503c237438d80521c2c11c90090052064c11d849504720bb434881630672494403e807f021a00041c687731b5238547138b53022200b4486808d08e91dce49b82151ffe457c6e289cd12be04bc0c38af8871b08ec2de810d0b4e0e342f894a8871b2a44556838d15351a460ab925100fa01fc0c9823b005216d4086800100a211841d7862912d6229c1ef8b8525220fbc99e8ba924dd14d670a8d0f11b2385a257c3e305ed09be3d3864e83270434231819304de12bc046909923f512be1378193005208ec231866484df00a40c9823b0546010c14e85b508b2118c11c8465021a00042b8921307fe175c3eb91eb0c521dcc137899c8327043400084af0a6a1e6c34881928a6b043429a808d0ae21164257836f008609c411d846308ca000416e8695215e322c03e802d02aa2c8442d453588c611940148407095e00a411d829f0b6a15c434a9092895f1a9c2b8810d08b212bc2da845908c60434000807f00fa055c0aa9251147225d40ec869505ba14d4857812917de016ca3587ce895f0004021808d2656041c030802d05ba12ba57cc09123f518061ef8b0a8a4f18044fc40578a4e257c68d805724712bde8ad8e2495ab268c84a4ad19f8e51fa55ac10d000242ba550c2a5063641f2547cb9102b929de62e907e8d5b3174356437b98ba0dea3ffcc5d0ffd06ee62e81ba8f7f31743df47f198ba1fc23b1cc5d0ec5232e62e88ca918f317446346a58d261a9461e493794ee24dc70a4a77808200f46e24a4785c2426251cc1e90346337c0e489a32139098e3cc82628a0314041b9c373213128ae11d82ec9453181c92a451b9c36372c28d8f268d13) (ReplayFast.packedGroup 6 0x3c9c70d81331b9506666e58ed31e46349c7938b871e3905364ca89d6826b15bc0d64071803e16fa034d21f15b1012e086807107de007c1f4841f00d2012c2b98001084a1dc461e814d0cf20b3c10583d5253a08f2038c07100a201a42b9801f28ad01c6131805100d206640f580710ede1d9436783fb07f21bec22b813484c70fec1fc87690eee014403481990ae6007c9ba86cf0df6115c09a81eb821a1eaa09ac3d1026a158c0f588fd1022506c68a8db10c4639520f5c5630a661a14394865b1f1504d67f28ded1f1a03862b5813480d3007c02583ef04c603841fc83fb0ea61cac15e8bdd083e102c10281990ae610c41f383e90432082c36780690a6630f49bb88f50e3621a417b877f03d6254c07742f79dca336474a42bd803e0434441426381c208ec0cc83fb07de0fe416d8237003e10c41318e851d8e3b746ea81171a5e00c41b6426385b608ec131872928de34ac7618e81057a3742131c01f0476098c17b4431809608141f7857307d20534212c06908350536470845714f101a67f88069029a25421f4c573161e44b42df43e7a60222b45c442f7a7721092131c01f040a15cc8978bfb04c616fc2cb841b0423043492a40e1847606641fd83f901c20b6c10842bd80620bc408b82f684233c846938dcb1e4a3af439480310b9103860cc83fb07f203843678f211b961cac7738533031e0842070c01f046e0fec2b983f9161e431c5e38219057a038465f83e6857b08641f39245057a27a21f3cf211b963c947738e9d031e09ec84c8a3483330fa40cc83e71bae3c9c1f78573003e10c42df85990b2e10ec7298e491c0a25dc606443b8062159ca0d880f0fda51dc8144431821a007c0cc82e907aa3c9c2b983ef07f2012c3c0820b098611ac24f91c704790fa61fd8f4283330fec7a18dd707ce00c411b819905b63b2408b8edf1d0e0db617882f782620f143f24199803e012c1028f2707f615cc1f783f9021a1d4c17382f70b7e165c1058f3d0332220a17bc5b70f56130c5ba82f71e7a06641b643e79a620f561f7804b0ae608ec028808105d2007c175820b24c6130c8d585be878b3f3c0878a9723ed0eae02a94788753010c02282a2857b09cc15e438d9c224dec4b38dc11ad23b2c0c58385843228d21b6c5bf04c62cba1a9c10d000214fc2a3843085e7472c49742c996da10348fe886c8543154471042978bba49520c0c77f030231542ab826523190a1e30581c485030dbc4a642619e861b6c79f4209a3661ffa0e2c01f0c99064e0de943481ff043400089c70b2e10ea058c60d0bf60d4a033c79d0a49015e3bf8bc0805303fc8b1401f803e015c0148c3317c100a600f815f003e043400080510052019a02ec1111215015e02e819300ae00a62da801f00520434000929100a201f403f8ccb0162229a0c9c05d003e0434000805700a2019e31491a70f76108202ecc3324a216e42da801f005201740a4805700fa01fc0ae81e9021a00049b589c7016200b41f3806701ee0f248f885d915f2099441a83770efe1ed207bc10d0002229a058c10d0002123422393110ece3fe2033c0bb04c1017600f815f003e30cc53f810d000200a400f85b50b7230cc948823900ba1a540338077a2be3c0a033c567021a000431c85570b8230c4138877280bb24dc7128e151c2e36a46fc90590b1e017442e920f0f623f3c707836d044a27b45a68e1d05de155c22e92b125020f8c88c405782be007e00f805700ce30cc03b915f016236a202bc45900ad02c60338029003e30cc712856501b1015e02b801f186602c45de40c19e8609dc75440b18162457c03340b18052019c00f8c33032618e46878e251c4e00d45b4853b002d019e00f80291e06015c00f8c33032616e42da86391dfe38546918567006602c406080f70bda084c2e3880b1d2e237c298872f1dc20a3c03340f78052007c61980571dfe38540c98d23006602c406085670b7216d4138895f05023b8410a8067821a371470a85671dfe000431c88071016043c44888df01ee17ac22c82dd1df63aec5a78bbf09a2019a07bcdc50a7617042ab8c0f0cde19b418b8ebb169e0b22060ce150ace18e478287291b8a1ebc406880b119a237c3348fb68163007c02b80290811022e0198d0880af00a400f8c330326022c02b80b10c520642058c10d09e6139c1f98bd925be0a7c060405789e604349e9846317b213f422a84cb092a139c27f8a5d2002028402b87a916e202c484f833905d902c659a8c7b14cd015e5ec93d302c60434380864f01624ddc02b80ae816309c452c853522b637144878efa8117007c0c984a1238e0bf203bcefb22be3872033c65f21a6385200fc461003e18a4086800100ce012c1f7888f08ae19ac0e48bef00ee086407b821680ef019c025801f021a00041f7866b12a204441c2847308ae11940148077032607146fa8fa51f3a39a432d83d5087d019e00f802900cd007e23080b100ee064c014801f08ca115c1438d2b046e16e408683ef1ba23c547408f291e7a00c41cf85c503fe046432d856313be04c4041808b0fca3a8c44882f3051627a421f8f09041211cc034428787de012c0e2cd2b021a18e46e88e211e2a3ca42b385c5023217b432f82710752145a00fc46100ee064c0e2801f1a5507160c9807708c200a420285b90b7a16d422b8237038a4b7c04e89470e39)) (q (ReplayFast.packedGroup 6 0x2d148878c3c87430e848b481b1123e22e21e2d3b10d9213da1c6c71509d21d6a0f0c34d03c2134c2f389990eba44ca1a5c34701520a22164cd711af60b246b7431581721a1a186c55f08710af606981e30f2a519461d884f0b4e41344d58242854f49540054273a6a20d5c5b04255803e091a112cd471c32385443a83b083d70f7c21140598f320164186406192a200b40308ff0820f0bac1e5409b820e026c6d44107807a292a04dc0371a8d018604d81d88023006c0088107021a4cac03041ad9da2336474941a78f221e3454e41998f16137c927418f8c9a4952094c18f1dd5038e00580e300a2069c32686e881c7401409481ad01c606641db804707de0fe461e808108d611342228951178906660d682ed02520fe41f781ad08ae038c84c94d10ee213040cc8eca81c706b4094888f07de038c7f882730c1e4f020d6c129008e4014232845f0afa0fbc0c581ad05d64a449a48777037727dc7f841ad88be4014094857d07de011c2338081111653440d3823b0c9a3eb4776900511d61a5446e8c3d04e63fc2094c1ad200a011c0d381bb08ce10141f0845f08ca064c7e0807d005a0b7c09441bb834e06b410681bb10464dec1c683dd0952066622b8461034e511411d864d046a08ec0d38fad11ba3dbc7b88e8b1ed21b6c0cc41bb834e06b411d864d035a08ec3bc86fd034e3eb459b41ad835a0fac0d382bc835b069c2d98404813f27dc04f8ff1178a4e1461e41a7834e115c1fb83ed07f62f020d3c3f7229a0fdc1fd8eeb0016069c5a384db1dd9066632d858911a9063e76586e11ddd062e585841d0cda19bc615417f8ae201c208ac04502bd044e30e80d31f7e455c156410f82be4014a4380430d0d002e0d6815f022a002c79384671b96043c70d82df031d043e0058f27022a372c22f8f1d0232043c9358f22821f002c79381150afa372c769801f0226349c02380510476043411c845f1c36000473e8f1d021e04643379265187a159c26184248227044c78e800b1e4e117c08a411380e6044c11e85991c364e446e5801f00163c9c08c92650b36159c1388f250ac21232089cdcb1da601cc0898198822b002c7938bd9022a0b7c75e41159df2483c6e541138a06002e6e5818b1c3600f40d68f1f1da615ac36e817f1e3a19f417482c118b21ebc4e89265100e203c406800b022a044c40d87ed119a20fc09785330d0a0c4c62081df230614ec32b82ef10a6215c0c1883903763a7418082a704a9062e0c581ad02bd062e0c582351cf9062e6e581ad1e3e3b4c36e82251a4e062c01f80371df235cc11d8f2303ae3af416d8ee703d60fe4790418b835a3c7c6e58ed30dba19d475e82db1dce07ac79082251a4e0d2c097818b1ae60fe42578314869706b478f8ed30dba089469387e70f66142c18ac23b1e4508966e581ad1e3e3b4c36e803100aa19d475e82db1dce089442088fb062a14cc1a587bc844b372c01892c8835b13441e281ad044a349a289c57128ad143636d933e878b386c1e284571765134622b83c5835a349c1e28f2708ca1434112c4d11e463be411b82248a1b0f14793846517b10f1633e850d078a372a286cf1d0cb606b469384611b963c8401881190f7204c425887ed1e1e23ec1f68fb71e49130e1f68f24844b48ec73e41ad844a1194261846108ae06b479044c3844a3b4c6e5823b09863c8a281c2df1e4d089677c8dcb044a3c8c01f84ae89a33be46938035095f3be46e5855f22be386c769849b1e4e0b7c8628ebc89371b6c2b443c59e4e3be45b58f1c85cf15d4163c59700e1089611d8bd883333af408b81991c36089477c856d24c908960cc8e1b1d7a045c9328ebd021e39f41038d270332091c2cc8573003e386c01881170ace15ac7928f27044a203c10782710ac216fa112ce1b0fda14ba0ccc10f1cfa08dc1128f231a4e00c475e811702621f9c3e28c0d1e0e0b1c78f846527ae0662163c10f1cfa00c475e811702621f9c3e28c0d1e0e2274370849b08e6471a112cf231d7a045c4df8ef8821f3af408b82f1021e349c0188055078a51a2087cebd05e2045c1738e1b007a2f8c793810f08be3c743338f79259d043e17881171df22dec403880f1f9e043c3f682c70a7251dc11242e79d7a08ec79182e703ae0b8479342e785ce3af417884af1e3e1b84189883b10823f3c3f69477182512be2d3821f048a08fc231818f9da608ec79182351cfa3af42688f2105c23b9c0c786a705c23b9c10c82351cfa3b4c75e82f10a06258418284af212e1dfa281c2e10a064264524450385c23b9c10c857f1e421cbc7928a47146a0d241a18a4514860e4c63481bd10e113460eb8f268987115c23084651e3a3c84793865b16b623d447d88910fda2d8c2868f0f07de35ca1cbc7490a021d0c39e860d0bf6102c00082b5072e1a4c2ab82f914322c2c1e981c907da0fd48448fa91dc23b8c6b58eef1cf229d4a1d43978e921d0c000839703821a9421044bb881e0be221cc439237a4742257d0c307261d9c9a5449f94f22f4a246c56f00e111e63c9851f21e618fa212c42507d111d6a399488888f17cc038443b9d96063c76c44318b3201c21f3c04116950f5601f803d1a210f462a3854100e10db640e83d285ef4cec94042cf8f32414a15ec2a30cc9098e94e8503138907ae2a2872d179504ce6c48d871b1a04cc6a541ad9e3a) (ReplayFast.packedGroup 6 0xf41fd80e109aa368a25ec051003e12ac1f443ff88ae0fb41fd83ff1b3235346cb80e11a750ffe2bc845707ee0fb425e810d00020ffc028801f09560a4a1ffc50b0072153c1ff8dc11bc214346f243ff81c20ffc7aa850d1ef5153e6eb8f851f0e2edc7c1450b9c5639047268e531ca2196c36d8816897b115c1f6810780ca1b1c250810683f707ec25e8d3107ee0fb422b850b1a5634143308d288a17342c0708d3283f712f41fb83ed1a26340c68c866108ae345a0fbc587081a07ec0fb44bd87f6115c25e44ed8ad6085440688cd09ab1b6c5ad853923210ffe7c38de501c23e021eac2d10e2e43f44854381821a2ccc5358a25160e2cdc2de8aac86bf1e6428542b9888a154214ec71509d909cea128da88127024c10b4159960a10a450b40eb8952002c22c801f0b1a1bcc086800108c615c49ba90c707a2119402f925508120ffc8d3855514321fec0e081cf04e64e9c0ac801f24aa03ac90f8001047647ec02184d5053a30ac16892a884e71164086800105ba30ac03f852284af0f546d541718c3a1e3432141098aea15bc12b823906be0a8c3a9874f070209cc08483f3083605c2139d29d046e0ae4151829d07a209cc95b45358942114a296d1c1054d142e47086fb12ae016485445038b761a7a1d0c1e5236d065e1d0819689c71d5c3ae8642897b33dc67f8d0101c233e2167c5d129c24d74335418b808e15dc000808105d6062c4d783ca845f152411782ce84d71744135446995362abc8b68aa687cb295c536916d14c90f4e35c8adc858f15cc16343bf8e261c445fb86d086a3234c377817e82e305c415341ed96e245b40f6853480db07a44a4806d0cd607641f883f519bd0cae46283768527431c2b68b0a84f33a8c6bc82791dd906a61ca8293035207cc822876928fa0cac196c9f708410cae9489071110d0a4e94a9251289906de08682a683530434296850a82ef04340bac6fd001628bc90a4105821a20ba047c15700b6242a02fc01f13ce023c2db81750a9e513410c85990a92151c2b8810d229a1b1494a87ad07a6041402f8293053202ec1fa80c7136606a417194571f820bac0ab832d00fa138a082c3ed08ca0fa4028815e80bf007c4f3808f02ea513494a85b70a9e45343d683d30a8e15c4362810d0b32165c2ca85930a92176c33e840106a201fc03e8ba902ee30dc1ab89b306da041425e83e500be0c1c234417780fa01fc00f840120ca4a548a687ad021a08642d382e30a061c8c19586d714aa11140bb8b95092a293c52981b714a207941df863c86a305d400f89e7011e513410c8aa50a9e4534086859904e2165c2c985d70a46108492a8ab706a236c468a8dfd0f790d46107915b101e36541a88dde83531b1407f82e3035211a2047c08f0919175e17089e70ae2007c11e94570b32023e347808e82eb007c0ba86130e9240142b045d38222197a2e4c9f7143117061f7841a812f100404b81c103921064036848129990e8626983a0896f509c6964415882a198c25b918e8b7f007c5f886088a63132c298436f821a00041b781e9214643422dec42b0f2a0d1c83c8689127d16e68bd89fb1f8a1b8445e947e8b6b007c3b545b390ae0af43f091dc821f0ce40f490a3021d16b62a0854d0b9e2c2a26bc1190962093426b459b8c762cda248c34f0921060e0c189c48b1f15eca2489288adb165c24645438a8628ec27e8bda8ad3460c45191288aab139c488454b85ba23222a2c10d03d20004547453fa8b22c0a298c0cd0d9a2702143c287003e279408688b30c9a0fb49e9852f945e4812143d2510b020434000845708c214bc9908ceb229a18a40868b710d660a1c05782db06923bca297c45708c214bc05085308a6b078c5104531803e0434326889f29020fb4a6793d30c9514be00f93931afd147e11d91ec8a3717f4637450ba4a20a9a281c23b053513ee142855489ef147c7e380fa84f72a0c546833f1509047608e801f00920434326916f113e194400c87a70f36482c13d80cb0eb224a41fe833523c60eb63bf898c84f7007c326810d0092071400c83fd01720fd4000863903d22e445ce8145062a42645238ad5046a00b416d805f185604449e992930b0a0eb413d84c39e0237147828e7b03ae3aea13dc27b173d0eb66e089c31d99071600f9392823b007c9c9801f038a047432683fd213104760e286270ed2007c024810d0002032c1d6857f05be2ad4a0f90c30cda06047748eb91b863bbc770811d137d0eb60e2810d27321dc4315937700921d6419a8769003e18e4861877f1b863bbc7798ee11d961b6c01f85ad0759071631593770ee20124086932b038a181c26180b90c5618a40868001172219044a744c3a4a224a2060c0c11c4d12ee3a184ba81ff128407f439d8c5203da0eac42b03a905160a2839c859f152c261408b8d320b3a020c0410115071e0de81c689d308347d943318152077485842298ade0cc2103c2070451137e0118aea84f7157c94d40b384f602ca26dc33917f90e461c4839089a34ed459844c38a7e2302260c2cb060912be9fd8d68889b043400084e50f411116000925507ba2224082853f076e0ffc2008611088a1dc441984c101ba4712222c3dd1f7a516c0e489a6820b0f740829381187a2eec5a283b90e320ffc20080c7289910e638a84cb0d4e13ec28a810d0e2a000492a91db2702)))) (q (q (q (ReplayFast.packedGroup 6 0x276036860b013e168c8e39491253a271407685d10cd6479404e858b23f2227c839810d0002180c06b91cb08a20ccc4859070813f01b4305858b021a08fc122804501ca332c08386bf0292027c2e88fd112ba09ac0e681f50786043444f84c90385027e2fb858b047e15ec083810d0002211c35f806d0c160474a438245199601940228c69113e22cc02686c3022a027c228839c822b045422e81c2822b00042008971066a002c3bf81292409041e2c5824519960194086860b047e039403683c707961524167809f8b16520c08e9487008a31a4086800112820e74605881503821dfc3358fbd07e22632036c58b00da027c8e3810723f241ca04fc1b900db057c665877b00ca162c0868001052a08d4072809f23f21b0c4fb8193022a4abc167806d11b50456839858b04a2121c30381150786189c953810d03720b8413781c38a5e002a08ac4890b16043400081b9113e057c928807d022a064c4fb80e5262207bc16789288373162c11f4107890e12242c5810d0002168c03794910c521fdc3bd810713ee19ac35a81b90551041e30280e10bf20bca070c23f0522271204fc7710eca193a040cecf1db610f4766401d840e4c22002c0010af203848978a2907da17ec00282930f3216dc17d400581c244bc2fd83ed145200042bc808108ca001400e8557187a167c7f887f703860bb200ec0e1225e28a41f6861307720204000857908ca115c002801d12a2127c7f8854305b6041c123401d81c21c442a4912f14520fb42fd8081000215e42328457000a00741e586e318690016232841d0a4601cc02680048103038489783b90c260fb41fb8a29000215e40408b0b072e14dc484408181c244bc1dc8a2907da107c30983fb000215e40af8081013d0386a6880e08387013429140e183f653441f680010af249541dc85ff03860134070852318523fc48e387690c620bec149824481c349540008909003a03820e1c5ff24aa0fb400081fd00e6062c04082eb03862f1400289f683fb15e41f685ff24aa00042918ff10ed218c417d85f483f703bc2bc83ed04e251349bf925528b63fc40e083ae83ef260436d8be8801b3d2c0068f4883af0fb40288047084906964fc8a17144e15a450f415d89561a840ae815f13ee1bf4470814909b206920e2c4ab038a057c4fb845b00fa0fac8d58bc4838b057c02884670df9054624a93b5088605420e1c3b7138d069e2328004831f16dc5fb82d51031060600f80d70456039411f417595c62bcc1878ad2829b2f9456341338d422d42098d1eb196d04be3ca81a7153d04662b98430815703ac0af40a5a6be30a461e9334809b08642c0823b009a081411a800b021a02941f781c50156119417082df07f2038c22f86950d4e0464097829724aa149467885a5030247ea08ccc2b177102ae08680a507de160411a823b009a081405591eb01020c0c08c82db116a04c45cd895117764d7c5e24131809a081482b83150e3e115c3a0411987f20fbc0718b1117ba42640a68119145d02ae05281c5021a200400540a5821a002c11d80ab014a0fb4a68818e814b01f4055810d0b02002c11d804d040a04c422b846508c212ac44594d1240a001c4ff900127f62dd436d80a514be3ce2098c23b021a02ac11a8b97025e002ca6892050422063c51791f90d2a2bb2097c00b0d8e534422f84570dfa14ba055c581046a013410291eb01560204070809f02ae128422b846129c62f14615895105b60b44071923d1f51027e04f89f71466338c132849881c3106c20e8b0b0416039c34a93c48157534411d83ed0c9a160411a91eb29c20434005804d040a04cc22b8465089e03bc1ef9113000e24e44b290310aba038416d8c2b1526298c03288fb11ee00b461487ed0f660444948812f0262161405585af0c7635f2099c23b0c9a043400580ef12ca0b840ba4119811a47ea070d1130db640c2056cdd11d023cf40eb8ec2814b3cac36d8ed4810f032401cc4ff147100de9058926800b0fdc1f681fb08ae0ffc25e8005010e00dc01c80a50ad602b46e08215100e21a42768df11bd637cc25883d7081a041c6f140ad83f600dc052845707fe0fb425e800500720fdc3d7880f101a1fb446680e103863e6c26a8f5c814b115c1ff83ed097a00141fb8dd7014a3e5c3308f8e814b115c1ff83ed097a001401b83f716ea375c01c808707da12f422b83f7014a3e7c7d0818d298e201c40788690faa22c47ee40a59bae021c1f684bd07ee02947d194c7100e21a444883db0a7642e2052c6611bad00de1ff845707da12f400283f7006e39ac6eb86611cc500de04383ed097a115c1fb80371b6e36c46d98db90962029443d8877112a21ac5ab8009020e23e46d640a587ee36dc22b8db3096236c41f683d7081a041c6d64037810e0fb425e845707ee00dc7338e331cb2397c36d855d25fe23d443481f7020e391a01bc037010e115c1fb83ed031a02947168e2f132e135c08c9003049a224c3e68879015a109c1eb40a5831a021c1f684bd08ae198473086db014a0e0c43f40a588ae0fb425e8e611caa07dc0838e44800b0fdc1fd80051aae352c69a81fd1aaa35646a8855d25fe196c052400587f600146eb8da517ea369a002c3f707f615ac0998d431b82350469f86db0cb612c497f88f511fa22444088441000a23b2099c3f707f604cc3d7880d119a) (ReplayFast.packedGroup 6 0x502c08685ef001610aca6886c0803b02bc00e890700ae2af408685ef0052035c52b803929a22c0a01cc6390a2a10ac0f08a9b04321bac2968ae28053007402b8abd160e2b5c358810d0bde000429f81e9007207942158145019a06d406a838715fa2bfc9e4847f0776487a00ec50100ae2af400e8b05001a007c867401d803a267c0868057157a03e45838ad70d6217bc1bc86390f1a13f406f91eb043e0424360831f00521254353815f047228ba014ca5701ae1ac44d289a922c600a445d88b9117a20e43fa8fc5020206c40da80cf01a203d418094790586045c571819522364da2084c79d21d9037e31c8a5701ae26944d4810d054e2bf40fa84f50c36056406a8495094604048ef8aff0fba1f643f085df0bca04fc44d8881118e23c43df847d09c6059c20a401d80ae2af408680010b7e037c00e40f981421e0c4b68a9a81bf03b410c8371107a0bb201cc10d0bde145458389070f0a015c55e803903d2043400084ef27de479c04b909920ca02845c889f3160a16e40768afc80af015c057cb05012f007c040c00d0c9900e659e803903d204342f781e50002028406280b9245a0c54039849509ed015e30e80570a7e51640408501160204342f781e5160e2b5c3588379120e2cf427586e12579020608685ef085607940f484ef27de479c83280a102ea45644cf40578c3a2c1c3c6863915ae1ac44d289a9021a17bc1bc80d714ae02bc571805715360d5c0408907012e2c0406f86c1063e04e48b440978e0e05ac04b40df8fb6061439084e1183e09242638afd079e0564a21405794ae04342f780d7160e015c06f890704622d248a58afd1602307c58140df821a17bc5838057015e2b8c1ad912f0d82306c49884cb0bb623aa057ca57021a17bc06b861d160e1e3431c8ad70d620de40b480970e122c24057899f17fe44bc18f40af86f204342f78ad7160e1ac43c6861d01ae295c0b480970e122c94584409781a6232c53b883105ea244a040c081021a00042df8219279a251c2fa857102110206086800106420f5484740578f0602a4495403b801a184c0868397003b44bc153400d803a00ec9e983f507e200342c5800b007600743148421290626b49e9860b0ca21e6c1e7916f021a176c1ee8551034a03e46bc403b801a22cc006858b001647e4953860b021a00042fb8a29240a180c0d48a2f012e04a416e892d021a002c305800d0b1647e49539205145e19f451481a9012e2dc43598785003a18e42ed83d3061e0e2c42888cf0e661ce4383870909964004378911907da0fd401d400d8c164944005801d00ae0fd49e983fd023a0e9c050801f001a181c24a810d0bb602bc04691fb22e6037c9ad808081bf04348fd9173001600741fa93d30c0e025c021811d000218ac3828181129625d42a940af823a0952040c0af0d66025c1de8b710102078ca32884f10a2413441282891306109c1368b151582446412586f08103288450e80df141d015e24a8057232e45cc005801d0c0e04342ed8a3909960fc4277937b27a6400419c80af03da1aca01dcd691d9a00ec0404057803e180c086800100ae1e9c08f9177037a0484820842c8243015c08f9177037a003420083cf0b6a00dc3d3801d2926181c00f8399132204345f981a50036113c17e889f0a0a25e44f8411f89e6015a06bc1dd03c6295a02bc01f001600743038495021a176c02b84cb07e24f4c29380af0d660d349288b711436261484f885710a22c5c51087e1104a0354054891b05920d2a02bd251021a035c000831100ad035e00f877b287a015e006801f092a015c1a9936301ad015e303801d080218e402b8551023d03e64c880f907ca02a4234411f9dfe35e479c84131e11015e303800b132204342ed83dd0a4e0f4c05786b316e2481450d91830d620c3c5c68851217619f44128a21069602a4124836906562f42006c60707da180c1fb809d07f6007c0068ab5021a0004123845708ca33ac16d82d3147231a402b400d803e002c44f801d0c0e0fb49e9860307ee02741fd85f7021a11348b79481012e1acc5b89205048e115c23289ff095e0a1c5e0897d18321b6c33f927705b6003469640e18dfa28bc41b409d809a0452036c73d06c1007600e949100da007c1224097813a1aca036c01d262201b495784810b3e4d2200ec01d012e007c8e382350b460434000811f0c0a17e435b89ef01c216c208fc06d003a025c2d18485238e043400086030bee27bc94e89c501da479408f808e812f007c04b823e823f05f4183411580e6069a04bc62900da007400f810d00ca0004022804d113e055c0aa8061022a048422a860b00da047404b4115822a00748f5804500da007c086806502aa18a4000815700c2008ca4f889f29061dec3038c2b164220ac08f86830c16236c1d64115803a0114036810d00ca0554314800102ae01840268607024618a416f81110ef6086416d82d1023a06843bf8dc31dc22d4c779401d803e091430582550af6471c03785a3003e18a40868001022a227c10d85f701ae229c4f782d5253a00748f2411584aa15ec03691c709064f5c2d1801f0bee035c44f8987253a271416d91e51006132433d410780fe4dec4c8809f8c663ea204ec9f5015d01b603691c7020d01b604e830b0b1601b40868001045e401c8068679013e155c2e789f70cd5027e2bd857705d9)) (q (ReplayFast.packedGroup 6 0x245c1ec861f055901c6a68812101e20a9c27380711672279c0908b3101f2272c4e7817b223629a40cb8af080e301c41c68b0480e30e240388339024653744c7412380e20ce41c494dd0bc6022e5928aaa80e3279c0908b3101f24fdc88384cb0116048c59c83dd1972110c03884d08247022c0908b3103ca1e5c7dc8857117e279c07c916902f629a2045c121166207943cb8fb910ae1f8445f89e701f22c648bd80a101162ce48b489e114d1022e2808b31024207943cb8fb910ae1f8458c917b0142279c07c910709964fdc3fe8613053a26ec0458405076e0ee41f1815081f303c407c92548243043451140f981e2139c9c083dd23b611144448cb90e2a13c422180f8823f0ce43d2898e823b3cfc7a087291e71044e6dd8dd30a1236fa085cb3114d2284c59c41098c7649ea083c9f9085629a2080c00912b50016006800481bf3ecc8898b7305b624f423d8ec71ace09f474840d780fe1c3205ac1870ba501c60868001071201c453480b5068e0cf44c78aab15e2184c39340b596620e246019107092a132c2698b390d360d7a038c3890ea214040f48af11672057419f8c03092a04ca001c013012e007408681471e8a01c40018a871556281c54d812f06a6008405a833905da0b8c0bf82cb059a08fc1239409121608b403f8786816b078c06985b31f71000e00e8147021a01c40098097000602d40c380df160e2af45828a170f062b8c3c6861d01a6035c16582e305d20ce41ad867d161203f48f0823116020c7c57e84e12235037e05a8003003a051c08680710026025c01093cb06a6037c55d89fd1429037e9e581df068e3ee442a88e705960b8c174835b02fe091c03990791446283c7e98a26816b000c00e8147021a01c405a8013012e040406f80212796041c53489f9149a0b2c26082e3043e0d6c95d85e714d9041e06f94590a024df45778953020d037e3238a56800700740a3810d00e2004c04b831701ea037c0808109160e2c1452b80030a022c22084c013012e043400e814700e20c5c07a80df0202092c010810702121474a2c807314d227e40f181128213008404b8a2116620af40f180730225041e08681e727ee209c24a885702be46c43f0807303d23efc4fc41019482516401c8ac681bf043404b801d01be2b2455e8a0f00424f2c83c85bd00e6147456340df821a025c06f8b05144600849e589fc81bf043404b80df160e285c0018bff063e44bc58440df8c3a092c01081df246230ec42785a7209a08fc10f82aa816b1c0c3b78013012e007408681472012262c10f80b5150e2aac5038aad153604bc1bf861d122600844e9882d00e61d8c36a80de816b004c3b7801d131625640a3810d00e2025c8a480b512aa0b7475340b5812e004c381876f003a262c083810d028e01c44ac80f5016a4524166900926c60bb40808fb301821b6c36e94151d4208e408c85231a3640fc4af89f301b21c540e585351c39041e5838b37159606ac57941018ede0bb48a482cd028e4de43b885cd0fee1854472832903d2425431781a3082e242a05ac76f13164d8c08687710eca370c6d48dbd04ea09dc6ea83fd0fee002c8768445124901c600e8071020202d407a898b059613043b78235213a0cca080c01d012e0b6c184900d060a1ddc8e382350a46147421082a6816b007404b80010202370c77780b5046a057c28e909507021b6c77982df08ca3ae4a148ee0816b0bbc8568e7905be3bcc05a855d0db60cec690410187a208dc2ba8ba0816b0bbc11d8235245e02d207acfa90a02254a05ac0e31dde3b8c73c8ee10216370a038c013012e000400e8a871556281c5568a9b025e0d4c10e80d303c6008403880b505960b3416f82db145e125406f8073121601f40478103011a041c89840df9536147484a94090c4902d6182823502be427428e9095092a136c3124013803a089c08682a5012e015c00e831b044e052c0a380b503ea1ddc06f801300b6143a06fc2270296242c28e4039807200741138515015f025c043c10d00af47ac15340398a2a0ef404b801d15922af4565810d0042283c01c946527ee215424a80570dc2239c80386b509c610d42218a4119da2b1201cc10d141e051c19c8039212a268c84c80730a6100e655e803914820d1c19e8a87078a2aea02bcac31595008600e8147021a53441a9809724aa015c4c59351059613043b78777238e089ca2d8421004253849d54057a9a2043404b921524aa00740a383bd015e079c06f8a15144603d4513833f0e123ee442b8851117e233c02b89f915aa021c07680ef289e283a07ac10d14464d8c92a8353000214044fc8b2509fa03bc07a87030e1e287c1ee91db0a2203e6887877481eb06ac63a8a0f04922f3c15f40df88562bc406f94ad28ca2ce419e850114d1037e215814710ae214445f88cf01be2ce419f870900ae29a433b8ad509fe01cc066836b0142517206fc42b021a2c9427e80ef06e629a43fe86a3131210e459540afa6c6043492a835300020ef45108aef166202bc10c8be5158e187407a884f209a244c10f900901be1aac3b3876f0eee0f441a8837b166a0dc455840f5821a288481294ad14ce140459a40df821a0004804814b04864d3c8d3890a815f2cc45778a2124aa03bca45884f209a47a40a6405789a61edc39b403982da00844c8402980e6057a00ec01d012e) (ReplayFast.packedGroup 6 0x2862089c9e710e5042e4f389b68213043410b40fd93ce1a1a07dc10d143503e64f38a5a81eb279c5fb40f193ce1a32072c9e70e31038e4f386ba81c3279c0a740df821a4caa065c10d23f5029e0868b40813f0434329402d93ce00b2040c10d140101c60868a1680c30434513405d821a284202dc10d140d015e0868a1e809b04345074045821a288201bc10d1449000603881550df20114026800b01c60434153840b00ae0004038803708c2018411d815502ae08d4050801d1ad23b6c766943b0c76217476e886907e2016c0d6404d80e2055411a82db06090116071810d054e102c022800100e200dc2308061047608d49bd80e1009a30841778e79079a3b8a02bc4ab00e101369bd8c21013d011627e8036800301c4086808d01c600dc030807d047605540ab8045046a086406583fd033e00048d294590142002c02b80a71f5900de11d808100fa01c40aa8157008a08d4086800101be03d42248037009a3cec170805b168e09e41c2404d806e08d4740823b1e72039402680f514060424005403781ca0434038804d01ea037c11d8001006e03e41708b47080e03c4227805c81f3037c17080f5006e375469b810d008a01f40008449168e370c1428384806f03d406f82e1168e0434022807d0002112400594d114de0ae43098037072d016e086805b051a527a072c10d008a01f402680f50002112406f8eff1b8a0b84072811705be3aea072cdc51ada06340388a0302aa055c11a810d1dc204ac3f487d125f23a5c02d821909f63c0c072949e81eb037c038804505c2426410c80ac81e300fc09687eb10c64b7482c8f3e81bf013406f80f11b823b7c766810d000201c4046868b121503c603884ab021a000403880df011a242c0268061046a03c4093846e81e342b400e40df809a01840388235081215ec25484a1095611bc08682a70812000420085cf07ba2e84958801d0575024e10c800280c308ec0388045046a48f41cc908b0f3e086409282db05c2018407880ad009a024a056c10d011a032a049c2bb0aa202b2030c07102ae055410c923d046a04341cc925100ae124415382e105b60494845879f0ed201f4022800108c2024c0308ff108362e6c6159293289a100a049c09307e2037c077800a81e3422c3b2807100fa01140868001103e122c227844b2805038e11d808080e308ec10c804501e203d40c9923d00fa08d403880e281eb01f40868001062a172a071c0e31b8639e47778ecb1dd63b8401f830c80e30114086899109b63ea461c82df0c66000c4f4807081e7151c1e581ea81e308d416d82e1009a08ec51780f11b823b3475b93131dbd03c626180f1007e044c6eb40f181e2374c7418f410cea3b12078c0f1061a126c74340f19286373a056c0ad1e71038611a810d0476020402b800b00ca0114917923d009a000404f8c210b9607a45c891a50192029e28d80f501dd027e6e18ee1007e029a01bc235021a08ec0268065008a48f49178a03014e172c040912f00ae038430984fd006e027a070c04d167d029e7778e791d963b842c491bf0d9e0072051c4d9238e08fa050c097001d022e31d800e80e308640708d68801f022c007839303e6022a007c0a10116043451180a3011607cc0868a23067201c459580a114d205ac00794d116620d9c59c810b075e1e244d0849509a219f40ae847081470d8c3fe40a18142140459c40a1a9a22cc40508aab0116003c0388b2b099a05e4578834306ca3bb2050d0850117022c03880a7184e028405140a7a9a22cc40388b2b167213340868a23160a1e5c0f3800f014e0ce4a328199213e215c33e8495109a0d642358af1086a4d82053cb05001e029c1a490651555029ea688b3100e22cac26680a7160a079c0078199213e038c33e849508e1029e04594d116622c14007807116562ce426680f10146029c84f849513b503c6a688b3100e22cac59c84cd160a279c0508c2701922aac1a4909f092a056a053c33926f5028ea688b3100e22cac59c84cd160a079c0078a69131e15a48b683cf1981022e280810d144653445988b050f2e01c45958a69286e05ac4ee808a801f0434a688b311446079427e8b390f12132c0388b2b09fe29a40b5800f160a309c4c789dd0ad2028c8b68199220e17142b18427203621f41ec400f80e22cac27f8a6902d653445988a2303ca13f459c87890996272c4e7800b24aa003c55587fd069a523ca2580fd14261fcc3fc85e90bc21254450912915f60f3c21a865b083e2b243568137023611dc078843f1646226444a8493256a123c0a0853d07762cdc35582210c421b642c8400fa9a213f459c8a2309fe29a4005925500e22cac0b58b3103ca1e242658271014e2b24007837f01a603cc8948afb01f203f41048a1319de158c32d811b08ee406c44b843e81f313f45348b39068a2bc406d8adf29a22cc40388b2b03e6047c59b83af03e22c8a079c1e5114a22a47e287f101f604dc0399166814f45f420f90f115e20f3c124834502e5003ea688b3109fe29a427e8b3914460794005842704e2028c05380f31592003c39b80f91732134207cc1f3075d03c609d91cd15bd003e1bf8071165613fc534816b29a22cc427e8b390f12132c4e589cf116e22e482688a10f7e233c8948afb023610d4007813d02762c8c56f885f094241cc9a79038801f06bc007942d10fe))) (q (q (ReplayFast.packedGroup 6 0x475a073c00d26fd038e0068a3a817f00344aa40b1801a02fa04ec00d289902668ba88d680df15340b3406d851e053a031c0e90ea90166980800e80771cf401d404f88562b440b7404583fe0eaa01dc693029a00ea015c399001d009e215802728fd003e031800d008a003c0b0856f009d003e0158063001a0114007857726fe2554272804f836e27dc02c400f809e00ac37e800f0dee0912027c02b0dfa018c022800d001e5134262402b801a002c0c28063001a003c0158045289a4efc076841903820724443813f00d61b2c02788d10f5a2f740d9800b01de031c0739209039e0c240978945048e010c0fb404f8056018c0068045289a003c9df80ed026a15ec2bc8577027e07040e4806b01ce4824443800b128a24dc077812f008601b2015c00f00c6011409f9491009e01642bb802a809f003c09f949100c6011400680c7001603bc02c85410aee15ec176804f07fa0fc449b8945083e0ba49ab806d97d225ec24d898080b3003430a937f1265013e063800f027e471c9eb949108de15dc052402b801a05da007c04f00c6011400681b700160ad40bf80ef0c2a15dc2bd800f07ea0fc44c08be900561b6c0c2934306d61082007c063008a031c00681b702fe18542bb8177092a15ec007921f0016106c56d9343013a00844a2404f80c600340db80c7009e037409091a7025201b2027c00d009e06dc031804500160ad40bf86150ab215dc2bd898112f62fa401584bf0db60ecc0c288672686204420d88ed07ba0fc4150405781320c1a027c063146a018c00680ef155601142ed8aaf00b62aa40db81e509a6487c757861d150d01160228063001a013c481805f145600340db8045009e4f1c2b68190809f04fc02b806f00020bb40378001001a06dc02c921f0bf6183402280630e7e1d1402780c7016203260df812c816341140008003128901be00681b700b2487c09f85fb0c1a01bc39f874506c202c421081130392070403540b180de1cfc09f874506c20ce402c908b0161031e002800a8163185c006800f036e487c022850100c6176c0af8381180212540ed809d018e50cc2d5800500423b3468f88d91d9d01be00681b700b2487c09f805709fa17ec30680450a02018c5ed9181084207249ae912721123ea47778ecb1de60f0477640598bf6183409f91c70246018c280800d036e01643fb806f001613f4280800d168e041c533406f8342223c036c109048d016609f806f238e27bc0d340578c1a018c006874905f212ec33781b70c6a056453d88ae808b1e64022813f0c1a17ec058806d02750116031800d029605a402c81b70c6a13f40b9813d0672185c24a85a70a02176c00780c7208e0d540ed81bd224e011431e8479020e10ac2678056808b01145638b2915de474c55440c7813a4e3407d93f914cd027654d8abd00e202f4581409b863e01c2031c21900c6026c09f805f05d9026e03181a50432026c071800d06e20d5c1b187ad047a04fc04e848d00be0db417484e70a95018e0d282190136038c00686110bea0274031811501f208ac09382ed05c62ba422c80c709be0a6c16c825d02f9031e309821904e2031c06483f50256216a093c11501f208ac2ce82190136003430885f500c6184c2ff81a506ae0d8c3d689f1124a06dc1ee8126822b086404d800d0c2217d403181a50a9208cc2d8829121e206da04dc0e3001a06dc2ff86110432026c09f815b048e045409383f507ba0fc4a318198824f107c175945b083627bc94e409b8bfe03d432a805f04321b3c138800b000a40fc0c082990136049c52c418180be183a093d25f0d0a432470a40e3824e17fc0af800101c6017c03f807d11c200340db818f01ed038e0af8001001a06dc09386fd01c60fb40c040e3824e38ec00681b701c60fc40dd40e3824e003430885ff01c61bfc0af8001036e476c0cc80c903110666309827110b5049e3088127027e15b400690c702ea0662093c1a5001a184c0d487ad024e066490f81ab0ee24dd410c804e8357003430981a90f5a069419681278bfe52448e3806f0b46049c0d3841101f1069e31a93b6834b17fc30886c4833300340db418b81920a0209fc23f0002091208dc1991ba503c662a825f13c501460e88dc0803f011c11c857300a208ec00f91eb01e20f4416390c7161e062c2e081a707c229c409f811b02ea115c0d28132834f03c4028801f07d103fe6e885a11af103c62b98051095607144fb80f101fe18b47f840ff81fe03d426c9373084503c62db84ab07be0f8407a80f10a6e05f20d2c9b901de002a0d1c37f01a61fc20d0c88f0195066658f800a832f0ac44f5404187ce010412b410d95ee3c0a083c10d020d00160868004831f279c0c74195821a1e020c5c9e703ad035e4f380d6830b043490a40a593ce0292047c9e7011d0606086818a82ff279c2d6417d93ce242a0bdc9e706a105e6086852c82eb279c2e4417393ce0d7a0b4c9e7077d01664f3805882cf279c300415b93ce30120acc10d072d05460868af88163279c058414f821a22d20a6c9e71155052e4f38560828b279c54940ef821a03ba0a0c9e7173904fe4f38644827b279c114413b93ce1f02099c9e7185504be4f3886e825b279c414412b93ce222a094c9e70a0d049e4f388468247279c3714121821a2e6a05bc9e7016d047e4f3877481bb043406e411b93ce) (ReplayFast.packedGroup 6 0x2452015c11504e200ac48a827f001e15dc44680f880571a9c1388085001e00ac3a480bf01620b74a2c837703260cda042c071007901ee70782831acd01c601485e70141018670e82771d3d012e025808c80a750c4707404fa3120b0417440298052534459a4029805212ac0148061014210ac029804f0ea22e645849107021e2a52027c06102be01cc05080531f9200a453680a91732013a029c15f0052132c5cb801f1625013e55780a10f26018421581e50a2a27644ea8b09220e0ce40b6815b02262b32014cb3b005201c424a831d02a6401c2218b2f00a6405c5364029967600a400e81f3252a2abc1c981f300c2028419c836514da013c886402995c22cec05080610856079428a807b159a00a4584807701da07cc0449163010a22f40da81371f8a040c0ec80732139022624a947d063900a603d8acd16761ac403081e50a2a053c4298839005206d406a82ff188a2c72014c061014210ac1d184950f2600a4919407b967602843c980610856079428a89d913aa1874069807b1612053c919897f136a23cc900884f0b5216ac13e904d108602cc157407b967601ec24a831d0292406203dc0a10c3a1ac41be879300c210ac0f289d913aa458c09680bd165a22ec45b85a90b56240446386e50b86196480f407180c202842158b3b22c6230c42c88b7209a079403d903b025a2c242d388ff159a034c03882ae80f70184050842b1676458c45e88e7116e413404480d3055e01ec0b84089959a23fc01c40858d620184050842b22c622ec41c851505fe087c057404f80c2079428a80a114da154405483af164e0c74095804f0776033406a93f31639014e0c380a10f26018421589d913aa133c8cf88bb117222f444d87f51f8a014c054910d06623f241d08341097201cc01880cf01a2036c570867122ce2cec0a4831d164e059421b924080a70184050842b0f26467c46188590a2a27644ea8aaf00a62b3403b863501da450457a90250125014e2158793233e22f44738fc5116e210c82688c302d6133c0f2861d01a6068c157906303aa022492c92bd00a616242ad808481274a54584407b8b4e01c610f813e80d7055c040842b1511016e00c82468077091c005800f0732006401d9077012612b4007403b818e003c1cc80710076347c76d8ecd0abe01ea01dc4a700410066122800b0432046c00783fb0af603a41cc803b07fa016c00783990af603a400c80490432037c064809d02de067405c90cb00d61d9c07040c987fa003c280873f0e8a03743b6852b046617ec064405b801e0e6428a805b094e000c68f8edb1d9a370476c843b1dbe497439684dc80b73bbc7658ee109f2126c779403b84320fd42bd800f05be0b841fe832f0076038c04e849d023e2a54073805a823705dc050803d001612dc08d863b1e0215944ad800916a63d0406c84591e5505de232808c812f03bc005405b812e016a043c097010d026e04b809a82e7025c289416f812e163a0b3c09708e9058604b819482bb025c0c2415b812e05e20acc0970be9055e04b8aaa81df025c077414f812e0e420a6c0970c6d050e04b93d0816b025c9ba40a7812e1eb2052c097159d023e5308e16811b001c517814d00e60294045820d011a031c49a92f1101a20fc18982ef0dfa01f411f8097018e24d4023800b014e069c21780f6811b025c0038a2f0dfa031c01e8dd30b36002a003c14d011a0edc003408d829a053c047808d02f9023e0a7814d011e025c04580c7016a08342748142829f022c0638935085d050e14f8143155502d6045820d029a031c49a8dd3029e09c45599415015a02d4047414f81163d046e9890f08ae3caa0a6c08b0297083412341438016001408ec63b0079022e04b800b0116388c08a80c7007a30540008d2d1e82118422b8dd3023a3ce47958031108a2d9476282db1ddd022e002808b007901e604b808b001501de04b81b680ab0004682403f88160f2201ec14300ee3cd46ea803d1a5e3b74018814b1e0600fc43387cb257201e4785800900aa2d4c7428f4301d63cfc49d93d701b23cb20a5cdd5007a34bc018814b1e7e08dc22b8e851e5a01540e9414b8b4e00f422b84650631050e03b8f35007a3894123803d1a5e375407581cb1e8501de191803d8002389403b8dd5003e3cfc0008e25007a07e476e94c7101a20fc0a18f3508ca055c130815d13a20c4c1c482ef0039050e0008e25003e3cfc6ea8edd298e20243d9880d107e203c3f681f9007a1b849678c4f06263cb478582ef08be060c09f403f9e06375401f83b51e8603ac79f893b076504f62ba84308277165c1e8817a82730a2c28c4135818e003c09a813907e2525a09cc00f09e6100209ac00f07fa525a073c00f07fa525c138857701ce02fc00783fd0fbe13940018eca80b72aac551842900b5029600580a51a3e007c76d863b014102960638edc80cb019422f857d13ee1b1c0528bc481d3003c89780e8825f16dc35e86fe81670154042c5c7010a00bc03c94790f861f1c40d880501660b14129412d983a14a43af86e6825710ac24b86af08fe06d4027412986e2049a043d307010e4e82093c69b0f3205a4127412382860b5a08ac00102bd044e09c852081e30d5c07840ad808602b2010c3890041023e0aa808e801b00340b0410780562a62037c54100dd03ee0068c3681f3003497a40e9801a)) (q (ReplayFast.packedGroup 6 0x8c1ab800280472b1c00d802b005e00fa004cac7004600243d2802780362af2001c0010005008e563801b004600fc0178abe80471e940188ac68037534400d8035158d006e01186cf01420004026802700362902013c02300022a1c15b87510005008e56384ad0046009c3d1812f0a0603c40de91a8804f02840138029225e2b1a017d12f001e1f4c01a402795760cfc011800100160134a568429109e2b044218c1f158a009c89b8a410492062a013c70918ea08042b440038052000c01380a100562aec384804d085600bc51f834509a645a445b88b90432210c467804f0cfa41d2017d49d1481009e01380038a2a00ac001827b151a0204035803f127e441c0178495099628d42a28188806b010c0188035009200e4022803e807300e4026803b0d3900e6026842b006a1404018849502be00e45208abd1b8201cc60b818d06e90126001804586e2183a021c6a7006900ee0188038806b00240144031a52a0e54004800115190026004804c804f14540078ca2801300c40528009006a0dbc01380b702aa2b5201ac001151500c6018800903ca028401a802728fe230c42c803b157a2d9ca56838f061e2a0455c80c315a900fe0008a84807707a40a389a31fe500d624a86b51585009e06689f70a461254039802680630494004ca4101420024a4e8abc805f00040ab949d150900260009295005e07cc269851502ae01ac4b1905b001222dc45c8843119e00c482f8a828063134c3c48709068a2464425843323121cd43988820805f02948a58a8a805b036c1a7800f04324f844de81070eca1da482f81bd03820ccc168807708424a74960894680574a54011c001150d006ea4e8a8700362b2a00fc2a52551006e0948028800b006c2b9801f088e147c002801f0479006e00f93b9002b000404b4005800a046437b809c800b002c2b98119013a08dc07582e905da005400c8001000a0a7c98080ee802b03ac2cc832500d200540a684b2802b05a42ea80e50fc5004604a8056801b103c34780a6801316a430c8f468007055c000c0010022000c254800f007a272400d8ae500f6045c00a80090ab20edc00640158006000400884a9001e00f400d8ae500f601dc20589c91f66005413880ed14e24d741e88ab324d20894232808a8013000c00080110952003c13880091f66128403b802f002a0c1c0ac401b8006000400884a9001e3ecc03b84a104e2021c031803104d2006c04a80f2802b000c044400da14e2732001c02b0006004413884ab094201dc3698cbf07a20034008800304e2128401580770da632fc2a68091005a0024018802308de446c229801500d900c60318266805f071c1938062805b004413880090046000c015807701d6118c22c802d02a2016a016c19b03d21d3406281d9026603b41928098801b000c0088009020a010c02d4003804609c4001803d00220004006895f0aca00b422c80d900c100b61388003007a0034000802312be03042b28937002200ac250807708160ed442e886710d220443d78e0719b238641f983dd1336145c9588729108a383a015c4a90021008e008801988ca012a008c009000209c40158003007a057c0218011003200b40488023003e01e4a0a402384e200ac001803d02be010c0048011003200b4048800d00020e94750893712be15941d988670fde4b940118725005e030416e8052805f1b7487a402384e200ac00180848033008c07e8120801b00041394009801a057c0008009001a2454753809104e20d74065400d801a00040048ea7122a09c4280815105da03ac02d400d810a0026138800f000612a40154003801e51641fe9497225e02b4006803a8003000c003800904e20b844b389690092027c048800102810026000800700060024046858100962484291808912ce115c25482c705b6051403b400982be53440018ecd213a3b7c6e08007007a01dc23d80711d6e449c25092b126a5001ea68800e8007000400193b9001d000e000800700060b6c170804b005e00f40048f051d76348c2b1803100321d1c77f4019800e000c16d82e10096045401780091a4600c475d811704e2067c1f981091dee020c1cf80451cf608dc00c4009800e000c16d82e1009600bc004803c805f0b84024803d04e234146e28dd71b7e00d41cd85650406197400b8dd1033e0fcc08280dd0212002c6088dc90106416442e8869048220141ec8dc70b0a00fa004c565214e002408b895b1a39000e01e827100e2049c0014007807a0224003827100e2000e8c08002800f022401580510002001c17384a90a4601dc05a8420800f000401782e1000d0146000802f0aea15fc003402f805e01cc02a402f85b600f402e8dd305c2014401780671bad017616d8dbf011204f46dd90ad05e234145bb805c800f00bc00382db0125001e017803d0056001c34080751af6126c6bf40758762219c1c180a900e9024e68e847b1a6100be01e8c150056001c4e68d231e0235b4782802f05b61b6c75d925b11f61fb49728dc4811312ac01540678ac600ac03388fb10ca0ec41d9803519f5019e2b1925b0a66298c39484551d8500ae09a803d00e20224033811501262734015808d013b007c0af40938112019c01e802b022a3ec42b18725097e0ecc43188cd0a660224033803d022a00ac7d892270dba28f2033c00f0e96019a044c115026a) (q (ReplayFast.packedGroup 5 0xec0208937005e002c000802b076621744348011006604045a9401184720fcc00d800d19b225bc205931d001d001e00180050012001c0b381630082009c0198b5f0015001e004823905da0d5c1e88005000e0a7c2018011003e04c44918044800309c4020802f007a00e400080170a764052001c043001200c409f8247043e01cc94a80a10006007430e8019007e46c437081f5006e2c1c0ae89d2803302840218019023a002a004c2190012009400286a1162600840af4009843200ec0948029004a001402086cf0dda1bd4075802f283a195432d80f5001212d401e8455000100965cb821902ee010c01d86cf00822fac49b91bf21aa4c9429c858710ba006c0078891238e4f5c2398025001100b601d8035241e0102009c2a50059000600090d68007004c0014045815e000a021c0011c4501060008e14807f000470f403b800236a201cc0011c4100d60008e0e80670004687403180023842017c0011c4d00ae0008e06804f00046a3401b800237e2007c0011c2d00360008e1880133874000c20d0012091c0028001001a0104107880f10ca00245da8d22801b009c00d805f001a0834172800f225e15bc07d800500660004107880f0f920834004823d0066003445792b9011d009e019820d00120034174823d0002083c40787c9005e009c95c802b22be3dd40188f76805f003410682e9001208f401780270ace00cc000820f101e21943e492b921aa006c77a8031801a471c8068009041a098c0b9402f8002456c6e28027841a009a015c009041a19ca006c20d001a009e0028009048d006e004814a803312a4007400d8012003410680ab048d003610682ed05ba00048ad80091b8a3c140e58d228013534400080970036003400483ef003202342be80650d2a05d403b4009801a02ec00d817d0222003c106869700110036007801b041a0a7c151800d008e009c12c808d0afa119422f82dd0d2a048c550946a804f003c1518357161a4fa414f8001255201dc046846508be119c0c980ff226a1542006c00f041a4fa4083829f0036009c12d802b003604fc11582b3001a1aa44f1402b801e0a7c2c182e904b204fc0be82d5032d009e007820d1361008e5a682f708d9006e00d86a1041a006c002802109562c4a010c2e900fe08e498085bb00b2000401084a50146002c0b080ef23d601bc8d3820b07e632da010c2e900fe01f44708005001605848bc80f68037001401081f50ec2006c07589f701ae13cc87686df0eca282a010c0050016000410680ef252a026c0108944803700142548a728013083449b8001042641b4573400380060e640134003958e006c015803f0012) (ReplayFast.packedGroup 2 0x14d1002a08640048271000600141e8800102e6050c02f85710472002c09d94a9021a00b401d80410036003c2b282dd21aa26f493983a910ba042c3d88fcf003a4bf41118a7d0026007c00640018006001400082e905da0d5c0af8239004500060038003000a0bb414c81630272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30151 : (runProg 6 (evenMask 217) (s30151,get4 s30151 0) p30151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4784,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6226,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2790,(R Z7181 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3680,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1094,Z5314,Z1094,Z1094⟩,⟨Z2217,Z6408,Z2217,Z2217⟩,⟨(R Z2986 u42 42),(R (R Z7316 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z377 u24 24),Z3860,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1367,(R (R Z5712 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u102 Z2394 102),Z6730,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3123 u92 92),(R (R Z7528 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4426,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6971 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3263 127),Z7805,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4864 u36 36) u100 100),Z935,Z935⟩,⟨(R Z2028 u104 104),Z6284,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z7211 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R Z1126 u88 88),Z5372,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6520,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7406 u24 24) u88 88),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3931,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R (R Z5775 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2478,(R (R Z6795 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3166 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4506,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6100,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7021 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),Z7841,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3586,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5092 u36 36) u100 100),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z2108 u42 42),(R (R Z6352 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2883 u24 24),Z7257,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,(R (R Z5465 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2342,Z6595,Z2342,Z2342⟩,⟨(R u127 Z3051 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4128,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1508,Z5833,Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z6897 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3213,(R (R Z7565 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4568 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R (R Z6144 u74 74) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z2700,Z2700⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1059,(R (R Z5149 u36 36) u100 100),Z1059,Z1059⟩,⟨(R u106 Z2173 106),(R (R Z6378 u24 24) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2927 49),Z7280,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1332 90),(R (R Z5616 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u102 Z2376 102),Z6660,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3091,(R (R Z7512 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4188,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1536,Z5990,Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6933,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3244 63),(R Z7687 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4638,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),Z6196,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2762,(R Z7137 u74 74),Z2762,Z2762⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4795,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6235,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2794,(R Z7190 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z211 1),Z3689,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),Z5323,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2230,Z6439,Z2230,Z2230⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7346 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1390 u92 92),(R (R Z5716 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6738 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3128 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R Z6978 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R Z7818 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z949 84),Z4881,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2040,(R Z6303 u92 92),Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R Z7220 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨(R Z1150 u24 24),(R (R Z5378 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6536,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7410 u24 24) u88 88),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R Z455 u74 74),Z3998,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1483,(R (R Z5779 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2503,(R (R Z6800 u24 24) u88 88),Z2503,Z2503⟩,⟨Z3194,(R (R Z7553 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4515 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6112 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2652,Z2652⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5126,Z1023,Z1023⟩,⟨(R u106 Z2115 106),(R (R Z6362 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2906 u104 104),Z7264,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3771,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1260 u26 26),(R (R Z5470 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,Z6612,Z2347,Z2347⟩,⟨(R u127 Z3062 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1515,Z5864,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6904,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3221,Z7602,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4576 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z6163 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,(R (R Z5154 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6387 u24 24) u88 88),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u113 Z2940 113),Z7288,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5661,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u106 Z2380 106),Z6672,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3099,(R (R Z7516 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4270,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1540,Z5999,Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),Z7719,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4706,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1923,Z6203,Z1923,Z1923⟩,⟨Z2771,(R (R Z7154 u74 74) u104 104),Z2771,Z2771⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4828 u36 36) u100 100),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1989,(R Z6248 u92 92),Z1989,Z1989⟩,⟨(R u102 Z2798 102),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z5342 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2240,(R Z6456 u92 92),Z2240,Z2240⟩,⟨(R u106 Z2997 106),(R (R Z7398 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z5752,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6754,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3151 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,Z4466,Z691,Z691⟩,⟨(R Z1631 u24 24),Z6072,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2619,Z6989,Z2619,Z2619⟩,⟨(R u63 Z3271 63),(R Z7823 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z4900,Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6322 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z7233 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3747,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1167,Z5408,Z1167,Z1167⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z7437 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z4012 u36 36) u100 100),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1495,(R (R Z5783 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,(R (R Z7557 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),Z4534,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6120 u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7046 u74 74) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z1046,Z5135,Z1046,Z1046⟩,⟨Z2125,(R (R Z6368 u24 24) u88 88),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),Z7269,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3793,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),Z5587,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z6624,Z2358,Z2358⟩,⟨Z3079,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z556 79),Z4160,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1528,Z5890,Z1528,Z1528⟩,⟨(R u113 Z2536 113),Z6911,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3226,(R Z7640 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4580 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z6174,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3375⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,⟨Z1076,Z5184,Z1076,Z1076⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z6392 u24 24) u88 88),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u113 Z2952 113),Z7294,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1343,(R (R Z5669 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2384,Z6696,Z2384,Z2384⟩,⟨Z3109,(R (R Z7520 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z632 15),Z4294,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1544 90),(R Z6031 u74 74),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2569 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),Z7729,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4726,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1958 102),Z6210,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2778 u38 38),(R Z7160 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u84 Z901 84) 90),Z4851,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z2016,(R Z6268 u104 104),Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R (R Z7207 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,Z5362,Z1122,Z1122⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6472 u92 92),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u106 Z3003 106),(R (R Z7402 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R Z5765 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2466,Z6760,Z2466,Z2466⟩,⟨(R u127 Z3162 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,Z4482,Z695,Z695⟩,⟨(R (R Z1657 u88 88) u92 92),Z6088,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2624 113),Z7015,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),(R Z7832 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),Z5084,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2099,Z6343,Z2099,Z2099⟩,⟨Z2859,(R Z7241 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),Z3759,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),Z5431,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R Z6574 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3037 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4034,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,(R (R Z5787 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R (R Z6889 u74 74) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3202,(R (R Z7561 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z739 15),Z4550,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6136 u74 74),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2686 84),(R Z7050 u74 74),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1052,Z5144,Z1052,Z1052⟩,⟨(R u106 Z2165 106),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2917 49),(R Z7274 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,(R (R Z5609 u36 36) u100 100),Z1287,Z1287⟩,⟨(R Z2372 u38 38),(R Z6638 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3085,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4178,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u90 Z1532 90),Z5963,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,Z6916,Z2541,Z2541⟩,⟨(R u63 Z3234 63),(R (R Z7669 u92 92) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4587 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R (R Z6180 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,(R (R Z7107 u74 74) u92 92),Z2750,Z2750⟩,Z3392⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3665,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1084,Z5188,Z1084,Z1084⟩,⟨Z2197,(R (R Z6398 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u113 Z2958 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z368,Z3847,Z368,Z368⟩,⟨Z1355,Z5706,Z1355,Z1355⟩,⟨(R u102 Z2388 102),Z6714,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3119 u92 92),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4302,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6040,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),Z7768,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4758 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1968 102),Z6216,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2783,(R (R Z7174 u24 24) u88 88),Z2783,Z2783⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4786,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6227,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2791 102),Z7183,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z194,Z3684,Z194,Z194⟩,⟨Z1095,Z5315,Z1095,Z1095⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7317 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z378 u24 24),Z3861,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R (R Z5713 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2401,(R Z6731 u74 74),Z2401,Z2401⟩,⟨Z3124,(R (R Z7529 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4430 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2593,(R Z6972 u92 92),Z2593,Z2593⟩,⟨Z3264,Z7807,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z4865 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R (R Z7212 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3735,Z249,Z249⟩,⟨(R Z1128 u88 88),(R (R Z5374 u36 36) u100 100),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u76 Z2275 76),Z6523,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u106 Z3008 106),(R (R Z7407 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3971,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5776 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2479,(R (R Z6796 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3175,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z719 u74 74),Z4510,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6102 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z7024,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),Z7850,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5115,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u106 Z2110 106),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2884 u24 24),(R Z7258 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨Z1247,(R (R Z5467 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2343,Z6600,Z2343,Z2343⟩,⟨(R u127 Z3056 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4138,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1509,Z5835,Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z6898 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R (R Z7566 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4570 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z6148 u74 74),Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z5151 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u106 Z2174 106),(R (R Z6380 u24 24) u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2929 49),Z7282,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u92 92),(R (R Z5653 u36 36) u100 100),(R (R u90 (R Z1335 u74 74) 90) u92 92),(R (R u90 (R Z1335 u74 74) 90) u92 92)⟩,⟨Z2377,Z6667,Z2377,Z2377⟩,⟨Z3092,(R (R Z7513 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4255,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u90 Z1537 90),Z5994,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2546 49),(R Z6939 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),(R Z7690 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4646,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z6198,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,(R Z7142 u74 74),Z2764,Z2764⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4797,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z6238 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u102 Z2795 102),Z7194,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨Z2236,Z6443,Z2236,Z2236⟩,⟨Z2992,Z7349,Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1392 u92 92),Z5747,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6740 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3136 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,Z4450,Z688,Z688⟩,⟨(R Z1628 u24 24),Z6062,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2608 49),(R Z6980 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3268 63),(R Z7819 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z4894,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2050,Z6310,Z2050,Z2050⟩,⟨(R u127 Z2841 127),(R Z7230 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z264,Z3742,Z264,Z264⟩,⟨(R Z1151 u24 24),(R (R Z5379 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6544 u104 104),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3018,(R Z7411 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4002,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1491,(R (R Z5780 u36 36) u100 100),Z1491,Z1491⟩,⟨(R Z2504 u104 104),(R (R Z6802 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3195,(R (R Z7554 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4516 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1712,Z1712⟩,⟨Z2658,(R Z7043 u74 74),Z2658,Z2658⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R u106 Z2116 106),(R (R Z6363 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2907 u88 88),(R Z7265 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z294,Z3773,Z294,Z294⟩,⟨(R u90 Z1262 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2348,Z6616,Z2348,Z2348⟩,⟨(R u127 Z3063 127),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4150 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5867,Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z6905 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3223,Z7609,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4577 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z6164 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,(R (R Z5155 u36 36) u100 100),Z1072,Z1072⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z6388 u24 24) u88 88),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u113 Z2943 113),Z7289,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1339 u74 74) 90),Z5662,(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨(R u106 Z2381 106),Z6676,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3100,(R (R Z7517 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4274 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1541,(R Z6002 u104 104),Z1541,Z1541⟩,⟨(R u49 Z2550 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3251 127),Z7724,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),Z6204,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),(R (R Z7155 u74 74) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4838,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1990,Z6256,Z1990,Z1990⟩,⟨(R u102 Z2799 102),(R (R Z7204 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,Z5352,Z1112,Z1112⟩,⟨Z2241,(R Z6460 u92 92),Z2241,Z2241⟩,⟨(R u90 Z2998 90),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5762 u36 36) u100 100),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6756,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3152 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,Z4470,Z692,Z692⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6076 u104 104),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2621 113),Z6991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),(R Z7825 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z4901,Z969,Z969⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6323 u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R Z7234 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3749,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1168,Z5411,Z1168,Z1168⟩,⟨Z2303,Z6566,Z2303,Z2303⟩,⟨(R u63 Z3030 63),(R Z7461 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4018,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1496,(R (R Z5784 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6857,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3199,(R (R Z7558 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z734 15),Z4538,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6124 u74 74) u92 92),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7047 u74 74),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1048,Z5136,Z1048,Z1048⟩,⟨Z2135,(R (R Z6370 u24 24) u88 88),Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u104 104),Z7271,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R (R Z5588 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,Z6628,Z2364,Z2364⟩,⟨Z3080,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,Z5954,Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6912,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3228,(R Z7642 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4584 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,Z6176,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z1081,Z5185,Z1081,Z1081⟩,⟨Z2189,(R (R Z6394 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R Z7295 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z357,Z3832,Z357,Z357⟩,⟨Z1344,(R (R Z5670 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6703,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3111,(R (R Z7521 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z634 15),Z4296,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1545 90),Z6034,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2570 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3255 127),Z7731,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4730,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1959 102),Z6211,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2779 u38 38),(R Z7167 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4855,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1123 u88 88),(R (R Z5363 u36 36) u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6492 u92 92),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u90 Z3004 90),(R (R Z7403 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1464,(R (R Z5766 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2467,(R (R Z6779 u24 24) u88 88),Z2467,Z2467⟩,⟨(R u127 Z3163 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7016 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z7837,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z5086,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2104 u42 42),Z6344,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2871,Z7254,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z283 102),Z3760,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1179 u88 88),(R (R Z5444 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R Z6576 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3045 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4038,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1502,(R (R Z5788 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2518 49),(R Z6893 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3203,(R (R Z7562 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4558 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z6139 u74 74),Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1053,Z5145,Z1053,Z1053⟩,⟨(R u106 Z2167 106),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2920 49),(R Z7276 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3810,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1319 90),(R (R Z5611 u36 36) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6640 u104 104),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3086,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4180,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u90 Z1533 90),Z5970,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),Z6917,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),(R (R Z7671 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,(R (R Z4588 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1896 u38 38),Z6184,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R (R Z7114 u74 74) u92 92),Z2753,Z2753⟩,Z3393⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3666,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1085,Z5189,Z1085,Z1085⟩,⟨Z2198,(R (R Z6399 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2961,(R (R Z7310 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z3848,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,Z5707,Z1356,Z1356⟩,⟨(R u102 Z2389 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3120 u92 92),(R (R Z7525 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4310,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6042,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3259 127),Z7770,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z811,Z4763,Z811,Z811⟩,⟨(R u102 Z1969 102),Z6220,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),Z7175,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4788,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6228,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2792,Z7187,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5316,Z1096,Z1096⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7318 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z379 u24 24),Z3864,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1388 u92 92),(R (R Z5714 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3125 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4432 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6052,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z6975 u92 92) u104 104),Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z7814,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z4866 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2038,(R (R Z6294 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u127 Z2834 127),(R (R Z7213 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z250,Z3738,Z250,Z250⟩,⟨Z1129,(R (R Z5376 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u76 Z2278 76),Z6527,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u90 Z3009 90),(R (R Z7408 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R (R Z5777 u36 36) u100 100),Z1478,Z1478⟩,⟨(R Z2501 u104 104),(R (R Z6798 u24 24) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3177,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4513 u36 36) u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6104 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7026,Z2645,Z2645⟩,⟨(R u127 Z3297 127),Z7851,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5116,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u106 Z2112 106),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2886,Z7259,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1254,(R (R Z5468 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2344,(R Z6604 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3057 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4142,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,Z5836,Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6902,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3218,(R Z7581 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4572 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z6152 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,(R (R Z5152 u36 36) u100 100),Z1069,Z1069⟩,⟨(R u106 Z2176 106),(R (R Z6382 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2930 49),Z7286,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5659,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2378,Z6668,Z2378,Z2378⟩,⟨Z3094,(R (R Z7514 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z618,Z4262,Z618,Z618⟩,⟨(R u90 Z1538 90),Z5996,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),Z6944,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R Z7712 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z6200,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2766,(R Z7149 u74 74),Z2766,Z2766⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z4798,Z864,Z864⟩,⟨Z1978,(R (R Z6240 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u102 Z2796 102),(R Z7195 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,Z5326,Z1109,Z1109⟩,⟨Z2237,Z6444,Z2237,Z2237⟩,⟨(R u106 Z2994 106),(R Z7379 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1393,Z5749,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6741 u74 74) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3137 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,Z4454,Z689,Z689⟩,⟨Z1629,Z6066,Z1629,Z1629⟩,⟨(R u49 Z2609 49),(R Z6981 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),(R Z7821 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z951 84),Z4897,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6312,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7231 u92 92) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3745,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z5380 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u76 Z2287 76),Z6548,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3019 63),(R Z7416 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4006,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1492,(R (R Z5781 u36 36) u100 100),Z1492,Z1492⟩,⟨(R Z2505 u104 104),(R (R Z6803 u24 24) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3196,(R (R Z7555 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4522,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z6115 u24 24) u74 74) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R Z7044 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,(R (R Z5128 u36 36) u100 100),Z1026,Z1026⟩,⟨(R u106 Z2119 106),(R (R Z6364 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7266,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨(R u90 Z1264 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2351,Z6619,Z2351,Z2351⟩,⟨Z3068,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4152 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,Z5869,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6909,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3224,(R Z7638 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4578 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z6168 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1074,(R (R Z5156 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z6390 u24 24) u88 88),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u113 Z2946 113),Z7290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u92 92),(R (R Z5664 u36 36) u100 100),(R (R u90 (R Z1340 u74 74) 90) u92 92),(R (R u90 (R Z1340 u74 74) 90) u92 92)⟩,⟨(R u102 Z2382 102),Z6683,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3105,(R (R Z7518 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4276 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1542,Z6022,Z1542,Z1542⟩,⟨(R u49 Z2551 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3252 127),Z7726,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4714,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z6206 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),(R (R Z7156 u74 74) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4839 u36 36) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2001,Z6260,Z2001,Z2001⟩,⟨Z2801,(R (R Z7205 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R (R Z5353 u36 36) u100 100),Z1120,Z1120⟩,⟨Z2242,(R Z6464 u92 92),Z2242,Z2242⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7400 u24 24) u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5763 u36 36) u100 100),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2454,(R Z6757 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3153 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R (R Z4474 u36 36) u100 100),Z693,Z693⟩,⟨(R Z1655 u92 92),Z6080,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2622 113),(R Z6994 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),(R Z7828 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R (R Z5078 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z7236 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3756,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1171,Z5414,Z1171,Z1171⟩,⟨Z2304,Z6568,Z2304,Z2304⟩,⟨(R u63 Z3031 63),(R Z7470 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4026,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1497,(R (R Z5785 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2512 49),(R Z6884 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3200,(R (R Z7559 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6130 u74 74),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2680 84),(R Z7048 u74 74),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1049,Z5137,Z1049,Z1049⟩,⟨(R u106 Z2163 106),(R (R Z6371 u24 24) u88 88),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2912,(R Z7272 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),Z5597,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6632 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3081,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3081,Z3081⟩⟩,⟨⟨(R u76 Z600 76),Z4174,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1530,Z5955,Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6913,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3229,(R Z7661 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4585 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R (R Z6178 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3661,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨Z2191,(R (R Z6395 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z7305,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨Z1349,(R (R Z5671 u36 36) u100 100),Z1349,Z1349⟩,⟨(R u106 Z2386 106),Z6712,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3114,(R (R Z7522 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),Z4298,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,Z6035,Z1546,Z1546⟩,⟨(R u113 Z2571 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3256 127),Z7739,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4756,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1960 102),Z6212,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,(R Z7168 u74 74),Z2781,Z2781⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4860 u36 36) u100 100),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2025 u104 104),Z6276,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7209 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3726,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1124 u88 88),Z5370,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u106 Z2269 106),Z6494,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3895,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5767 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2476,(R (R Z6793 u24 24) u88 88),Z2476,Z2476⟩,⟨(R u127 Z3164 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4498,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7017 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),Z7838,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5087,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R Z2105 u42 42),Z6348,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2880,Z7255,Z2880,Z2880⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,Z6580,Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4046,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1503,Z5825,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R (R Z7563 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4560 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R Z6140 u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2691 84),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,Z5146,Z1057,Z1057⟩,⟨(R u106 Z2168 106),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2921 49),(R Z7277 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3811,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1321 90),(R (R Z5613 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6652 u104 104),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3087,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4182,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1534,(R (R Z5974 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u49 Z2543 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z7674 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4630,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z6188 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,(R (R Z7121 u74 74) u104 104),Z2755,Z2755⟩,Z3394⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3668,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1086,Z5191,Z1086,Z1086⟩,⟨Z2212,(R (R Z6400 u24 24) u88 88),Z2212,Z2212⟩,⟨Z2965,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z375,Z3849,Z375,Z375⟩,⟨Z1361,(R (R Z5709 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6721,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3121 u92 92),(R (R Z7526 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4330 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6043,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),(R Z7797 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1970 102),Z6222,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2788,Z7179,Z2788,Z2788⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4789 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1975 102),Z6232,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2793 102),(R (R Z7188 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1097 u24 24),(R (R Z5317 u36 36) u100 100),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7319 u24 24) u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨(R Z1389 u92 92),(R (R Z5715 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6737 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3127 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4438,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6056 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6976 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z7816,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R (R Z4867 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2039,Z6299,Z2039,Z2039⟩,⟨(R u127 Z2837 127),(R (R Z7214 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z258,Z3739,Z258,Z258⟩,⟨Z1141,(R (R Z5377 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u106 Z2280 106),Z6534,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7409 u24 24) u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R (R Z5778 u36 36) u100 100),Z1481,Z1481⟩,⟨(R Z2502 u104 104),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3185,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4514 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6108 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z7035,Z2647,Z2647⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R Z5117 u36 36) u100 100),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u106 Z2113 106),(R (R Z6358 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2896,Z7261,Z2896,Z2896⟩⟩,⟨⟨(R u102 Z292 102),Z3769,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1259 u26 26),(R (R Z5469 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨(R u127 Z3061 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4144,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1514,Z5863,Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,Z7591,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4574 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z6159 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z5153 u36 36) u100 100),Z1070,Z1070⟩,⟨(R u106 Z2179 106),(R (R Z6386 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2932 49),Z7287,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),Z5660,(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6670,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3096,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z620 15),Z4266,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1539 90),Z5998,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),(R Z7714 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4698,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),Z6202,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2768,(R (R Z7153 u74 74) u104 104),Z2768,Z2768⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4803 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1983,Z6244,Z1983,Z1983⟩,⟨Z2797,(R (R Z7202 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z225 65),Z3696,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,Z5340,Z1110,Z1110⟩,⟨Z2238,Z6448,Z2238,Z2238⟩,⟨(R u90 Z2995 90),(R Z7381 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1401,Z5751,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6750 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3140 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4458,Z690,Z690⟩,⟨(R Z1630 u24 24),Z6070,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6985 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R Z7822 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z4899,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6314,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z7232 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3746,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z5381 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,Z6562,Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z7432 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z4010 u36 36) u100 100),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1494,(R (R Z5782 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,(R (R Z7556 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4530,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z6116 u24 24) u74 74) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2669 u20 20),(R Z7045 u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3317⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3614,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1038,Z5134,Z1038,Z1038⟩,⟨Z2122,(R (R Z6366 u24 24) u88 88),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),Z7267,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3791,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),Z5506,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,Z6623,Z2352,Z2352⟩,⟨Z3071,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),Z5870,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2535 113),(R Z6910 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3225,(R Z7639 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4579 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z6391 u24 24) u88 88),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2947 113),Z7292,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨Z1341,(R (R Z5668 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z6691,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3108,(R (R Z7519 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z631 15),Z4282,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 Z1543 90),Z6023,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2568 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),Z7727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4718,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z6208 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),(R (R Z7157 u74 74) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z889 u26 26),(R (R Z4849 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2002,Z6264,Z2002,Z2002⟩,⟨Z2806,(R (R Z7206 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,Z5361,Z1121,Z1121⟩,⟨Z2248,(R (R Z6468 u92 92) u104 104),Z2248,Z2248⟩,⟨Z3002,(R (R Z7401 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z5764 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2465,Z6758,Z2465,Z2465⟩,⟨(R u127 Z3154 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R (R Z4476 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1656 u88 88),Z6084,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2623 113),Z7010,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3274 63),(R Z7829 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1000 84),Z5083,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2096,Z6339,Z2096,Z2096⟩,⟨Z2855,(R Z7237 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z281,Z3758,Z281,Z281⟩,⟨(R Z1176 u88 88),Z5417,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2312,Z6570,Z2312,Z2312⟩,⟨(R u63 Z3036 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,⟨Z1499,(R (R Z5786 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,(R (R Z7560 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z738 15),Z4546,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6132 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2682 84),(R Z7049 u74 74),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1051,(R (R Z5138 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u106 Z2164 106),(R (R Z6372 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2914 49),(R Z7273 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1280,(R (R Z5598 u36 36) u100 100),Z1280,Z1280⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6636 u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3084,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z609 76),Z4176,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u90 Z1531 90),(R Z5959 u74 74),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2540 113),Z6914,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3232 63),(R Z7666 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4586 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R (R Z6179 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3663,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1083,Z5187,Z1083,Z1083⟩,⟨Z2193,(R (R Z6396 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u113 Z2956 113),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,Z3843,Z366,Z366⟩,⟨Z1350,Z5704,Z1350,Z1350⟩,⟨(R u106 Z2387 106),(R Z6713 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3118,(R (R Z7523 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z646 79),Z4300,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1550,Z6036,Z1550,Z1550⟩,⟨(R u113 Z2572 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),Z7766,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1967 102),Z6215,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),Z7173,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4863 u36 36) u100 100),Z917,Z917⟩,⟨(R Z2027 u104 104),Z6280,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2821 63),(R (R Z7210 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z244,Z3729,Z244,Z244⟩,⟨(R Z1125 u88 88),Z5371,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2271 106),Z6512,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u90 Z3006 90),(R (R Z7405 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z446 65),Z3911,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R (R Z5774 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2477,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2477,Z2477⟩,⟨(R u127 Z3165 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,Z4502,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7018 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),Z7839,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5091,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R Z2107 u42 42),(R (R Z6350 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2881 u24 24),Z7256,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨Z2338,Z6584,Z2338,Z2338⟩,⟨(R u127 Z3050 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4126,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6895 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,(R (R Z7564 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4565 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R Z6142 u74 74) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u100 100),(R (R (R Z7082 u24 24) u74 74) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1058,Z5147,Z1058,Z1058⟩,⟨(R u106 Z2170 106),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2926 49),Z7279,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),(R (R Z5614 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u106 Z2375 106),Z6656,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3088,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4186,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1535,Z5980,Z1535,Z1535⟩,⟨(R u49 Z2544 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R Z7680 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),Z6194,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2757,(R (R Z7130 u74 74) u104 104),Z2757,Z2757⟩,Z3395⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3670,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1093,Z5192,Z1093,Z1093⟩,⟨Z2214,(R Z6404 u92 92),Z2214,Z2214⟩,⟨Z2976,(R (R Z7315 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z376 u24 24),Z3854,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1366,(R (R Z5711 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6725,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3122 u92 92),(R (R Z7527 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4332 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6044,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3261 127),(R Z7798 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4767,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6223,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2789 102),Z7180,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30151 ok30151)
