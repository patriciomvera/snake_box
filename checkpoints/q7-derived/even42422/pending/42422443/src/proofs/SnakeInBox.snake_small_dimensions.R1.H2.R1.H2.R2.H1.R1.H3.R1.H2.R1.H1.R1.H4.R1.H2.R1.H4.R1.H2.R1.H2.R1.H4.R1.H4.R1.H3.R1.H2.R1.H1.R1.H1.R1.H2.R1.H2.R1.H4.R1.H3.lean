import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 6936777487219280986120) (lf 57349)) (node (lf 1319063) (lf 1008922877850550356) (lf 1319063) (lf 1319063)) (node (lf 5436416009) (lf 9298167905236374257692) (lf 5436416009) (lf 5436416009)) (node (lf 108807751456828358694338600) (lf 9298276022413756923988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92918464454791) (lf 3391797) (lf 8707610881700160389140) (lf 92918464454791)) (node (lf 128105521160359) (lf 9297978747454954586128) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092925651) (lf 7896026214343152943150) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 1062926485121916940) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 3178861) (lf 8707691956389057855526) (lf 44533509398541)) (node (lf 133053122240658) (lf 95662343831576) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510157849) (lf 1008922871206674484) (lf 6510157849) (lf 6510157849)) (node (lf 1135043461982863588) (lf 122609505796144) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910037) (lf 954870333855924252) (lf 1099008059235991600) (lf 1677910037)) (node (lf 846779546229620890) (lf 1008923970718318616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106390194929471084095471648) (lf 954876376337989704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 70926889558125) (lf 945870277333106768) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8560181037701221892104) (lf 1204363)) (node (lf 6509830161) (lf 756683904919994384) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 7822239234749645635624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 122606687084582) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3350935) (lf 6936777493816350752788) (lf 10403029131)) (node (lf 12550758539) (lf 116557896908816) (lf 12550758539) (lf 12550758539)) (node (lf 6241820755) (lf 1116988373153153070) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991730552880) (lf 1004413777510744084) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 3252619) (lf 6789203553321033809962) (lf 1204243)) (node (lf 11363716799950966136852) (lf 138546787024920) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 123157516910646) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 1080959575597105187) (lf 8560226102284798001212) (lf 10537361547)) (node (lf 2072765) (lf 7822176177757792567324) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 1080987063388209224) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 1062972122370768988) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1220741) (lf 3375389) (lf 666609713886167052) (lf 1220741)) (node (lf 56628540137479) (lf 702640711539064848) (lf 56628540137479) (lf 56628540137479)) (node (lf 1712209) (lf 116559507521576) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 891787499385962504) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3293515) (lf 8117477200926966628372) (lf 86321394720907)) (node (lf 26941189316623) (lf 9150666003643397701648) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184283858) (lf 8855446057362144362542) (lf 134155184283858) (lf 134155184283858)) (node (lf 7986896979) (lf 1004411579695415334) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 3473791) (lf 936849882931986480) (lf 1220629)) (node (lf 1107986675685277862) (lf 981886979388424216) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 1008908577555415098) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 1062950674377728056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 178127595274312) (lf 1080949679992504348) (lf 178127595274312) (lf 178127595274312)) (node (lf 16443580645) (lf 138552693194836) (lf 16443580645) (lf 16443580645)) (node (lf 909407) (lf 7305577260705321746440) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 8707664920497642422284) (lf 11208417415)) (node (lf 1035927981531652230) (lf 6715398548333900709904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 8855446054063609479208) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175177957) (lf 76972189679628) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3375457) (lf 801731996492890150) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 1116978477548142616) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167561) (lf 589876) (lf 5839167561) (lf 5839167561)) (node (lf 68727597867093) (lf 1004411579963850794) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 13086818328) (lf 1062960569982206000) (lf 116558232961156)) (node (lf 12416639145) (lf 14362001432) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 8265123232001670463546) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8255332443) (lf 990900776048754758) (lf 8255332443) (lf 8255332443))) (node (node (lf 121508719730837) (lf 136347495497763) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035941177349128326) (lf 117658213859356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 8265096221399022469198) (lf 16040911047) (lf 16040911047)) (node (lf 8658067553) (lf 765686706665242632) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 6936804508817045258248) (lf 90119)) (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 783718697629237288) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404841) (lf 9298167937122211463254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 756683911430455428) (lf 3408183) (lf 8707628896098669903892) (lf 756683911430455428)) (node (lf 15637749897) (lf 8264979093723850162192) (lf 15637749897) (lf 15637749897)) (node (lf 133605361377491) (lf 9297978763947629002798) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 1004393986301149204) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724190736521) (lf 3342701) (lf 8117504232420335550502) (lf 79724190736521)) (node (lf 31339638579221) (lf 1008901980485435416) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691792315561036808216) (lf 1080987063388209204) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1135043461982748884) (lf 122610311200816) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 8707709977384637136946) (lf 31337759285257)) (node (lf 1548349) (lf 1008926169741606936) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1117005965339246664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 1044957723055947856) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3440913) (lf 8707773004689676255240) (lf 1089541)) (node (lf 1319057) (lf 79169669234704) (lf 1319057) (lf 1319057)) (node (lf 61028331806795) (lf 102265856147496) (lf 61028331806795) (lf 61028331806795)) (node (lf 7315742763) (lf 1004379691844468744) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3227973) (lf 6936804515414115024916) (lf 11476885643)) (node (lf 1400973) (lf 136349106503696) (lf 1400973) (lf 1400973)) (node (lf 7852499029) (lf 123156980039726) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347177) (lf 1004418175557320724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422773267) (lf 3219847) (lf 8117504234619358806058) (lf 3422773267)) (node (lf 65424767508519) (lf 927841584031383576) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 8265069186607118663734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 1062947375842844722) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 4832264227) (lf 8707908141265799938108) (lf 14698111123)) (node (lf 516151) (lf 6715398554930970476572) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1135043453861691464) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 1099005867393450088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 8707529812508821061644) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 8043483056850111528976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192783) (lf 131952670539816) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 945830694914506760) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940485) (lf 3162451) (lf 9002947938064399990804) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 783712100156669976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184283796) (lf 9298276001523035996206) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577896691) (lf 990883183862710310) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 107212047974416) (lf 1098979471933243440) (lf 46732801155093)) (node (lf 1515577) (lf 1135009369000722456) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 119859250413626) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956185273) (lf 909830485197799484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 1135014320695902262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595274244) (lf 837755297430192156) (lf 178127595274244) (lf 178127595274244)) (node (lf 2007269) (lf 136353804124246) (lf 2007269) (lf 2007269)) (node (lf 2105583) (lf 8707529810309797806088) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8707709956493916209164) (lf 1122313)) (node (lf 57727649128487) (lf 9150368766067990708240) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430928) (lf 9298275998224501112872) (lf 131956429430928) (lf 131956429430928)) (node (lf 1957999) (lf 846753702135431180) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3490145) (lf 936839987327270950) (lf 13892706443)) (node (lf 32439284441139) (lf 837761893560287256) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967255) (lf 123151745351732) (lf 8120967255) (lf 8120967255)) (node (lf 112434676557187077582389332) (lf 1044957720505810986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910023) (lf 116561319460888) (lf 1044949469739221040) (lf 1677910023)) (node (lf 136351858475176) (lf 16643981336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 9298167921729048674362) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599019) (lf 1062958370959122502) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 598087) (lf 136349911810076) (lf 598087) (lf 598087)) (node (lf 15503777959) (lf 9150593980134220103758) (lf 15503777959) (lf 15503777959)) (node (lf 17249050873) (lf 8707628889501600137224) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 9518673074317735018500) (lf 3227913) (lf 8560117987306438590472) (lf 9518673074317735018500)) (node (lf 1826959) (lf 1117012567442522202) (lf 1826959) (lf 1826959)) (node (lf 1486246157188947978) (lf 92363808997416) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 136904835899561) (lf 9298167939321234718810) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3326265) (lf 846758097833033748) (lf 1138699)) (node (lf 58827831894059) (lf 9664266256) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043744303020015894674) (lf 8043618181331607306286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946225) (lf 801722103908155412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697043081) (lf 3441009) (lf 9003056034351061729318) (lf 114908697043081)) (node (lf 64324987412501) (lf 102258474123288) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 12214403126) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 129757338239024) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410057) (lf 927848736896958504) (lf 8707854092572713254962) (lf 3825410057)) (node (lf 68723570810909) (lf 1117015860944044056) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1008922871206674504) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 1044950569250971730) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 8707809033486695284744) (lf 1409392645)) (node (lf 352291) (lf 1008885487810838544) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 11274879016) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 1004393985495842824) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3162439) (lf 7453331363877431509012) (lf 1155085)) (node (lf 15906201741) (lf 9150539902853831098384) (lf 15906201741) (lf 15906201741)) (node (lf 7852433429) (lf 8265069182209072152622) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011731837160) (lf 1044957719029415956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 3441021) (lf 936846584397054000) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1080963973643681816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 8265123229802647207990) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 1099000916571226162) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 123158389325876) (lf 8117513262709334491216) (lf 8043618171440365453450)) (node (lf 12617973920) (lf 8043564128240474112028) (lf 12617973920) (lf 12617973920)) (node (lf 1876069) (lf 123159127523406) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 630578717843881992) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 8707610877302113878028) (lf 4764917767)) (node (lf 100616656707719) (lf 9297861653864642740240) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750363153) (lf 8265096200508301541416) (lf 53331750363153) (lf 53331750363153)) (node (lf 1639371844329750628) (lf 1044909887320743944) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171471) (lf 3211609) (lf 8560280123490093989908) (lf 1171471)) (node (lf 130853629149326) (lf 85766739034136) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804116164807) (lf 963870381587218484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 1116999919636250640) (lf 1044938474622779440) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 117653516124184) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 138550948364346) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 1044957721713770556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854519879) (lf 9150422815860589019164) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7047274567) (lf 136354072559706) (lf 7047274567) (lf 7047274567)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666230281) (lf 3522863) (lf 8707800028486463782924) (lf 22541666230281)) (node (lf 31339370061833) (lf 1008885487811067920) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026216531) (lf 954858784151732270) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 909804096918732812) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3195235) (lf 1062940778772693030) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 963862685005709336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120885273) (lf 14227767348) (lf 8120885273) (lf 8120885273)) (node (lf 139104933028083) (lf 122607492284464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 136352529055768) (lf 1044950569250865200) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 981897974504865816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 13825065032) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 1004418179181199434) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 4899528713) (lf 9150539909450900865052) (lf 4899528713) (lf 4899528713)) (node (lf 66527500754985) (lf 8855401042256591503444) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249018097) (lf 891787497708060680) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 8560136001704948105224) (lf 1597573)) (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 1080956277062271016) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080992019110461608) (lf 9298276029010826690656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 3473723) (lf 990873288056373268) (lf 5033271307)) (node (lf 90068884532267569981440010) (lf 1008885487811231760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 9297996778346138517550) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 846758100181942292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 936842186350526506) (lf 7674566190327676371080)) (node (lf 64325524299797) (lf 116553870114840) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1008906378532159542) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 828760194346844210) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 1080971124227833896) (lf 8560226100085774745656) (lf 6107144219)) (node (lf 16980091067) (lf 1135043453861691416) (lf 16980091067) (lf 16980091067)) (node (lf 13060808272824844976162) (lf 1008923970718318664) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105067245757) (lf 1099000918718709842) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 9003001974662858768392) (lf 10000343173)) (node (lf 15302197380) (lf 6420169578360718196752) (lf 15302197380) (lf 15302197380)) (node (lf 114912858267791) (lf 1080956277062434856) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 74773166424072) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206973497100812292) (lf 3342663) (lf 9002857866071852417044) (lf 1206973497100812292)) (node (lf 15906349197) (lf 8265123208911926280208) (lf 15906349197) (lf 15906349197)) (node (lf 134705007206611) (lf 8265105211006091182126) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011597586640) (lf 1004396186532397094) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013756563) (lf 3359103) (lf 1098976173398310960) (lf 12013756563)) (node (lf 101717107859607) (lf 12482723864) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 12482838586) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121032761) (lf 990893079467360312) (lf 8121032761) (lf 8121032761))) (node (node (lf 33537051025421) (lf 107214598111286) (lf 9003074071839315427408) (lf 33537051025421)) (node (lf 17181376672) (lf 819740897712701468) (lf 17181376672) (lf 17181376672)) (node (lf 7852630117) (lf 119860995244116) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 8707493781512778776584) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 990868890009862156) (lf 11208302727)) (node (lf 819750800968704134) (lf 7822176171160722800656) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 8265105207707556298792) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091627) (lf 1004384090159480844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3178845) (lf 9003074038853966594068) (lf 5301723147)) (node (lf 62125695688721) (lf 963856087935844376) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553951382) (lf 12482723892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1004400584847409194) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 13086654488) (lf 1044943972181000240) (lf 117108525670533)) (node (lf 66524279119913) (lf 136347495497752) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890928797) (lf 8855392020763685584954) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615731) (lf 1004413780866187334) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506840682645) (lf 116561319460936) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511622) (lf 1116978477548503068) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040927463) (lf 138553498501216) (lf 16040927463) (lf 16040927463)) (node (lf 1153058960071049438) (lf 8117315064743311228936) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 79791760533807327459983364) (lf 3309873) (lf 747678905225494548) (lf 79791760533807327459983364)) (node (lf 12416524455) (lf 7822239221555506102288) (lf 12416524455) (lf 12416524455)) (node (lf 12470512451469814947858) (lf 1135002771930906670) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175194347) (lf 990868890211549196) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175854089) (lf 3178857) (lf 8560090982201348735014) (lf 26939175854089)) (node (lf 133602945163411) (lf 1134999473395925016) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120868937) (lf 16107044916) (lf 8120868937) (lf 8120868937)) (node (lf 139104933028053) (lf 111057050353712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 1062970465587003440) (lf 14429642887)) (node (lf 103916399648939) (lf 1008922871206674456) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 15033172040) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 1044957722653294666) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 16913031292) (lf 778263) (lf 778263)) (node (lf 5436416009) (lf 8265123215508996046876) (lf 5436416009) (lf 5436416009)) (node (lf 66527500509225) (lf 9298140914424935563348) (lf 66527500509225) (lf 66527500509225)) (node (lf 2105585) (lf 990866690986606600) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560090965708674318344) (lf 90117)) (node (lf 1319055) (lf 1080980466318344227) (lf 1319055) (lf 1319055)) (node (lf 7047028745) (lf 9150666010240467468316) (lf 7047028745) (lf 7047028745)) (node (lf 108807751488355205487591464) (lf 8265123247394833252438) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 92918464454789) (lf 3424565) (lf 9002758786880050085908) (lf 92918464454789)) (node (lf 128104447402121) (lf 102264245534736) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 8043600166933097791534) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 1062972117002059788) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3195245) (lf 7674692302657953431590) (lf 44533509398537)) (node (lf 133053390676114) (lf 11677319192) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967193) (lf 981902372551442484) (lf 8120967193) (lf 8120967193)) (node (lf 1135043461982863572) (lf 115455096930352) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1677910025) (lf 963877533110681628) (lf 9002839868166017318962) (lf 1677910025)) (node (lf 1126003273486450858) (lf 1080981565829988376) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 141302345474257) (lf 963883575726948424) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889492573) (lf 990906273606893648) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597579) (lf 3326221) (lf 8707754990291166740488) (lf 1597579)) (node (lf 10805813393) (lf 79168327057424) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 8264961092519480180776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976939) (lf 122609640030271) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3547567) (lf 7674647256766074994708) (lf 11476770955)) (node (lf 15772115115) (lf 119856431841296) (lf 15772115115) (lf 15772115115)) (node (lf 7852433491) (lf 1135002771931070510) (lf 7852433491) (lf 7852433491)) (node (lf 132507192107241) (lf 936830092729516052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 3424633) (lf 8707664936990316838954) (lf 1543675923)) (node (lf 1499191) (lf 837769590141796376) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 131953610063926) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 1004418177570586674) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 1116999921649516590) (lf 8707800054874742849596) (lf 12550643867)) (node (lf 16980091037) (lf 8264898035527627112476) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1117015860944044104) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 1099000919389798492) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3391773) (lf 6936642381429482881036) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 85771570872336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412361) (lf 117659019165736) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 1004411577682149384) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3359055) (lf 8707773011286746021908) (lf 9731940491)) (node (lf 61026184060967) (lf 9298239956233342550032) (lf 61026184060967) (lf 61026184060967)) (node (lf 120960574963860) (lf 9150593962542034059310) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986896947) (lf 1004413778718703654) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496403) (lf 3506559) (lf 945857082320945200) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 1008908577555300376) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718556701) (lf 1116994970222919738) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 1099000916973879352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 1008913531129298998) (lf 51131384569877) (lf 51131384569877)) (node (lf 178126521434116) (lf 819740898920677404) (lf 178126521434116) (lf 178126521434116)) (node (lf 1908965) (lf 119861129461846) (lf 1908965) (lf 1908965)) (node (lf 115457138689183988937637950) (lf 7748299118475156291592) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 9002812825677532119052) (lf 13355901063)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 9150593959243499175976) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980517101) (lf 122604942131212) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3408225) (lf 828753594659766310) (lf 11745239183)) (node (lf 1369155862660497424) (lf 1134992876326060056) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8120885333) (lf 113254932742196) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867061) (lf 1004413778987139114) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 286744) (lf 1098989367538040880) (lf 954848892909928580)) (node (lf 16711622839) (lf 14630469656) (lf 16711622839) (lf 16711622839)) (node (lf 9298167940976811344028) (lf 8855419042361449857082) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8255266875) (lf 1004423676470984774) (lf 8255266875) (lf 8255266875))) (node (node (lf 6936696433977169445004) (lf 136352529055816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 119857237147676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 8265105228598277226574) (lf 16040911015) (lf 16040911015)) (node (lf 8658034801) (lf 6936741458422261956616) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 7305739390291907379208) (lf 155655)) (node (lf 1826971) (lf 1117010363385823267) (lf 1826971) (lf 1826971)) (node (lf 1486246157188972619) (lf 783718698971414568) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835915945) (lf 9298276023513268551766) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368171745412) (lf 3424567) (lf 9002776801278559600660) (lf 92368171745412)) (node (lf 128105521160329) (lf 8855274904083629555728) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 837765193034842158) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 1004396185324437524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059469) (lf 3285391) (lf 9002956955159259398182) (lf 114908697059469)) (node (lf 64325255864371) (lf 1116988373152940056) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900401952093700120) (lf 1135030259721961524) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2023543) (lf 127550328660016) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 1135014318951071772) (lf 9002857882564526833714) (lf 1677893641)) (node (lf 33539064504349) (lf 1117012562409111576) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 1135020364117164104) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 68726792364093) (lf 1062963868517261392) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3457297) (lf 8560226073697495678984) (lf 872488965)) (node (lf 15100813457) (lf 9663873040) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806791) (lf 7822257249148155150376) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960491) (lf 666607518017028104) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624369291) (lf 3260741) (lf 8707691946493453205524) (lf 13624369291)) (node (lf 1941675) (lf 138548129792016) (lf 1941675) (lf 1941675)) (node (lf 6241820693) (lf 131953073193006) (lf 6241820693) (lf 6241820693)) (node (lf 132507057856721) (lf 990873288258060308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570453523) (lf 3375485) (lf 9003074050948594499626) (lf 5570453523)) (node (lf 65424633258023) (lf 954863182198259736) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 9150512902146787754038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 1062972119552196658) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1597492) (lf 9003074060844199149628) (lf 12550627467)) (node (lf 516143) (lf 6862972507520915324956) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 116562057658446) (lf 1925315) (lf 1925315)) (node (lf 139104127525053) (lf 1099008066416705644) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 9002677717688710758412) (lf 4764803079)) (node (lf 100617059377319) (lf 8264843985735028801552) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 136350717116456) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930661) (lf 1004418174752014344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537279629) (lf 3195219) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 131403384971431) (lf 85765396856856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 100060390408244) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 1004423674323501094) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 13087408144) (lf 891816085010481200) (lf 46732801187861)) (node (lf 31339772813353) (lf 589848) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441811996) (lf 123157785346106) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315284712) (lf 1004413780195098684) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280076) (lf 13087752250) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 102265050841116) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 138552827412566) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 9002677715489687502856) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271623) (lf 3440943) (lf 9002857861673805905932) (lf 13745036271623)) (node (lf 31338833174537) (lf 819734300642934800) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 819750793317351470) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 1004406080392364044) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3514795) (lf 945847186716229670) (lf 11745222791)) (node (lf 32439150206995) (lf 92363808899096) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510272537) (lf 131948912115764) (lf 6510272537) (lf 6510272537)) (node (lf 112434528969722038816768052) (lf 1062972119015325738) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691192343) (lf 117660831105048) (lf 1062963868517138480) (lf 3691192343)) (node (lf 1531963) (lf 16912449560) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9150666026733141884986) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1062972120894373958) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 14362001443) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028807) (lf 138548935098396) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 9298167932724164952142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050865) (lf 801715503818473480) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 8707691939896383438856) (lf 1106053)) (node (lf 999887088542466190) (lf 1135026965952036954) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175328519692063694858) (lf 11274715176) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803241) (lf 9298239996915272777818) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1006739467) (lf 3359035) (lf 891794094777827348) (lf 1006739467)) (node (lf 10994520702000933650442) (lf 927820693310603280) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929188018558074372242) (lf 8264979110216524578862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 1004400583371014164) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114909770817677) (lf 3457393) (lf 9003074048749571244070) (lf 114909770817677)) (node (lf 33538930286613) (lf 4832264216) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 954863182198407222) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986896951) (lf 134148203733040) (lf 7986896951) (lf 7986896951))) (node (node (lf 84626873552489231146975240) (lf 963877533915988008) (lf 9003056040948131495986) (lf 84626873552489231146975240)) (node (lf 1423205656064065564) (lf 1135030259721961496) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 876647) (lf 1117009263874179144) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 1044957723190165586) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 106501) (lf 3195157) (lf 9002956938666584981512) (lf 106501)) (node (lf 417827) (lf 1080943082922508304) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 954855485617012776) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 765686709819359240) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3211591) (lf 7674692292762348781588) (lf 15944059559947)) (node (lf 1548429) (lf 9298113855443775946768) (lf 1548429) (lf 1548429)) (node (lf 7852499029) (lf 9150512897748741242926) (lf 7852499029) (lf 7852499029)) (node (lf 1085498367919587536) (lf 1062930883168428052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 3473789) (lf 990889780730806320) (lf 14161191059)) (node (lf 101717107957927) (lf 1116992771199516696) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9298167919530025418806) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121131065) (lf 891813887665029176) (lf 8121131065) (lf 8121131065))) (node (node (lf 1286173) (lf 131954482479156) (lf 8560235120479169036368) (lf 1286173)) (node (lf 17181409464) (lf 8264925057125391384604) (lf 17181409464) (lf 17181409464)) (node (lf 7315726437) (lf 131955220676686) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 6936606350433440595976) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 801717702841729036) (lf 4765048839)) (node (lf 127005875314855) (lf 756683905725431824) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843385361) (lf 8855392010868080934952) (lf 62127843385361) (lf 62127843385361)) (node (lf 1639378441600868458) (lf 1044957718224109576) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1140973575) (lf 3277145) (lf 8707854076080038838292) (lf 1140973575)) (node (lf 130853629116558) (lf 10469212184) (lf 130853629116558) (lf 130853629116558)) (node (lf 118211661586583) (lf 1008906378532012084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 93462716612650) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 107212852920344) (lf 1062952873400696880) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 119852807815192) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 8265069188806141919290) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 1062972120223285308) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512367419398) (lf 10469572636) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7047274535) (lf 138553095848026) (lf 7047274535) (lf 7047274535)) (node (lf 2023663) (lf 6936723444023752441864) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 8707854071681992327180) (lf 40133852274697)) (node (lf 57728186064937) (lf 1080943082922737680) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618214931) (lf 963865983540690990) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449960495) (lf 1004413776973873164) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 3228003) (lf 1098969576328527910) (lf 1187857)) (node (lf 92487031319406406267060242) (lf 1008898681950502936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510256201) (lf 14362001460) (lf 6510256201) (lf 6510256201)) (node (lf 136905641320661) (lf 103360468844592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 138551552344088) (lf 1062964968028782640) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 1008919572671741976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 14227767368) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 990902975072010314) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 16107724912) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 9298113862040845713436) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 9150548947436481200212) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249018081) (lf 909801896485978120) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 8707709954294892953608) (lf 1138823)) (node (lf 6509830173) (lf 1135039060579942512) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 1134999473396023336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129425576) (lf 9298276037806919712880) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885902347) (lf 3506491) (lf 1044916484390125588) (lf 2885902347)) (node (lf 12550791339) (lf 1116971880478736400) (lf 12550791339) (lf 12550791339)) (node (lf 696403) (lf 11677532206) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 891794096455729172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 3178869) (lf 1044928579018031146) (lf 936836693155233932)) (node (lf 11363716799950966136882) (lf 117653515960344) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139091) (lf 1116992771199664182) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 891810589130145842) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 1116999921246863400) (lf 9002947957855609290808) (lf 3959644171)) (node (lf 16980091067) (lf 756690502795198492) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1117010363385823304) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 1044956066809110620) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1122437) (lf 3375385) (lf 8707908112678497615880) (lf 1122437)) (node (lf 1368103) (lf 702640710196887568) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1116985074618269736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 828737104602660872) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094371930122) (lf 3162443) (lf 8560181044298291658772) (lf 1206980094371930122)) (node (lf 129754989936780) (lf 9298140877041540218896) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785941) (lf 9150548926545760272430) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 1004400584578973734) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3383707) (lf 846777889042399280) (lf 14161240211)) (node (lf 135802102669479) (lf 927843783054671896) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 954865381221662778) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 1004423675531460664) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888187405) (lf 13087719478) (lf 9003002015344788996178) (lf 18143888187405)) (node (lf 1630403) (lf 85766739230748) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 123159530176596) (lf 893029) (lf 893029)) (node (lf 1007711) (lf 6124985639985762959368) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 1044912086343614476) (lf 13355786375)) (node (lf 1035927981531660455) (lf 8264898028930557345808) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178595473) (lf 8855401018067335692328) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177963) (lf 747674510333100044) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723143) (lf 3244381) (lf 765703199339659302) (lf 5301723143)) (node (lf 62125695639569) (lf 981870486713761816) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553853078) (lf 954865381221548084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 1004403883382341674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 107214597963800) (lf 1062958370958917680) (lf 85771907383428)) (node (lf 66524279119897) (lf 138546787188760) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 9150539925943575281722) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615723) (lf 936857580520210502) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 117653516124195) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 1134992876326420508) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 136355548954736) (lf 16577798375) (lf 16577798375)) (node (lf 2105473) (lf 8560036922513145774088) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605864921497911300) (lf 3326257) (lf 6936723450620822208532) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 8043600150440423374864) (lf 11342766217) (lf 11342766217)) (node (lf 12470512453668838203410) (lf 6863008546213539004462) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194343) (lf 1004423672578670604) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3211625) (lf 9002812839971183280166) (lf 18143082815497)) (node (lf 133603213598867) (lf 95661001654296) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704851481) (lf 16643981364) (lf 5704851481) (lf 5704851481)) (node (lf 136905641205973) (lf 122609103093808) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 878304192388087836) (lf 1098999263142838320) (lf 14429905047)) (node (lf 103916399648923) (lf 1080980466318344216) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 16107044936) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1062960569982378058) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 1008919579315667022) (lf 778255) (lf 778255)) (node (lf 860233) (lf 9298140883638609985564) (lf 860233) (lf 860233)) (node (lf 108807751488355205487820872) (lf 8855446078252865290324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 2105569) (lf 1044909887320358920) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8707664918298619166728) (lf 155653)) (node (lf 1826977) (lf 1117009268907638868) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 9298239962830412316700) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 8855446079352376918102) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 756683911430455428) (lf 3506485) (lf 765693303735009300) (lf 756683911430455428)) (node (lf 12416524425) (lf 7822257235954015617040) (lf 12416524425) (lf 12416524425)) (node (lf 133605361361107) (lf 8264961095818015064110) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 1099000914021089292) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 3244397) (lf 8560136018197622521894) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 954858784151683096) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120770585) (lf 1008923970718318644) (lf 8120770585) (lf 8120770585)) (node (lf 1117027414004498644) (lf 122609640030256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 18143619751945) (lf 981891931620196380) (lf 7674692309255023198258) (lf 18143619751945)) (node (lf 1126003273486450842) (lf 1117010363385823256) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890896033) (lf 981897974504865864) (lf 123709890896033) (lf 123709890896033)) (node (lf 68727329366109) (lf 1004423677142073424) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3375377) (lf 9002902895471056437256) (lf 1597587)) (node (lf 1319069) (lf 819734300642705424) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 8855256902879259574312) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 127558314950719) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3178821) (lf 8707664924895688933396) (lf 13624254603)) (node (lf 1053944579064422538) (lf 123154966773776) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5704933397) (lf 116559910174766) (lf 5704933397) (lf 5704933397)) (node (lf 132507192107217) (lf 1004417076045676564) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 3449251) (lf 9002812842170206535722) (lf 3422724115)) (node (lf 31339772796967) (lf 100060390408216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 136351656640566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1004423675128807474) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 107214597963828) (lf 9002947960054632546364) (lf 14698127515)) (node (lf 16980091037) (lf 8855193845887406506012) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1135030259721961544) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 1062977062656868447) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 7674512144379207122956) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7600761199080276983824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434569) (lf 119858042454056) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224444023324234301610) (lf 909801897895477256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3457359) (lf 9002920916466635718676) (lf 10537246859)) (node (lf 61026049810471) (lf 9298275985030361579536) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154714497172) (lf 9298167915131978907694) (lf 134154714497172) (lf 134154714497172)) (node (lf 8255332435) (lf 1004417077253636134) (lf 8255332435) (lf 8255332435))) (node (node (lf 29139004497941) (lf 3539327) (lf 1044936275599491120) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 1080966172666970136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861204) (lf 1135009369000837178) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283577) (lf 891816086688284732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569869) (lf 1080971125167358006) (lf 51131384569869) (lf 51131384569869)) (node (lf 178127595175940) (lf 100066027552796) (lf 178127595175940) (lf 178127595175940)) (node (lf 16443613413) (lf 123159664394326) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 8117233999950018412552) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 9002839847275296391180) (lf 13356032135)) (node (lf 31339370061863) (lf 8264925050528321617936) (lf 31339370061863) (lf 31339370061863)) (node (lf 1080987069898670224) (lf 9150666016837537234984) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980484325) (lf 1004400582834143244) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892722831) (lf 3440993) (lf 846767993437683750) (lf 13892722831)) (node (lf 1369155862660448272) (lf 92362466721816) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5839167513) (lf 116553870278708) (lf 5839167513) (lf 5839167513)) (node (lf 66528305913909) (lf 1004418177033715754) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702747780) (lf 1597464) (lf 945870276460675120) (lf 116558702747780)) (node (lf 136901614297257) (lf 15033171992) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 9150566947541339553850) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255135803) (lf 1044943972181205062) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 123155772080156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 9150548944137946316878) (lf 16577781959) (lf 16577781959)) (node (lf 8658034785) (lf 7305676339897124077576) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 7453313342881852227592) (lf 286727)) (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 1486237360290619402) (lf 95668786282536) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136905372803301) (lf 8855446081551400173658) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368641532038) (lf 3506487) (lf 801722100888240148) (lf 92368641532038)) (node (lf 1044936279962468488) (lf 9150422809263519252496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 102266258800686) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 81370236190740) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 3375473) (lf 8560280133385698639910) (lf 114908697059465)) (node (lf 33538661834773) (lf 1135002771930857496) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691900407449651839000) (lf 102266795671606) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 8121147507) (lf 127550328922160) (lf 8121147507) (lf 8121147507))) (node (node (lf 3825410069) (lf 107213658423336) (lf 9002902918560800620594) (lf 3825410069)) (node (lf 68723570860085) (lf 1135026961187029016) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 963886874261880904) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 1099000918584492112) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 8707800026287440527368) (lf 1409359877)) (node (lf 1843361) (lf 954842291477086224) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929465358) (lf 8264979106917989695528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266891) (lf 1004384089891045384) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3293509) (lf 9002839851673342902292) (lf 13624500363)) (node (lf 12684976269) (lf 8855364976076177129488) (lf 12684976269) (lf 12684976269)) (node (lf 958549) (lf 136351119769646) (lf 958549) (lf 958549)) (node (lf 141303419347153) (lf 1004423673115541524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 3391869) (lf 828760191729549360) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 963870381587218456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 8265096208204882935862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 1098976173398417458) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 113262784528436) (lf 8560226107782356140102) (lf 14698111115)) (node (lf 12685090977) (lf 95667980976156) (lf 12685090977) (lf 12685090977)) (node (lf 1990851) (lf 117661569302606) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 5460866824533992112136) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 747674507178983436) (lf 2617368583)) (node (lf 96218610196615) (lf 8855139796094808195088) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 138549740404776) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 990866691188293640) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3277139) (lf 8707809040083765051412) (lf 10537246853)) (node (lf 96218677297294) (lf 819740897712504856) (lf 96218677297294) (lf 96218677297294)) (node (lf 5839151175) (lf 12214255668) (lf 5839151175) (lf 5839151175)) (node (lf 16443662547) (lf 1044926379995160614) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 954870333050617872) (lf 936852081955274800) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 113254932742168) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890978005) (lf 131953878499386) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 1004418178241675324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 954870335869190202) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 8264979100320919928860) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 123159932829786) (lf 7449944167) (lf 7449944167)) (node (lf 2056439) (lf 6272640657369000624136) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541129293831) (lf 3457327) (lf 8560181039900245147660) (lf 22541129293831)) (node (lf 57728185999399) (lf 79169669464080) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 95662343880750) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 891789698409218060) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3539297) (lf 990883183661023270) (lf 13892706439)) (node (lf 63225878454323) (lf 11274616856) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120885321) (lf 138546787188788) (lf 8120885321) (lf 8120885321)) (node (lf 112434676543674628493180980) (lf 1099000916034355242) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838675991) (lf 119859854393368) (lf 1098992666072973360) (lf 5838675991)) (node (lf 33539064487979) (lf 954876376337989656) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 9298239979323086733370) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4899528713) (lf 8043735265026314502172) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 9298276019115222040654) (lf 1908841) (lf 1908841)) (node (lf 17249050849) (lf 828737101985349640) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7305757404690416893960) (lf 1138821)) (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 954855485616848936) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 9150666047623862812768) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812045835) (lf 3391803) (lf 909808493555744788) (lf 1812045835)) (node (lf 10994736874783047434250) (lf 954842291477479440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206032956583854226) (lf 8855274920576303972398) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695761) (lf 828743701672427540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 3482023) (lf 801734195516145706) (lf 114909770817673)) (node (lf 64325524332597) (lf 426008) (lf 64325524332597) (lf 64325524332597)) (node (lf 104575551798932480008470554) (lf 963870381587365942) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986798647) (lf 134148203995184) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 981891932425502760) (lf 9003074055346641010738) (lf 1269787)) (node (lf 1548475) (lf 1117024657037197336) (lf 1548475) (lf 1548475)) (node (lf 942183) (lf 1135023662652096584) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 1062964968028889170) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 172037) (lf 3227925) (lf 8560280116893024223240) (lf 172037)) (node (lf 1384581) (lf 1116971880478343184) (lf 1384581) (lf 1384581)) (node (lf 114912858300559) (lf 963862685005971496) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 1004396184519131144) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3227975) (lf 8560136008302017871892) (lf 9887580933094851559428)) (node (lf 1941693) (lf 8265105194513416765456) (lf 1941693) (lf 1941693)) (node (lf 6241820693) (lf 7896161322331974303790) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011731837136) (lf 1062972117538930708) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013723795) (lf 3506557) (lf 1044932977064558640) (lf 12013723795)) (node (lf 101717107957911) (lf 1135007169977434136) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9150666024534118629430) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034793) (lf 1004411580903374904) (lf 8658034793) (lf 8658034793))) (node (node (lf 15944730714125) (lf 138551552344116) (lf 9003002014245277368400) (lf 15944730714125)) (node (lf 140750106329248) (lf 8855220867485170778140) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852597349) (lf 136353267253326) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 7305541231908302716936) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 846753699786522636) (lf 9597689991)) (node (lf 100617059360903) (lf 756683907067609104) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 9150539916047970631720) (lf 62128917192721) (lf 62128917192721)) (node (lf 1639378441399517284) (lf 1062924286098661384) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3154255887) (lf 3342681) (lf 9003001981259928535060) (lf 3154255887)) (node (lf 26941189333009) (lf 927827290380009496) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951430) (lf 1080963973643681844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315731) (lf 93464864096298) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371656237060) (lf 107214061027352) (lf 1098981670956531760) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 123151745351704) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 9150512904345811009594) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410180968632) (lf 1099000917242314812) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506572230797) (lf 1597512) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106405347334) (lf 927827290380369948) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7986798631) (lf 131956428636256) (lf 7986798631) (lf 7986798631)) (node (lf 2023647) (lf 7453232278088559411208) (lf 2023647) (lf 2023647)))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 9003001976861882023948) (lf 40134926016521)) (node (lf 57727649128457) (lf 1134986279256490000) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470512453668972429395) (lf 1008901980485484590) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449927727) (lf 945832893937762316) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3309923) (lf 6789203551122010554406) (lf 9346855575561)) (node (lf 102816619585683) (lf 1080956277062172696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967253) (lf 14630469684) (lf 8120967253) (lf 8120967253)) (node (lf 139104664576213) (lf 122608163455024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 1098993765584617520) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1117005965339246616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 14362001480) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 1004423676739420234) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 16643981347) (lf 778267) (lf 778267)) (node (lf 663625) (lf 8265105201110486532124) (lf 663625) (lf 663625)) (node (lf 66528037642281) (lf 8265123246295321624660) (lf 66528037642281) (lf 66528037642281)) (node (lf 2105593) (lf 936823494652854280) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 7453376393276635529224) (lf 1204359)) (node (lf 2214797329) (lf 1135043458626453624) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 819747495990444072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465768) (lf 122604673818632) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033517067) (lf 3522875) (lf 1062930883168043028) (lf 5033517067)) (node (lf 11745452171) (lf 1134986279256653840) (lf 11745452171) (lf 11745452171)) (node (lf 7852433491) (lf 963865983540854830) (lf 7852433491) (lf 7852433491)) (node (lf 111225898279995991999184944) (lf 1004411578487455764) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155233928) (lf 3277173) (lf 1062942977795948586) (lf 936836693155233928)) (node (lf 93091568025198314593337364) (lf 123151745187864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 1135007169977581622) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 1004411580500721714) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 1135014319756378152) (lf 8560181066288524214332) (lf 6107389979)) (node (lf 139100906021021) (lf 756690504137375772) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 1008926169741606984) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 1044957723861254236) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 9003056017858387312648) (lf 10000375941)) (node (lf 30239724216359) (lf 6715317483540607893520) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1134999473396187176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 1004403881100640264) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094170578948) (lf 3244363) (lf 8707754996888236507156) (lf 1206980094170578948)) (node (lf 1433647) (lf 9150593946049359642640) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 8265123225404600696878) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 1004403883113906214) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3408255) (lf 891813885987192880) (lf 14161436819)) (node (lf 135801968418983) (lf 954865381221548056) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 963872580610621498) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 1044936275599810616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537319477261) (lf 927848737836482614) (lf 9003074085033454960744) (lf 33537319477261)) (node (lf 1663171) (lf 10469408796) (lf 1663171) (lf 1663171)) (node (lf 958565) (lf 131955623329876) (lf 958565) (lf 958565)) (node (lf 974959) (lf 666607514862911496) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 1062926485121531916) (lf 11208351879)) (node (lf 1035923583082487942) (lf 8855193839290336739344) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353681) (lf 8265123222106065813544) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484331) (lf 1004393985764278284) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3277149) (lf 8560054953404329705510) (lf 5301985295)) (node (lf 1369121227842846736) (lf 1008892084880637976) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798001593970114710) (lf 963872580610506804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1004406082405629994) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 107214866432024) (lf 1098987168514752560) (lf 954848892909928580)) (node (lf 66524279021593) (lf 13825064984) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 8265105217603160948794) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615707) (lf 945864779774967878) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 117660831105096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442498) (lf 113260167282716) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 138554572243056) (lf 15638257863) (lf 15638257863)) (node (lf 8658067577) (lf 8707610875103090622472) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 7748380189865518874644) (lf 79791760605869319544422404)) (node (lf 15637749927) (lf 8264961079325340647440) (lf 15637749927) (lf 15637749927)) (node (lf 12470512453668972421138) (lf 100067235512366) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194319) (lf 1044912086343999500) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3309929) (lf 7453313359374526644262) (lf 26939175837705)) (node (lf 102266796662930) (lf 819750793317302296) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120868889) (lf 16912449588) (lf 8120868889) (lf 8120868889)) (node (lf 139104664461525) (lf 114354578513968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 107212853280796) (lf 1062977062656868400) (lf 963870385950048390)) (node (lf 138001394393267) (lf 1117009263874179096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 16643981384) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 1062972121162809418) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 598025) (lf 8855446047466539712540) (lf 598025) (lf 598025)) (node (lf 108807751488355205487820840) (lf 9150593983432754987092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162371) (lf 1062924286098276360) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 9002812823478508863496) (lf 286725)) (node (lf 1269911) (lf 1135023667417153620) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 9298275991627431346204) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 9150593984532266614870) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174032212100) (lf 3359031) (lf 6936741465019331723284) (lf 79174032212100)) (node (lf 15637881001) (lf 8043618164838932889616) (lf 15637881001) (lf 15637881001)) (node (lf 120410819158163) (lf 9150404811357684154414) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 747678908379611156) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072136) (lf 3309933) (lf 8707709970787567370278) (lf 82209907429036952849072136)) (node (lf 33538930286643) (lf 963865983540641816) (lf 33538930286643) (lf 33538930286643)) (node (lf 12691900407449786155080) (lf 1008926169741606964) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1135041812513980628) (lf 120952655151152) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214797333) (lf 1008913529384468508) (lf 8560136024794692288562) (lf 2214797333)) (node (lf 1126003273486385306) (lf 1135024762163740696) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976714698912) (lf 1008919572671742024) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68727329366077) (lf 1044949469739343952) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 873778601320824964) (lf 3408145) (lf 8560199052099731406856) (lf 873778601320824964)) (node (lf 15100813469) (lf 837748699420622864) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 837761894499958824) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 630578720997998600) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3195205) (lf 9002812830075578630164) (lf 13624270987)) (node (lf 1548459) (lf 131951059927056) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 119858445107246) (lf 761941) (lf 761941)) (node (lf 132507192074449) (lf 945837291984273428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 3187075) (lf 8560181056392919564330) (lf 5570207763)) (node (lf 31339772698647) (lf 12214255640) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 138550679928886) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 1044957721042681906) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 107214866432052) (lf 8707854098070271393852) (lf 12550627475)) (node (lf 516155) (lf 783712100559470620) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1117024657037197384) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 1062977070374420584) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 8117234002149041668108) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7822122127965194256400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523123217) (lf 123156577386536) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941613) (lf 936823495659749384) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 3490127) (lf 8117504222524730900500) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 756690501989793816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364884) (lf 9150666020136072118318) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7718199347) (lf 1004418176765280294) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 107212047581200) (lf 1062950674377408560) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 1116994970222805016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839366271999406669852) (lf 113262180548666) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905641238713) (lf 1004411581171810364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221260487163908) (lf 8264961085922410414108) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1941733) (lf 131955757547606) (lf 1941733) (lf 1941733)) (node (lf 2105591) (lf 8559955857719852957704) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7674692288364302270476) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 8855220860888101011472) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670224) (lf 9298239969427482083368) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135039063399416036) (lf 1004403881369075724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222795) (lf 3473761) (lf 891803990382477350) (lf 11745222795)) (node (lf 1466419) (lf 819747494782369816) (lf 1466419) (lf 1466419)) (node (lf 6510272585) (lf 117653516124212) (lf 6510272585) (lf 6510272585)) (node (lf 68727329169461) (lf 1004423674591936554) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 113262784528408) (lf 990906273405468720) (lf 1237015)) (node (lf 16711622825) (lf 16107044888) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 8855446063959214129210) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599027) (lf 1044957722384859206) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 14227767331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436416071) (lf 131951865233436) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 8265123242996786741326) (lf 16577781927) (lf 16577781927)) (node (lf 8657969249) (lf 8560054936911655288840) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 7674674271766769500168) (lf 155659)) (node (lf 1826967) (lf 1008926176385433690) (lf 1826967) (lf 1826967)) (node (lf 1486246156383641610) (lf 837761893560385576) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 132506789388457) (lf 9150593986731289870426) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368641532036) (lf 3522871) (lf 828743699055116308) (lf 92368641532036)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946281) (lf 122605479002132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3408241) (lf 8707908129171172032550) (lf 88520417976457)) (node (lf 64325524299827) (lf 100059182432280) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 8264979114614571089974) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 129749620351024) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797321) (lf 878304193193394216) (lf 9002947954557074407474) (lf 2214797321)) (node (lf 68723570860061) (lf 1080987063388209176) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 981901273039798344) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 1004423677276291154) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 73733) (lf 3522833) (lf 8117513223126915891208) (lf 73733)) (node (lf 319523) (lf 963849490866044944) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 8855274917277769089064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266859) (lf 747672311309844488) (lf 8255266859) (lf 8255266859))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7305757411287486660628) (lf 7453250302387237781643)) (node (lf 15906349227) (lf 9150512881256066826256) (lf 15906349227) (lf 15906349227)) (node (lf 696341) (lf 138550143057966) (lf 696341) (lf 696341)) (node (lf 141303419314385) (lf 1044916484390510612) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 3416479) (lf 846774590507466800) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008906378532012056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 1098976173398679602) (lf 8121131113) (lf 8121131113))) (node (node (lf 14698373275) (lf 116561319460916) (lf 9003056051943247773766) (lf 14698373275)) (node (lf 17248526521) (lf 7822203199355556839452) (lf 17248526521) (lf 17248526521)) (node (lf 1089999768121016514) (lf 119860592590926) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445872513900345131196) (lf 6124949611188743929864) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 8560036924712169029644) (lf 2617434119)) (node (lf 127005338443943) (lf 9150287701274697891856) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192777) (lf 7896161319033439420456) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314408036) (lf 1004423672310235144) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3178841) (lf 9002956945263654748180) (lf 702640716170477700)) (node (lf 130853629149350) (lf 837755296490422296) (lf 130853629149350) (lf 130853629149350)) (node (lf 5839052823) (lf 954863182198259764) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 1062972118746890278) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237074) (lf 1008913528579162128) (lf 990895278289027120) (lf 83418980840616371656237074)) (node (lf 66524279136309) (lf 116553870278680) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 136351925076026) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 1004423675799896124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 8855274910680699322396) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 131956025983066) (lf 7986815079) (lf 7986815079)) (node (lf 2056431) (lf 747672308155727880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271621) (lf 3506479) (lf 8117504218126684389388) (lf 13745036271621)) (node (lf 57727112241161) (lf 9664102416) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026200147) (lf 11677368366) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 1004411577950584844) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3162467) (lf 1044926379994775590) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 954855485616750616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839069209) (lf 13825065012) (lf 5839069209) (lf 5839069209)) (node (lf 112434676557187076642734132) (lf 97860763140144) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691175955) (lf 123158389325848) (lf 990907372917112880) (lf 3691175955)) (node (lf 33539064422427) (lf 963883575726948376) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 9298276008120105762874) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 945866978798223434) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 14631329882) (lf 778273) (lf 778273)) (node (lf 7047028807) (lf 8265096193911231774748) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 8043744303011894837332) (lf 66528037642343) (lf 66528037642343)) (node (lf 2105597) (lf 846751500763267080) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7674692286165279014920) (lf 1204357)) (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 1008898681950601256) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 9298240000213807661152) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885787659) (lf 3440955) (lf 936830091722620948) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 963849490866438160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 9150422825756193669166) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695729) (lf 846758098034458644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3506545) (lf 846770192460939306) (lf 720655664502898824)) (node (lf 64325255864341) (lf 113254932578328) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 981884780365283382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 134155384815664) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 1008913530189774888) (lf 8560136028093227171896) (lf 3959660571)) (node (lf 12685107357) (lf 1135039055815114776) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 981902372551442504) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 1062972121699680338) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 8707854069482969071624) (lf 9463472261)) (node (lf 1876137) (lf 1134986279256260624) (lf 1876137) (lf 1876137)) (node (lf 131405666967751) (lf 1008898681950765096) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 74771018940424) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887580933094851559428) (lf 3260743) (lf 8707709960891962720276) (lf 9887580933094851559428)) (node (lf 1941645) (lf 9150548910053085855760) (lf 1941645) (lf 1941645)) (node (lf 7852433429) (lf 8265096203806836424750) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011731804368) (lf 1099000914557960212) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161207443) (lf 3539325) (lf 1062947375842476080) (lf 14161207443)) (node (lf 135802102669491) (lf 102259413696536) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 9298276005921082507318) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621024313) (lf 936849883938816056) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 33537051025429) (lf 878304194132918326) (lf 9003056057440805912656) (lf 33537051025429)) (node (lf 17181409440) (lf 9150368772665060474908) (lf 17181409440) (lf 17181409440)) (node (lf 860261) (lf 117661971955796) (lf 860261) (lf 860261)) (node (lf 1007735) (lf 8559919828922833928200) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 936825693676109836) (lf 10134560903)) (node (lf 127005875364007) (lf 92368640737296) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 9298113868637915480104) (lf 132506252353743) (lf 132506252353743)) (node (lf 1639378441600868452) (lf 666609717040283660) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301739535) (lf 3391835) (lf 9003056024455457079316) (lf 5301739535)) (node (lf 62125695688745) (lf 954848888546885656) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917328870719638) (lf 102259413696564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315699) (lf 122606955397162) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670547) (lf 3489947672) (lf 936857579513495600) (lf 117108525670547)) (node (lf 31339638497305) (lf 131948912115736) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218709) (lf 8265096210403906191418) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 909835982755938374) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 113262784528456) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504451858438) (lf 1008892084880998428) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6912794663) (lf 136354475212896) (lf 6912794663) (lf 6912794663)) (node (lf 1958111) (lf 7748380183268449107976) (lf 1958111) (lf 1958111)))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 9003074034455920082956) (lf 40134926082057)) (node (lf 57728185999369) (lf 100065222246416) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078758055954) (lf 1080959575597154350) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7449731119) (lf 1004418175020449804) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 3342691) (lf 6936777503711955402790) (lf 26939175854093)) (node (lf 133603213631667) (lf 1116985074618007576) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510256153) (lf 15033172020) (lf 6510256153) (lf 6510256153)) (node (lf 139104933028069) (lf 122608834625584) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 107212853116956) (lf 1044956066809086000) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 963886874261880856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 14630469704) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 1044946171204460618) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 16644595832) (lf 188431) (lf 188431)) (node (lf 7047094345) (lf 9150548916650155622428) (lf 7047094345) (lf 7047094345)) (node (lf 62129453998121) (lf 9150566961834990714964) (lf 62129453998121) (lf 62129453998121)) (node (lf 17248952545) (lf 945830694041813000) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 7674737322161552801800) (lf 1597575)) (node (lf 6509830169) (lf 702640708586242064) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 100066832859176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621449384) (lf 122605479125012) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9597722763) (lf 3244349) (lf 1098959680723877908) (lf 9597722763)) (node (lf 15772016811) (lf 113259361976336) (lf 15772016811) (lf 15772016811)) (node (lf 5704933397) (lf 1008901980485648430) (lf 5704933397) (lf 5704933397)) (node (lf 111225898279995991998988336) (lf 909808494965243924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155217544) (lf 3309941) (lf 1098971775351783466) (lf 936836693155217544)) (node (lf 11363716799950764785684) (lf 131948911951896) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 138003542139083) (lf 119858981978166) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 909824987639660594) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 107214061076526) (lf 8117504244514963456060) (lf 10537361555)) (node (lf 1548445) (lf 92369446043676) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 1117012562409111624) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 1062970465587028060) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155205) (lf 3424537) (lf 9003074032256896827400) (lf 1155205)) (node (lf 56628003282983) (lf 6862891436130552741904) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 113260972589096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 846751503112175624) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930116) (lf 3260747) (lf 9002902902068126203924) (lf 1206980094371930116)) (node (lf 26941189349415) (lf 9298167898639304491024) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 8855419035764380090414) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 1004406082137194534) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 963872580610506776) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767837) (lf 981886979388538938) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554745) (lf 1044957721445335096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537050976269) (lf 954870335600754742) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 1008892084880834588) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 136353669906516) (lf 15906709733) (lf 15906709733)) (node (lf 974943) (lf 6936642379230459625480) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 1098955282677366796) (lf 13355835527)) (node (lf 1035927981128999046) (lf 783705503489703952) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430990) (lf 8855419032465845207080) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104396091621) (lf 1004396184787566604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 3318163) (lf 8707628905994274553894) (lf 9731956875)) (node (lf 1369155862660497448) (lf 1080949679992307736) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6510272597) (lf 1008908577555300404) (lf 6510272597) (lf 6510272597)) (node (lf 68727329415221) (lf 891806191083634730) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 116558702747794) (lf 4832124952) (lf 1044946171204288560) (lf 116558702747794)) (node (lf 11511308765289750364184) (lf 14227767320) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1135030266232520916) (lf 9150548933142830039098) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615675) (lf 1004418178912763974) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 123158389325896) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583311200390) (lf 116558702215196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 138555109113976) (lf 15638257831) (lf 15638257831)) (node (lf 8658067569) (lf 9002758780282980319240) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79791760605869320014209028) (lf 3375413) (lf 8560036929110215540756) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 9150404794865009737744) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 7822239238048180518958) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 1044957718492545036) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 3342697) (lf 8560118003799113007142) (lf 44531361882121)) (node (lf 133053390700723) (lf 837765192095219736) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120967241) (lf 1008919572671742004) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040563618513108) (lf 114355585286192) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13745439023113) (lf 13087506460) (lf 1099005860212703280) (lf 13745439023113)) (node (lf 138001260109995) (lf 1135023662652096536) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321745) (lf 16912449608) (lf 6510321745) (lf 6510321745)) (node (lf 68727732019293) (lf 1099000918181838922) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319067) (lf 963886881576763476) (lf 1319067) (lf 1319067)) (node (lf 7047028745) (lf 9150593952646429409308) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 9298167936022699835476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3187075) (lf 1098953083654111240) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p32061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e446b52db80724b6c0ad532b8b821c02994c67f0d6d4c9e09282ef24fe054a992c11d00ba097241fc925107d4c8e42081c8a64304cc0b1531f806a0f1a98ec5c10c2e4c6e2d287009117249444553198cfe1ac298bc29b07014c560388feca62706fc7dc531184b2096c009859b04714c3e375930d878e247e456891ea2170494976507da0fa442a985c0650bd20f92984c0eb01ce009a983c5570b11416684c914f037e4162249c3bf092541f625184b720f94c160718164a607065c0e453018b7e186a97fc21b11da0724425c8a310954bf62ef861aa5f713f427a84e317014be633d86790b5d4bde4728923924a248a97ac0cb03d54bce80c8fb7037e3f1a978c5df0c2d4bbe86a84a523754bb601a815125d74a4c1e344938db2124a974c3bf09894b9e3f586630f5d442e84184a522154b9684f84a522e9124e09e8492956331545be807115614b8e01d80590109219e4508866a5c33f4c7dd81bf1f5d4b7e0998494a5bb4b5496c52db803a021296cc05904bd4b5e2bb8579091d4b562f385e30fb10bbe11982eea5a70efc0998492a5a31db41c252438fd6490a967c7ef07694b361df8492a5971744025860100fa205647e88df10294b262ef825aa3f31a84434d1f910d1175606a82c886571754361832b0b32091c40588f6a58f1db41c352c58fba1b8c3c752c3844a0ec2960c5b70c014afe16792bd8d0e1a0c2d752bb899a142a95cc231012e0a5a95bc5051b314ad627884eb09de368a959c7fb07714ac61ff92af8b6e0f1a956d08f03163fb2955c04102b54aa63e687c50ea54a9e6e78ddd0a663752827c27504ce413a952cfdd1ffa09a481d52a38fbe1e3a8f9c63123e64a72950c03325314a7e36586cf07054a76118809d052d4a6e38186cd09854a662dd83c890bf16ec3148231012e00cc14b885f079122b646f88aca52f172438052958382484c9199293915e20e64508838a05f40bc2519038a3c7168c2d2877890c717a48f1482b82960722402c5bf0bbe49723abc7fb045a0ed2389c7ef0f65065622a82210fce15b433883ab01aa0dac47088e7127624544268869127220ac489928f05920414083869f0d420a3c2e98049012e00ac31485b3052e219443188df12422014479885b00221664123816f0e2607f43e181950eae0e1a948c7fb045a0eda947c67107560b6406a82c6a51b24b4497890ea5170e8c944c7ef076d4a1e2b687e708aa1602942c229076d471606580c5238a017401352838b760f12914c09724514a062dc87870ca949fe43e8830a4fb49743f487d8a4f70eec2bd857907c9162e3fd858aa4f31d043a487d8a4ef062c2588150a4eb027414a487d924e21f2939c0410471162e2ba822d0b1504660728118a4e304f424b432f87520cba937c80f114d49b601783c4a4d70eec02f80ef07c949a619991e285f3009c8f282f90685499e052841ca4cb24ec434526391c649864978842a4bf1a848fc88c2a4bb1da43b385aea4b708a4071811ca4b3029420f52578fea0d8c1dc52558c7e106c3b785aea4a717043a38616823f08a408f45178332145a928c67105ae1a82927c671047a0b22926c0a5084123a647588e8a49708a408e524987421eba923c765033a0dd2922c775248719e43ec52418aea15642c4523f8aee1ddc3ec523d84720104264523b845a0ee291cc6d9027a0c0291bc0e3246b08a408b41ed8d9216bc38d870483d707ac0ff81eca44b16649128654a4670c4425b812502a548c62eb805307ad203e494880ea45f19fc35a522d807a056a3aac46b09811d463aa87c70ea148ae3c28654a45300ac07f80b8a44f1ffc45252259202249c47752238c521942910c7870ca5487e1e28655243722a4482c9211209217e90d885e9007200c48e86eca43b1ca40bd8342917722ec90dc927114948663468462a42f006c00a8086a42b044404352138b7a00d425b83c8a4231aa435187d8a41f1b5c3bb830291af1ca40bd84d8904f041c496892f104d20de4858836909f07f446b892f109d483639e87430fb1482e0e080bea41319f435a52078406080416987d30689059633f82d282bf1dac294408f82ca005c0af408d811e004c04652058aea162a900c3bd24010ce62ef82810672195e030825e8ca7195c2c786528d7347fc0ad46b38d661f2435c52038c4e1952900c643015a107a8ffc12f025a084a8fec57b0d1210fa8e2c1cf03ae0314109812d019e009c0e781d7238921760318026887715ec21d480b901621728fdc7c30d4224e48fcc93b121922c649388ba8fff1ffc45851f78e5e18028fac92710bd001e00380030c520a52448c80b1121233640188cc91f71804400c80111f522ce40088b2a3e7103c403c80710c947c632a865123df1f7c35048c1a0aa0ad482e4807900e230242cc92710b147b64908862a3d7174c30051e9922a20aa8f3c17502f2009a8f2c17702e6009a8f1c06504bd478611283b6a3bf224c49d892aa3bb04c418051db8102020c0134709853a0b42381c7090b3e1c0a8ecc4f709ea137c5c251d7826247563678300a3a7080410381e8a3a32da46eb84eb1b91473e2d282f704c147368e686990d2a45428e6d1530d3646a28e4d1c9088a472e6bc84551521111622784451b6147266ea8aa708a235ea8e3c05d238b018410951c3807a058a8e0c49b094e432a8dfc4af0785) (ReplayFast.packedGroup 6 0x5ec26d53efa5621e3a9f6c571074e1c5c17493eb865e223e447893ca6c71f849b153e985a6093412a8368a7cf0efc1de8526a7cb03bc16941f783ee041a9f1c717065d4f864708580a7bf00740ad53dd8dce052c86a53db8352084a9ecc75f0eba3592999c107266607229e8c36107721f1c3e493d0a7af212444d5367832e1d7c9b381caa7ab24dc3c748438a82210a9e9c3a7112620241ba81670e2b0b9c1a1419b85d21c541b9859923da066c1ba47b9900223c2348c7b90d224b2a9e8c24b05a608341a253cf88fe235a0cdc19b05294e261ca9388a79b239c8f488e11126041c082802b017a066c04b8376a3e3206441088ef120e19b48f885cf11e54ce60779338a7971b7c3ac92a2a79302e49e3c823115d4f1630093c39002229a9e0c77505460e1a9dfc20902394ef60988160a77706bc1c242f585420bd20afc4bd02bd4e3e3fb9204a7134e3c14d83b703fe080c9c442f585ea009a9dcc5c30c354e1e3fc92848ab71fb42ad41a1832e4e1a0cfc19f0342009a9c3c38f270d4a261149288a76f06940f453b5a3d2214a486c90d0d3d4ece2fb807526694ec63e387cd0f654ebe32a882312114eb69c69286a75709f499653a98e421f629d3c67708594e963b883850da71b4c3ec53a3844a4e863fc83b6a73f1f24169539d806602f29cdc775070d4e663b5854f0f65246606a867112314e5e3648704a72b0a6c9b48209258d4e4e10c93910ceb0e3c33a53918a821f842c0538f85361f143e4838704124da29c6c8e7122647a4470926505b60354338938ba4a217541378106832b0b640ca5389a6d21f3c1c353878ebe0dda9c2c52d24720e129c1c7f90d6d4e0645088f6a6a701cc08341f381a207cc9a952cb8fce4b2c943537fa51e4df69328824a6f7032408f5379a3ca0d129bbc0dd085d20be4178104a6eb1ddc29653738cc216ba9b8c0c90186009a9b7c52d0a5611fc2b446758ebe065c1d385410fc2086c2b688e111c6224c930891d06ee0dd40e481cb0f221e3c8e280970c521afc0928651120247d443e88ef052a0bbc38a867511e54db601e80cea6d711742c5536985360b429b3c791126f212c49b536580b209729b1d2cb0b014d862ef825ca6bf11042c5535d834a14aa9adc66f08594d662f483e2a6af051c0e453558fa6136a9a9c377051e0b429a8c0e305a1156e2ad9342a69f00ec11c534d81c64cea9a5c22b0b114d2601d9274a68f498441e5345845648129a1c2270b114d0692a8088a67f00ec045533d91d2245a99dc67f05a14ce634482d0a5cb12b49725337895a3ffa99ac107105e1a82999d1e9108d4cc62e192fca60f233445552cb8f224ac648e88e2a52b14bc2c44867915a215242bc86710ad49de02092758b8608e292ac05500ae084a927c1fd11ed2466082869f105f20bc48c52438cfa10f2042c01b010948ee2de930ea467035c083522b81ce0b32905c67f059d227644e88eca3e704f436c8302a38b1e3c2dc8790a37f00f48e2432b845e0caa4a2c3f32595250e0169276928300c4905493f8b7248aa49dc2d7249d24be2ba9306925b00bc95849298ed2490a493c09d23e517561d585d4924b00d494a49218c6249d248ac7f90d69145e2b7851691d71fdc91d48df877a4952463c03524650b1e1d582c6852f08c414b429984620a6214ac231052916062b6858086630ea41984247845e091a121c22f048509161178244849308bc12442c987560b22196c3a906590dce1d38372852708c414942f384660bca178c23305e1228e01a91be8a2b15bc28a442d8ae610b2428c8a310a12276451889c911f228c4474871914621c2417c8a3105d07f647581fc909323ac42448a191d6231a416c8eb10590046450801090f7228443d48239142208a40bc8a1102d208646f88209227245448948c5922a2312436c91510d9220e4928882923b24bc4964895925e2252440c92f110123ce49d88f2901324ec40448c39276230a449c93b1125221e49d88869217242c48e48dd92162372469c90b11a5236e49088da917b248445e489f9242227a43bc92110ed2076490881c91a324a44684875925221d2477c92711dd1ff649387fc9193249c46447c392821f0a49ec9450f8524e649e87c291ef250c3e148f5927e1f0a479c9390f851666479859891e323c42cc48ef91de166242bc8f70b31215647a859883fb21540fe485390a607f2428c85703f9213642881fc901321340fe4011901200423fec7fd0021210e10d856d0b02238c4978843032e0724496875f0f1e238449d889306220dd21b8c3a706e10dd61d3837486ef0e9c1bb442f8ae610ba8e0c4af2381057e2bb815ea5c709ec971532f845a4aca96fc3bf25bd49a62f49268a50f0884943529d8c624a72933c3bd24cd49c636c9270a49b0ef49265241844e4902923c3a7248d49661de9258887f15ec21f45258aee1492211c3bd084510761de841c88370ef420d443d8af610f2247c3bf091d125e1df849689230efc24843e387760f8a26ec57909b9136e2bc84da89b315e426c43e587760f921f0c3bb07c10f761dd83dc87bf0eec1ef441f877a107a210c3bd084112561df849489ab15e426a44d78af2135a2c4c5750b1114b62bb852c8a5315dc29445278aee149a295c5770a55161e2ba8586a6170eec98552d7877e4b5a996c5c924e54a2e112928a91af)) (q (ReplayFast.packedGroup 6 0x39742e9860107fe0f7c02d8e2897db2fcc2998becaa531ddc0d78386aa4f16341e355258c4e537e2dd94dea6b301949ac541995b6506456e55238fe21d4aa90d3c30bfd547e1fd85b704db1ce41368600a95309d4a54549da93a2adaa8ec0530489546e30c861b0cfa49e29f5c5df29f919ce12282470ce61c449f554d581325352a8cc9392a2f22541ba551586d60c0aa89c5dd07c1207e41b881e90632324418551188f2002c1eb550f88d614bc29285111b7154363218420aa171a5432852198c4e103ca8492190ca1542604c80b8aa0f02543fe55058abe06942b45503834a14b2a80c8d70601103e04c8627081d53fe2e883f300960f52a7ec33304bd53ee3b687aea9f3174c94a54f78ba20fcc30054f586660c02a79c83902a1506e394941aa9e3006c20f42e1848a0b8443b885aa9df242c17888c7071e1bb2a76c12b0d8e11eaa75d49b11ed53a600782f0a9cf0b6412254e58862029428c841ca9c716742d486fea4ff049401a815124fe0bba405c80b115d536e13294daa91f00dca4754e1802e008406754df8792537690d8650a9b70afc16e42df857e0b7aa6cc7310dd5535e314893ea9ab144420854d3817a14ec901481580f620542ff54d1831a0542a67c5d10bfd5336483882129592ab635b811b0d360404556486590ca2084a3a54cb8d9a4b32a64c19107e252daa63d26f078d531601783c724de01ea42bc63110ae4a72a61c277005e22bc4538817100201f41aa92c0a983205c03e54bf91162132a5ec5a30ccd52ee0f0815ca97304ac3fe486985b21a7c43485d4a21712dc88554b7809601f2a5ac73119f552ce2d48700a9630ff41e354af802600740b054ad812e02e2a55c4f100f952a634b85fe8f731ee430054a78c5223baa52d4a11b8a04ec5b054a384f249caa50c4cb23a213a42788b64a93f168c20f54978b6a0c44a4b549d89e2140c55a4ab7956e28d42758abca93715cc06e81fca933062c03e5219884a03cc90c54978d7e51faa4ac72f16b1524e2f4806504c1493631b924ca9231cbc375548f810e523600d80cea917064403e548988624802a43c5d107a1521628c924ca90702743188410a903026405e547f8e5e12c4375547d8c6e199aa3dc5b328f31a5c32854778d9e0bfaa3ac097017951ce25f81df011d51c63bd8706a8df18a495c546d8b821c12a35c1df238551a63a5872f19f5519e1f985d128cb012c1eb546387d6174496054618bba0f8aa2fc6c7025611e2a2ec03928b712f4a2cc13302c1515e35f86eaa5bf1b3496f54558076514e2e48238a8a3016412c469f8ce21a7a9c7c457271d490e22d9242a89f0e9c3af88f2a89b2eec676838f19ad12362d283e1091a137236bc7f10c261ac2369c6d70da5512e3af87908e13009c9848708a8931bd437e92bc849f0b44169829f049e16baa23c0dd274d51163e387d30d614fbe299875d0fc2086c9c8839127dd510e1fd92c0a8830124017807d287f49bc1e1485d842604dc42e543d835e1ddc294543b81be038401354398ab250de3f99342a86b065c3af8374a8670e6c96354318fc214cc2c052058fe6118c902542f873e0edaa16c229284b0d9ca12542b8a82072aa14c88b112d509e44a8938a5634ac43c954258fea0ee29b3c38f26cd508e8f384da908f244c42350aba026062c85554218a7614e46ff541f89fe140c27484d516a150765aa84ed17014ade95a92b71c0d502ea058b7d09e62d62a0dc17b09b950662998ae2a82f13a42758b588277140c8e84137827604dc1095415890e1592a09c4e915b1504623f84d4a81f2dac2a08ad2a81b140427b8d92a81713fc27a8b4ea8130d84475540783460e1a9f2c68901de10f29f1c91f0dd14f360b893e2a78b4f141e2538ba7162aa29dac1a325a14e2e6eb84551bb5243636787048c3f23cc486461d8c3a166c30f51e98ce20354420884724ca47a4489938aa75b086422a87e70a7e4eb238bc1710e2e07f4446832e838f03ac12a82d2820b4ed408240f988fe136207bc197074e086407c81c701ee03f40fbc84d107e064a07cc845108220fc40480f90325066e0fb819b1bb54f2e2e28700a52b012412346918d124f920cdc19b072e4a446eb8221252a14bc299853d1ba21a446df52cb8ff616228f8c2ab2671066ea028d4f033614bc6eb85330a7a37446df839f0d2306941db87c50a5211fc8e8419b99f6066ca028dd683371d7c1d389f50fbe06cc2b6822108aa4a1c96588e111c6239c3258649073e224c48e8913076e0ec49e587c9033647c49e680d503e632b20cdd28711c624749e588e111261d7c96586490c9615b41d389f50fbe0b6c16c8691189623cc1b0819b1a4950161cf929083ef07dc5545403839250060f88192a7fb051410b81c883ef376c0fb93f727fa2fa234fc2d90d3d4ff69fd821925294fe616c8bb6a52b1f7c4fa8dd708aa4a1c1ca9389195a4e340ca41f79bb633ec9fc87fb03ee4a549fe483d912a20f29ffc7bd065d4ff667d8be904322da46928d4f028a0ba43af819706ea4f5e9eb81c883ef33ec6ed93f90ff64a5467d93f9265e0d846258d4f17d20b6c997834919f6065c9af8b690432051403881c9108a211c41f91e903ee064a9fdcdd70a822fa29fccdd708aa353c3ef884317d14fde1ca9290a7eb2314473524785d2491a9f6c17127d94fce09882fca7e3) (ReplayFast.packedGroup 6 0x34e8e8846d0b92061c0698eb1031a062c79f85171ca5034e06981e71cfe00ccac3849923a211b425e84bf1f263e74aa883c3114a22bc45588c91046237405e8547001e13ac23b418781a6079c73f80332b0e12648e881b3030e3ac425e92ab1f2604c4aa88f2707864c1ca76418781a611b42ba85790aee051468184eb1a0d034e0f38e7f0066561c24c91d108da55441e188af1072061c7ce84bf09723ac47c9818d0316049c79f8e5301a60514aa48cfb0df6145e142934e81a7561c0f38e7f0066554424c80d3078622bc4119480830f079c73f80332aa2561c24c80d3078622bc411809923a214447c984bd1d62070405e40d39ef255ec0f38e7f1ef255bc7748097046200ccac3849923a211b4712856b13d63e7425f8eb1030e060409395311f4e4a6445288af0ffa208c04b803310be02f405c819d0eca145c069884e93d7079c73f956f1dd2025caa880332b0e12641e188af104627ac7588f511f4e16ec31480bd0a76487a7a8c1e71cfe55bc7748097006615dc2bd8637084602f400a80211b9706cc0ad49eb83ce39fc01981c128e915fea3a93c7253110a62bb857b24cd079eac381e71f3a15fc7a8955f0af615dc9338f790aba474425f8eb1006a12e47c9849908da38942bc856b1f12370c6e589eb1b5a229428984289ea3561c0f38f9d08da474425f8eb10316394c25c95808aff561c8e8846d0aea15fc37c94a1027515fe0f395711f39152e3d2856483cf561c24c91d10aee15ec7c488a5119215fc0f3854b097a00f47c984cd1ece559c0ad454b9f1222bc41c852f2b0e12642bc85771d62130c01a83bf24e23c9c09282b31ea2070ca9f41e788da15fc2758f891156237429795870932081410581b30a8e152c0f3958723a215dc25e81dd1f263d44288878b1ef249347d3457f9f12229446488b12b0e12648e885770afe12f401e8f932b12056c0ee9215249a3de4288847708ea003c2cb8410ab134744ac384bd1f26126409081312b1148567d3852f0fa21f2c2bc8f510f661e2c6e54f89aaa2561c24c83c10b760adc7d3457f8aee14bcac384c30af247443668497003a11b4758818b1ca600dc90a85792aa215d47c4857f1b31561e8e8953b1f26126cac343d580a6175c1ea5587aaa2561aac4cf270d8e11e2214c75d0fc213ac10f88c9024e060423c80d90d822144476893d085250c2ac3c46d0aea15e4ac2cd8d09d6364209dc5750af204ea8e8d58523a104ee09d8dc4ab0b550423651d18f9615d42bc87d50e964742ac1c05b24f554ae2bc857b2a5556062bc857b1f261334a958f669007200c4555551aaa20fa47b3557f8f4a15d42bb84bf0abd55f605887ab8aea081410585770ac21eac0f1557b9f2655e62bc85770af6107420d80212aef16a424b54f3a9e622baabac77b0e0155c62ba85770ac955be2bb857b015a190c211556d8f52158aab2c6cf060555462bc857b07fa0f7c02d8e5288db11b43bd95652aa215d42bb855f0aca12640d98b652ada139c25f84b91d623e4c01a88a3024e556a7d4c4e71639124e2ba857b2ae111b6236956f2aa21f443e5857516d6124c3d786f92941124eab28b6b2aa21ea4ab6446daaa215e42bb8b6316be11b47c992d7092612443668f271d623ea406dc3111629036606c80db0ff955ce48586e8aadf2dacab287a52add55c65b984e916e955beaa8956d8f9615d43ea874b294155967ce85750aee55945c6839f2ac555ae2bc85772a7155a62bc85770af60f741ef85a30036108aab3c021003a04c493d8f270b4653b421185111ef155961d095638f9608141db541997262c743718b90971b5064ab18b890a822e32ab1c5350a762e4aab0c7cb040a0ee20f3c2b303cd557e2bc85751b8955761a282feaab74a4c0a655598a12555646888a6874b0e943d9533d8fce1154943933d0d41509e3b29427248d55462bc8b60aa8b15d42bc84ed09fe14145c055418e5615d42bc8503256d2fce73f85b72a5a5504aa2954f2aa22fcc39c8e672aaa0f1c45288590b8a4cb4a5182850556398c72e8e291cbe174c0249557857e0912aaac02f1c520a149964bf3aa825544aa2954f1cfe54b42db8bf311fa554e45683c0aaa3126424d84911ced553e131932caa8b550473f87cb0faa3a143a584ad0e5e5512aa6c5790aee1aec35e8e772a9704cc24b554599f655145f988fd115a24b415a8e291cd654dc18a82851ccd551613195438b8e49caaa0ce7f0f961f5472c95411d0a1d2c3978cfb06325512aa0ce591cfe12bcaa0872b006a54b42db83c7114e20045f982632a6e38a413a8e62aa83396401a952d0b6e12bc1e388af1072550caa08cfaaa87396401a952d0b6e12bc1e388af10723964aa195492a835504aa2c2b51cd5550672c95452a8155262ba857902a2140caa3c4f11a09551672c85790aee0c3473286cf252e1e94261813d092d550e2bc85770242049c0928e771cca1b6424b55418b8a1c0c38287a50d9a1b3c73d8e771cca070c093953f861a054a248c5790aee1242a9ec131255554ee36692d6892304cc24854ef8d7e04941e388a5115e22ac43e883929dd54e61df9270aa6f171c9a7553583c2158aa99c32305dd539e2ff94e700f554c62bb857b2a5f18dc20d47ab8aea15dc3d5855eaa5b15e42bd83ff07d638a4737952b80b60f7a5f9c5b70af215eca318e6f2616))) (q (q (ReplayFast.packedGroup 6 0x19ce7b5930b1d9d19360f085750aee12fcab6462d87fe530a300c4bb0921152e069846f87f60f120b7d3c7078904ee0088ea102de04ec75284271d4a02c406987d704221f2c102857b155a3a3a203c23311de1b1c35f8ea909723ada09dc03301a616dc1f583c5115224144578823013202c42ba85770af604ec2b0855f0f5606cc3bd8eb5016e189c681864c8277034c1f580990af2101c395872f1d6e12e475484cd02762d82203c03301a616dc1e288a7100222bc4118e010aea15ec2fd868d08ca03cc05c416f80223a840b7857b0af23a749858e89045e034c70085b70066157420383c5115a55f475a862710aa1aec96b8ea908de152a203c0d31d3a157475080330b6e00442bd857926163a2470084990792229c40086010ef6101c75a87a50c5a47dc75b4407915224142db8627080e1932300c011016215d4102820b0aee18040f185648c5b09a474746018932152c15a8eb48a973a842a580d28abb15e42bd83ff07be016c716454b80665494203c6971d1d05be04c852f0162034c2ba8205041615dc2bd854b0366078c1c485b7006605bc24c855d079237346d78dd3114a22bc4588823082202dc313862d089608849b1416f9d3a081410580b10a96078c069816f1c5a016c396927b1d6e166c2d287a90e0d05be01985b70af615e474e930b1d1208bc04c8e011c3e15ac137804907fe101c1e28eb7114a229ca9d885911621ff44008ea9048e10440b7812b0c0217fca61862d0fc619ca2a5c0d3013215d42bb85b700660fec1e288a5116210443138eb50e5a152c75b472d81a60fec3e587d50aee1b74397874b1b3d101e2da804904de00ac04c83ff078a229445788a710b222c440b8801048e0914208840d00f618042ff871101ba19c431680ff0e5a4e042174011816208141058011080e3ab40f28df69c0315e42bd85d30ba23a249858e9c9bef3adc06987cb0aea1f543a5872f1bee2fa429a8dd69bef15dc6e84def8af215ec2e985d11d864c2c7ac44938b2e164ca88447180e202da203c7d500221f2c3a5847101a6101c39780330b6e129c1e488a710023794249440781a6101c2e985d10ea9101e06983fb006616dc25383c9114a22c47bf8e01114e20043ff87d50f961d2c2bc857709261ce47a18def1c4a16942cf8df7077e49c4798823311de101ca518ed09db3016404544078aea15dc91883d509d213c42038b889bef15e42bd83dd1ed937be2ba85790aee13047cc85111bea13a46f74de5806616dc2ba85770b2a174c2e887551bca12cc26083c91bee37f445585332ae5379601985790af6124424c83c91156242c37487850f1237949858f47056a3daa6f2cecf056a3afa3aac5790af63b449858f6c892700cc2db85790aee1d547bf84a7079222944588e011db20efc9388f31046623bc6e885750af215ec2038de91bca13ac2494ed98aee13047cc85111bed38962bc85772a9538062bc85770b2e1aeca6a954b1f311d5601985b70fa21f2c2ba857709660f24455890b0eaa13046fb8dfd0a6614d43748e0117e21aec35f86bd0f620e7473f8f228eab15e42bb8133092e167c020823904c6510a238c01101a615e42bb8fa30b6a07a4238849900660f2445388010eaa3e3c09984970e5e510c2cf826324791d56008875508e1340e079868d08c911c62488f8f1f46034c3e587d50e9612743978dbe83d315e42bd85d30ba2061e765930b1ec50046069801103d2061c2384473808615e42bd83de88e300cc06985b72a763e3c04c85790aee15ec2368db71b7236ac4f383c908e211cc20388a50ffa23bc02183cf1db111b6a9d849b1f1d0e9608b8464830f07a43e885b7074a129ca9d80b108da061c7cb43a58942543a0f4d53b01623dc47ba84a103d23df40c3c575040a082c2bb8db91b7614cc29a8dc1030e2f7a0f4d53b1ee23dd425087d10f9615d42bb86471b7236ec29985351b820e945ef41878f4e07a2008c0111d5a3a840c38eb513d71f2c10282b5076d079e40085fa830f026424c80d30b66189c01983c9114a22bc45488b1104624140f340118932034c25e89eb1c4a00440c38d031d62394e1b5885e9a0716cc04b8231097a1264681846d1ee23c8436380330792229445788c91e4d11b601983c9114a22bc45488b1104624142364d039eea00cca9286971e1100460698499097a27ac71280970462340c7c78f750c6216dc01983c9114a22bc8fa88c91ca63ac4792812b0d8e11e400888ef099a010c76cc5cb24f63d8a681c0d3093212f44f58e25012e08c410587d11db23dc42db80330792229445788c91dd2165c7938d031e413c9e25e8f71093215e42bd812b08f20044266804307be3d62774c8c923ea025c1188e531d623c8409586c708f2004447784cd0086172c93d8f589db318c42db8033079222948fa88b129aa394c7588f23056a3d341b6929c9d631b3c73fc1310605394e1b592b89c4b1f441058ee31dca3b9c2db80330a220f2445288af115222c44648823120a53b42368ed91dd6340e367813106060ad41c349eb897a1264155818701a616cc95088a9120a27ac7ba862728f23c224f5d2a1115224144578823114a22c401980d30b6611b406987d70fa21f2c15387b31e961ac477d878b0d2e3772236c0990c4e079e208809929a5061e2ba85790aee3df47d08f970a22370c6e684eb16c5) (ReplayFast.packedGroup 6 0x3bd475f855f1db9166606987d704221f2c2ba85771cf63a0c3c2878b1d0a39ac2e482a729460b4472f86b11cc639742afc2bf0d2e32fc2998cc08abb3eac7d1878b1ea9104620887850f123a0c1598f52882339ec7d0878705663d3a207c40703d2004406987d70f96081435884110aba103c2888e7a8abb1f2c10285771c261a5c741851185660eda207c4110af215dc28886971d0619cc15982a908523d4c7758f7d081e08c41df92711c4a3cac35d836d0b6e215a288c5750aee4a9a208c5770af6398c7888f0905660aa42d98ef51dae10449338efa882318a4901809d120247d4458929d08220db42888ef12ad63c12207cf7d0a223e5a203cead03d23ad40088e5901a61f5c3e887cb0aea15dc15987b31d1e1ac434b92a683d3004415b8bf280230044a9881e913d6004406987d10f961f542af8eb70e961cbc2038ead0f5a1e146ef44079d6e55bc74586291c0216cc1de840f093215e42bb84c5254249c445284071d25103eab78e8b0b6600cc2ae840f095a0f1a2afc01103d2034c4f585992ade3a2c31480970b6600cc2ae855e8bdf12e4a9d459983d217244f580112ade3a2c0698e010b6610142bc85771d5a166475486cd092e005c019855d0e1a1e0c13182388b3307a4756846b098627ac0f485c9002255bc745862901a638042d980330aba166490f86bb28e107a6069801113d607a46f786012ade17bc326849b1dc91936ab7864d1dda16cc01983fb078a22ac485956f0aea15dc39786e90f0e1dec76e81e10ac917be06989eb0b6600cc00881e907f60f144548905115e208c45291f51bde14bcab787cb0ad61f542bb8231012e18a432685ef28de02e490f94750ca223bc3a583a706d64f640cb838f04321a3c34985cf0392212c49e4def8c0216ccab785970d7600cc1fd83c5114a47d46f786bd0d8e19347988eed02625454a374def8b6600ccab78ee5012e157e90f877b0abd379607984648c9b02c4326440f8c52025c019840e91e34f0c96041e981a655bc6f781e900663b9c2d985790af60fec25383c51156229c485880111e22ab4776932d04c61e0ca3185d31dc24c2c75c4aad8f0a1ba2478c0330b66165435d87831c4a098c772932d0d7a2ab20f4cdef01a655bc0f486bb1c4a387c556932d04c616542d980330f070fec9e241e99bde034c2d987cb0faa1e0c3a588f11bca07a2478c629046216644778fa3114a12b49504783a65a098c31480970b6615ac01988f10b9a173c2e981e907f6129c1e2921f10be229445788a90f061dfc1d391f51046241449e8295295a51e443885d491e318a411885b311e22004a214599806618a4118859911de489440e88a528ea150c9504e1f8c5208c42d98df703d23e3c25186bd10ce4a82386c629012e00cc2d985750ad615dc2bd921f0bde0f143c1877f0e1a229445788a923ea208c482946f052a51d4a56950b0ca20e9c29d854101aa1a3c6f39381274d37be069872f1bdd37de25994d724364a826f7c72b01a616ccab78df71dce3e8c314803307f6172490f8def2ae937de06987390b6655bc55685c9265a55146fb8edb094e0f04a518285114e3b5c75c8e351002174ca544df7aa8a1724069872b0b6618a46f787050e0212643bd86552aa6241a6f7c6bb00660fec2f7c629046216cc1e288a5115223bc48285ef0ca12ab62d98eed00660fec1e2862911522414a3c8f1693d7034c2db80d300223ad4abc8f972ade3bac4f586730aee15ec20d862100662ab445283c48c9b193415d4aad84622ab2170c2bf05c1367e01081628ce715e42bd85d30ba219ca681c02102b52ab68fa88ef25721b1c35e836b1e563ac47d549ebaad20fbc7b5455d8aba0fac74e472d915e208ca564513863a220c44b43a58c5251e209dc13102b5004601980110276180406987d70f961f541d285130dba27ac3588f7d1f2e1af43a5849d0e5e02642da820507920fec98788af1156208c48580b9017a1ba407983910335144e09d801101a61f5c3e585130d6255fc7bf80990b6e198c2afc5750aee157c2b284990366152e1e493c70179144e1d2813b0022144c2a5957f1e2d152e008813b074a144c2a5957f1efd152e04c80d30b6e55fc2a58f8d08de04049e4454b81a616dc04c85750af6152c232849901e64f241e4454b81a616dc2a588af10461cb2289c7cb040a280c7d543a58276004406983a50a26126425f8f7f1e2e1a5ca924513955a1f2c102851314063c5a289c627013216cc2ba857728f2241c4108512955b1f2c1028f7f140719341db43a58fae1f2c32386b101a616cc008813b0c020e945568f711bde3bec35e869709460f2450188a5115223bc48286290ca63b8c3c382a71e952ab606985b30aea15dc3138aad1046242432a928128f21deca9a8ef4955b02642ba85770a2702f40d98560881f15d42bb88af1152208c55643a581a612641d285b30b26189c77d869725421cbc1fd81e783ce229a1d2c49901a616cc1d28efb0d2e537495043a58f96004409d84990fae191c35880d30c0214bc05882110aea08142bd9525081e1a5434b8069074a3c02207c0990b6611bca9288a5115e22a434a86971162208c4828f05081e1044a8480bd2502144c06b821926652ab648280bd0caa06cc3bd856290ab0ffc93647ab8ba6012413782448e5b15d42bb857b0ac211940d980f3017d)) (q (ReplayFast.packedGroup 6 0x15ec5a88b4f16a62d345aa895f079e180438680d90242049c0928f23282e1b3ca7a875281b30f3c0a680d90ffa086c0cc84090ad6133c2668e23109e1452386c57516aa15ec5a6857716a62d3c2bc8b51006a0f1c457881710721b742f786cd092e393c090941700f24bb40a686f908964fbc5ad4601828215e42bb852f0a6a130c0a686cd0242125a2f8c6cf0e01127e5f68bee88571724215446b8b9200fc215c279047101462f680110bda17c42db820f07de38840f485750af215ac2bd84af078e229445788ab114e1ffc46488391216234c400846b1d961c3424f8ec7099a11e423b89db1b0636641eb86c10ec20364028860107de053495d87350332086c0fe880911ee23842158580893f15e42bb83bf24e217bc24f470d8af215dc09381251d8e54e475d4601841e0fbc0f485750af215ec2f695410bf61a343008d831b32112422f8ec48c031f2c2ba87d5099a4ad476385ef0e9511ae10783ef0af235d429785ed0be2083c1f785b7095e0f1c455890b115e20e40a085790aee133476383bf24e211ac75d84c9024a1b3424b8017003a180438681c305663afa386c125029a06340c58ebd1c6219ce142808a8c0314bc0a08575040a082c72e81e503822f5c275814c8be300d4008455d80020f1a235c5790aee17b41df92712a763aec2358010893f3aec235d4971da1083e2db849f0932083c300892d1156242c2f68011028211ac3aa84c50bda00442bc8577077e49c4a4b87d088d71b7424f8499041e180449688a7100222bc41c83ff0bda0044235802d03d215d42bc85770af6062c5a88b4d16aa2d4c976814d282e13a437c85fb16b611249f7449f8bda157424f80108abb17b4008820f0c020ffc0c58b4e88d7049c092846b0ce61b643e8449f893212c424f870c841f54ac107446b8af215dc0908127092e19ca107cec1041e166c13d934e841f1f2c3ea85ed2b063b0410787d108d61574008864d0eaa1d342e5c31729691666093849f29a1083eac18ec100b2083c3ea82e70b320d0c13d825e8b33560c760849d10ae19343aa83111d8219343aa85b51d821afc2cc887d123651fa0f4c5ed0b96174c2e885f10c02560c0f4801088d7560c23541e98ba617442f8860103d2172c760827b269e19342cf8755062e0c64188855d13d61f42326c27b28a917c62e8858d0b9617b442584030c9a098c13a85f1002200b40c583c7115e205c419927b1ded20ce0088141005a1f2c2bc87d50aee004c021801d047201e42cf85c901e6125c3a584c5156119362e885d30b9620cc2e985d10c9a1f44501855d080617b4008827903162baa501c1e90bda0c24008464d880617442e987cb0faa17b4326855d0ea6064439c8b588c9b100c2e885d30f961f542f68857031619343aa874b2929193610287cb0d9e19341c483b68c9b174c2e885cb0c9a27ae3eb82111d823d1c199830105fe00741bc82d104c1215e2f680108fa315e42bd87d08e1b1d54a9d86728b330c8c1998f1d024a0bba235cec104fe0164a7e41e98ba617440f485990ea907a6425870d0ba2174c2c685950b9615e42bb846b0ce60efc93881e90d9a380424b803507f6048400e83c725da49ec452818b1d82390c78e887d10ad20ce3268ec0901f203c4194857aa661272235c84b0b1a16541fd885708d612fc7008127006a4bb41e388a5115e232441c847902a613c40d985750aee33ec37c856488d7215c23585ed0986240e0a0801090af0fec42585ed002216342ca8575024e00d497683c7114a232423c84eb1a01212e2e885d30932212c3aa953b093619ca425c5ed09620042386c5ed0022174c2e8855d0e721f542f687cb0ea615e42bb857b031a25c43868127024a19cc93887d19e3a4c2c75d470d8ba2174c2ae818d0faa17b43e587530e7215d45c88579170a137c273858d25d919ce2bc857b1d8e4c2c7af464d8af215ec1ee46018af215ec721930b1c61166636e87cb0faa17b4a34455d8af215ec79a930b1d79127613f92d889272164406449184620afc4904411881e551c58e440f89d2140c58d41e9897a1242008c0110f960814288401183d2004406987cb0faa39645f98e830b66104473784931d0a553424e874b0e5e103c34b8e62893b124c74280d3082239bc3008e770f9615e43ea874b0e5e133424e8df289271f2c1028a0288232fcc74180d30f9608142088a031d0910462bd85792616397424985b30c0239dcaa6849d0822246c2ae855f8e5e1ba22aec5750aee1dec3c3856303c239aa249c5b3093212fc742952d2a9a104445283c08823174c11785b311de101c3138e5f2ade39ca207c5d10c0239dc2bc84992a5a13342fd8a0b11f21ffc464849311dd101e11885b3294d07a600880d30fa21f2c2bc820b0af607a4203840f0ef61eb43d985c9265a0a9c15982632866397c7418e631d6218a42d986971cca193c480890310b220042088e670aba3974985827b1cde38a42e883f3295115762e982bf064a090a208c5b30566528c1428e5d1c52174c20194a8881f101c0f4801101a61f5c3e882110f9615d41058577081e55842cc82b305521ac41688387082215742e48eb12946157c7d08ecf1e223d4c7758f2b057e0db464885331925157e10587d1070e08443eb82d10abe3c247928f4f1dce3b2c34b836d057e32522afc2110fae0b442ba85770f16) (q (ReplayFast.packedGroup 6 0x3e266d48d431a363e246cd53ed8ebe1f749f64c15828e305253cc4fd14f1505e9458952a81b140c4a3540b8a5e131aa01c7a70e0d4fd62ec8618a7e305ac38682e9203e21fa9f4c5a50b521a2a9f0d2df25f14f760e48937926e4b129edc343068205dc12e53d7841a04729e8c20d02354e9e1c580f6a723120426c538183fe0eda921c54324854d268f988d6a68b513c3af838f12561e3a999c543264b39641c7819727ad4c3e2ec8614a5ff0d8476d46018d0a180297dc49b21994bde1169424a5bf120496cc4d909aa05e41f052d7877e0eec26a52cb877e1b642d7520786c24f441259206a57700dc04552b78d9a1c1295ac48109a94ac637286e318ad4a9649592c4a53b13e45c8527b9bbe1b9467e4bff97fe14145eb5203a40635e2938c52d040e1372935c1491741498e6208149182537f693184fb0a0214146fe52639cc6364427e8da2a49b1b843718b18a4871e3c918c937039148963738cfa993f141464f521f8a02326a90ac4ff16d1480e2828dd6a3ef101429651e991160cba8ecd3652649474655285031455223e2b9816b0e22223a888c56f1f3943fe23086b2a07b32141748c92a04b12fc0474fd1828a3f4280fc887203d408e010801d01e1407e449832d057e0dca808c17b068d3f461c881cc9c6b15f471a4fab8fca1b8c7d3c5411c960e44958488f85d21d7c3ee888f1c0d3e761d49426999f4bfc2c04bb99772051c6674bef8a062fba7ccc1450ea93c460ff85289b433c446d085051c293e5e2ab84c89f270f2c70f4f8d82d6381a7c4c7df1e0137c62758df082fb47fc0be4f7f88b24d127bec13904253de63be88f29ee30fa480f43d98bae0f627b6c1af034e12527b5d02307de40ea7b3c17b06893d7e2eb951c9eb304e41bd4f5587fa0fa48114f4d828a064a3c9c6e30fbe21144248923126a4b143c987b71e993d4e29785fa9ea31b8c72592f70e753d3e10c85411c96073447288e301fa20fc9309402839b1504725926303993d3634b873a9e971b8c0a290b89e8f1f844214f43a61649ac1664f3f87c203ac1664f359e4201943448a9e9e633cc479a8a23069e289279ac35506b629aa798ca7f19f60d3451a4cd59e6233ec66a8355163d3cc6798835b069e2cc2798cd35069a2e52795cf2b202209a47e84f2b84ea099c87f4b7789da13e45bb4f278a9a17ea791d1f3068d3c86032825c80ff49bc03f4f1d80923b2a440c88111113c5e81283eb2079066e0cd8e1a86f70dec1814f118a02140c6d34e639cc6502a559ca3709fa2aca782c14b214d3c063af93ec9df7327c580850319411d863b08dfc9def33a42818b129deb1f243e987529de30b9c18d4eed802a006c0454eeb8e2205ac9274ee990160f3a772c8a50ffe0f5a771c87711513b860f0808e9dbb083408b4edb84520ee276bc137092d3b463e487d30e9502fe13a92a4817702fc00180ba9d9700bc7654ecf80b6544a765c07b1d8f49bc9364ec5a222099c81e4ec3886e117a760c0e305993afe0ff8209022d124e01783ff00921eac249807a9d7b088c0f14ebb8866496275cc05b07c13ade35f812505e13ad691c84d89d5354841e24ea589321c0a750c00f01793a7611181169d2704942044e8f8092229445788a710b2205c40094e68f0716dc3c1424fa57a093a38bc5710e2d3a2e07593e89d130b548f4491985b2246217cc5ad05f13a162dd921e9d0716d4a6c4aad8b722ab2237c03308dd21a633888689cef086ca154e738a864f72421c38d108538a62568e2895631764558496b88a225aa39ad2fb0e69072e29a81ca879f16dc1e74e6f8ba6547a735c0330791399e1d5949a9ccb14d4a104e638a06503249dc3ab1275397e3fc83b893b705dc4ed4e5d84de53e272cc38f2869392e10d9390925f1fb4497492184622482721c4bd25bd38f6072924290ab16dc42a4d479506352c2258d469c6b30fc2258c469c63025c31482949c5b0ff425783c69c5316f4a584e258a321082711c041297538868ff81629c3f1ca49f84e1d8bb2176c3ec4e13844a50ba680c5551a01381e388832e9c03170c1464def8b024fd42174d0188fe325265fc021002e044c0ed80ce992b06942944bf38fa61f3c36d92f897db018c1ef448d803a05d42464ab18c6616fc2d74a9f8bc20f82505c05f0425280e5018aa5088e36c2501c45108862a7a4f5c9eb08a2113c55349eb954a114c6ea49db84a20d124b5c4551af5215e142808c909f174c122484b85124d22419c6d306051f562bd80e504251f464b585ae8ec31cac95b941c8eab2b840a48bf08e6b47645c891d909ca381a386c2e906391a061d092888c031a042d745fb845a4b2a2f7c0ab0a4210822b5c7e90e9514562bb93da876b08941da41cb8332072a267c221089650c20e5c21b039511e62138db288131afc17743cf87d64c7a107d3c3288501462f680510021036616d810680a3014432684af041e0fbc0a080510aea15e406c83cf0a5e10242619584881315dc3668579092e005c0c6818b085638f21e7c0d9079e17bc0c58e4e879f036410784af07de16dc01a83c7114e200445288c90ffe15d42bc818b1c9613340938d99043e0f2c0f4856b0faa507c0c584eb0bf6392c70e83d108f219bc22487e70d821b1447993e081b3083c2f684af07de16dc01a83c7115e20e445280510f9615d42bc87d50aee) (ReplayFast.packedGroup 6 0x1be7c4806f03962d92037cf891942072c87f806f0f92261c3e982b3046e13f41db92f909e22fbc100939117e901be3e4806f05660a141d9406f8f921174a70922d2a660d8415b8ca12a6a11740e5867d0cf249645ba90ff270a05143e787c9154a085ca46867b0d1a1f4c1598235046e0aa41db80cf03fe0804011838725f201bc1f2939126de13f46ff8df50a570e449ee406f89e2051410b87cf0a56511c5be936f00de15947e2452b8f9e1f4c297852b1c064ad47328dcc9c07380c29d8e0896fb051410b87cf0fa613c4a23936f256a159438190d321822df486a54479a5e35746398e08a8430e446b4540f84020eda9c2c7c92a8a1f2468587dd0f9e19a4669816b177e0acc1549381070d2dd63318b750d6543fe0e58dd69d77191c9b34949846e25226f9d5110a0a2a62650cca108ba072c7c495109943072c6508f891b420b646544ca188ba072c7c48aa49733085c58cc14518e52b5e31986668397072c6f9867d17322b5c225850316b92b5e3e495330f92384c6f9867b0cf2072c3f2857d0ada54d422e87cf0cd21f4c1b082b7056608dc15486b3076e2dd40ff8201070e140c27a840f25ae1364a0785af09022cac58c924d16fe2cf4a108ad696eb08d46508b749c171174a8e4df39be6072c22e8b569be7140c0e54b9988ba072c281857d2a292e2e33285ae96eb19e475d86630f9e1f241598235046e4b9c3d980cf25f20284a9f41cb8afa54d4058845d1be628d45ca8b0b0cfa3ad45ba81cb1c162e620e5c7c91c262b8467d87cf0fc20e444218e4b168e23844718395118649841d983b7288e072c1b081ff080a4e145c54df38f92384c6f94e0b8cc643fa6f9c7c92a8237cc70583492a6554fea4d86cd0a5a15826f9c7c907420edc100866316021f4c27584f71be64b5c26c82370d9a4be26f9ca0d1be6526ca9f4e0baa72550433e8eb50f92382caa2c3612a653ad62258db49c1702c45f4821f19f615b43e787c90fa605147e88d3702d64e9c6b78e0b072a0edc0ff82011d6a0e12aa0cb052a7154fe37e92f8aa73117455455358f920a1ca99c2b3076554b663a82d91a1124de3f2952b15be2d145cb81970a821d7c49b8e76aa570b6422a8ac915fe210c586552195f60b6458f551f85b2321a582c50116092ade46b8ab6aa3b140ca8a4ac1972a2a6ca858ac09efb03c47be549da9c248b2999c13d092949265018a9087b3014c1ec4e15806e021a5bec6e52a491d563aa8ae116fa2e645a3821905d24cca6d3c3a10e25328601180ce960f330c16c8e14960b369c16c8ca096031f3c3e49248945f19f43e9895516024be427c84ed160a4b7c5834a2d945213e42768a2d25be28ba9f8c6e327e14c3e351930e956f527455b951109d228baa8ad51514692d5e27f8b56aa2b28a427f8a3096632cc416c8afc972b2e5458582d9146954465848b8f05b228c25abca2916ae0b64580550f898a132423f8564aa1714142808cc305b22af265dccb9198613ac65d4cb98a0613c465c54f9871a2f22a46c013291953b670a8e1b0a82300aa73cabd158a15045274e0d8d9a4a5a65ecab91c1a0b6465e52718f9e1f4c9384d318c1e19843594c7385d24c925e3cbc719a634cc6398d30a9bb1f24709437b8fae1f4c1a382131efa0dea9f8c1450ebe4fc241ec16b05d220f472c54978b8a199a7bec7d7026a3df222ec45d0f920a1476d4bbf977e31d46858cff19a6525c66f4c73842e31ca41ec83d0325536615080aea9a70a1413d8344815302a4a615497842e0eac0cb875f0e2215cca755481a7f6377a207c4e9081e2e1c59f884315b1382e2758bf71fa2382a97fc5e107c9468e8d1869723413e663e787c90f5e52043824487890e14b2493c36d124d1d567cc8754890f14ac243856888f31a6423c445d8f921174a4b811e88bb1f24a4b845c9f130acc9484ec387f60ff480c445d8d0211743e486690fa63b74761822b08b2045c0708a9f09b64a1476d92ff072a0d24a698f88a9af13f42788d8ca9a32d3c5a884e316b13e26a688ce11aea13c47c454d1a9a22c525bbcb7709de141427d8df296ef2ddc5be84e11709534ea6994d589de14146e454d396d213b45b054d1a7da2d62a61c63d054952c63ea845e9d8752c422e8ec2a977088c0658116a96b387ca5254b18fa63b743b054a9a696117aa53c5e107b93b761008edc80cf03840bb8066a8e3166ca3854a1966a0ba45a44f999f32052c5be524d8dca49345bf549b8f9e1f2437a87ae88bb1f2422e949785664a12901d20316c95256a1194a485f3276c17c5423a5ae508a9f6cb5b16a22cdc9f68b24a7af08049eb445d8fa608a408b820d0cfa19eca1384db023e1174a52476189b6529239ac7351cc61d829e8c6cf27a152063e787c90aa61eca7c4cf891b4d327627f84e9193951fe27689dea8f30aec1c282a4839b086c0e6530f8b7e4c3aa38c59d0d1535960cc81971ac951a62dd8ecaa86b18ec20f542f8d9e4a5aa15c0a1013e084a71ace3514ad509e02f83e0a8431c449a253bf83fe4efa9f0c4c309921b3438053d1a5961312639c14527b931c610093d0952f1f3c3e483990f5e4e8436781ff25a12a568ef944a929319ec33e87d30a0a13f42788949152a4f8454b499f8cf619f43e9899f25f213f463892df09e231caa0fcc8919064f763ae853b03324f72a0ec35518d5))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e3e984d883332cbc58e87cf0cd206641c28f011685066659787cf0cd20b9c91c93cd0e2e22340cc88a1171247dc216431d801a375c67b835b17ca066c18e84411a621d64080800d0eb601bc33e8dd708ba33dc0a286e3072213c41eb83951b8a10141b090650be24872202cd470f7e34821ebc7c90fa60edc444906b04021c049c894a4863b00345ff819b001a1d6433e81cb0eb6375c10e87c90cd21f4c18e834906b60d541d983b919fe31d46698389072a08042b983ab0f250c760cd800d0eb21d6c33e81cb1bae08743e486690fa60f5c20281450dc60e44278884306c20ecc1dc839504020d0c17391f3063a221443f88a1112610bc72c83cb28363572421c19b001a1d643ad867d0396375c10e83d7080a051427883910ae61f4c421839511022f1c6978d0f274e059c26c847f09fa34b2440c3910f7e352a421c19b001a1d643ad867d0396375c10e83d7080a051437184f107221f243e787d3076e07fc1008843070a22045e38d2f01f2222604787032171220610e814507224f7427884fd0f7e355c6ae80f91ac1210e33487d305ce48e418e888510fe2284443842f1f1a0f2c26e8d2e880b15cc3ee87c90cd21f4c63a83ab080a0d841d983b907120e54100879399be0d0c0cb875f05ce47cc1ba889b114207f4217816d0796506c682440598ea0eac2b987cf0f9219a4669816b177e0e541db81ff070a0b9c91c8f8d111a22840fe842d033210142968d0687af08743e487cf19fe05141c884f127ba378c6f387931a520d841d983b9243a0e540ff82e723e60f5c6a94793843a05141c893dd1bce13c46f187c90fa613f43df8de11aa603e41ca940e8eb719f470c8c011a1637ac1ad85730eb6342c0a2835b0f9e1f243e98d3302d64e9c6b48395076e07fc1008385247213c426c8e088eb737ac2b98c010f92342c0a287d306c20ecc1dc8395040235a41a193a723e605b446b8e088eb300340cd867d08ba1f3c55e8abf14e2292c1ad81450722085c9ee84f115722ad43ac8a7d14ca0e540d7952924024dba3acc217028a1f243e7836107660ee490e839503fe0b9c8f9879307af4c942978528801b066c33e888111122dac5b4800d08962d72006c67d0d1a2b4c3f082210f92098c3e786690fa6150472588e511c2220c46189370dc60e4442193ef12ae035c6f7842d080a00341a4834f07660ee41ca81ff04022d04591834323e614b2006c5410722392c471891d258a1d6c3ac87b71f561f842748f5109fe17442d994cf11f21ffc477800d07ad255e3e787c916762dc41ca81af07660e141a48ef0926f392c472888b0a821f8411087c90f9e19a43e98b1712ae19d406b8def16220f2c1ca83b3076e0d241b081ff04022c3c1c282e724724f3426e8b1a9113117451548818a0622040cd867d19f6377c75a8be9028a0e442a087e1043e1f243e988431c963d3c471834924c20ecc1dc84eb09ee07241ca82011abe356c07c8d649103140ca9c482b8cd210bc21683cb080a49c2289c053048d066e3e48e1308ba1f3c3e487d303360d841d983b9265e0e241ca83a1042a07fc100834305ce47cc55b8513172a5484a8887e5126e54ac0808adf168a210c5cb45138a2620ac44082d90a062ff2440c503176520ae9fc8c028a2720ac2898881028a140c6b38e17264a4f742978529197922062818d088a270b64440835b028a140c6628c930dc6144c72c48818a0654b2415ccfb160e05144158d6b144e386a415c2d90fce115464b884319911e4e2818a8883f3150c9ab419b88ba19a45608389072a0e84512819b0f26548459883a90e220d3c4158adf168a2e5c174875f0fba07e2415c7e305b254ac5648aff161a5444174875f1cb217ec449852f25491e4e4408d23043a0b645d48c6b18f632240a2835b032e507c2818c851e4e31fc2a187931055220633483a906aa1c444408cf9146630145e787dd03eb0ba43af8f8d1112222c44a88f503ea0dd2519c21d028a1efc6b684fd0a064f746ac8d671e4e358a3dfc14502d60d543df48818e2219a43f182d911022e9c5d584fd0a062ebc5d98f2722222ec2440c2d906aa087451984fd146e140c0a286e327ba22042fd852f0f2607240cb8c8f0a9a3242440c355192640f438688811f1928de16c8c6e946705ac1aa8c79193205143dfc2e9032e4e9c7c687bb2a2e22220cdcb950336547c69a419b843a33ec3df82d91806066c6b58e1b028a08b41748a27a9da4c923dfc16b069a325c5db8cc905d2051472c93a7112e1efc8f44a258cd23cc45ab8a471466289450f8a23144e28dc3f183a90e220ba43af81f99cb2225c44a888b127207e47034a4796ae291c51e8a6b1502085c281814514fa4f7453d8f2714f1291e5ab8f31148e29cc5268a6715164fc45614a478cd22d5c3888f310fc6140c27e8a650bf629d45428a3b148e28fc2a6911114912a16297821714de05143c993dd0392065c542854d150d29d63888a7515662a3c2a691111575299655f8a89149629949f88a7096af2e5467d8a7f149e2a345628217028a0ba4992852f0bf6539a54aca9503412b069488ac0960b08042c44ac188ba2c1456095111b420b64a858efa95832b0422e850316ad2c16560845d1be6382c560c45d172a2b045828b0697df140c5b34b7d85fa00747be406fa9ba01ba5bac55126b9072e06b80d51961) (ReplayFast.packedGroup 6 0x18fc20d4ae38f9e1f143584adfa692487256dc17b1c3e235c55a8f2295b31f143e6874a95ab1f3c3e286b4959f1834303925c959b1824307925c80a3014406941558fe21ada0a7c155000a053a564c5dd0c312b16a828ebd0ad12b0e0e081c521212a3e1dd8a8e958300b4716446f8b6e11ba516c1df14592afe3909390957b0d547c64abb8cee4dda246c72109192ae60178e28956f1ca47b34ab58bd23c821cec39d276921761dd885c956715eca8d4aaf88a64eca2f1c5e31e692a5e21b8a9e944b1a8c5124a8f8bc216ba546ca8d1bb51cb639683c4951b2fbc6ea4a8b8e661ce48bf4a8982221aca53fc017003a022a222c4ad095e427a221ca7f088a110c6d94a8787d20fec1fa91ac9277499449d4a85895a12bc540c49b219d29465288dfa94ff11146ea4a3980b228e253ec2070a5129ee46d88a88ddf16f401a84b7261a1bba4a4c4b50966427a49bc937129129e6353811e94eb1a9408f41198456116408c4a7181c6045a535c4fd16c929a62f1825a94a329445bd8a6589be2e0a528c4f71be1293e08f8ebf1dba52c2526c4e518b1292e7f6914504de438a524c5d90b861862523ce31223d1a2e2f084370d1529161ff83ed235d1e4e3c98d7a947f12cc250903289270afc2494a3d824e12949764a398bc6097251ad181096e4272249c26f092528ce5198fc309463f2a519c4b7094a40ca518c6951ff928be00592ec945b00f425d9320944f0fd41fe8ff4944b17644dcc5bf0c31267e4cf8ff507fe45a24cfc3f707f23fea4abcd9909ca2d523acc7591af9252661d8c370a062baa49bc93709fe140457b493795e6141463145f98bf217dc6ed48eb91d640641fb901691d70ffc1fc91a080ff49b4017807e918b00d425b923a91431b64999489d8c52025c9d780b8911f0fec1f49158911335cc5a584fd1af922161fd83fd1ff522065bb94d129ae364c2728d9a90871f4c2f092d9294d20ae25190ca8f87398c6fe8b55253a2de23c9c4491ae11e467db83ed20d91d662818b4a8eab140c5684717a4621e42386c3bf0032009436dc15b0985121e09986da88bb392c44e81a0880b03e42b243d78352121a0fac5650991066e2e285f081bb220c38640a98c7610cc20d406f9c0e07c41ba400d8f92384c0cd800d00de198c1d082bb046e4a443e78da70cfa19ec33c920101ba530c05480230ac2526c2d740dd8f920e841db81ff07660d849488663152e0374968802506010376331867b0cf21f3c1cd823725ce03742d740a980de198c3e7823725ce0aec7cc80a90d9a14b206ec7c90f9e1ecca4d86cf27761582006c1f50336003406e940925220e241ca88eb069211741168237080a03541d5867d0f2619ec33c86690fa61d5438b87dd0b1611041eb8ad51596254c5688acd159e15cc2d787110ebe13b47ce87c315b22b6c462848910550f5e3e986790cf619f41d580d50e2e1d543348b150eb2210c4b3895d07ae256a421c67d0cf619e433487d30b5e4b7c047870317e612242b38e7316da2cac59e83d78ae60f5a3acc3ab27da1d642b984ed167e0f5c596475996522cec5b7857107ad1c5e3aa8ae3164225cc59a8b49043252842d781970e2e2e1c96f808f0e062dfc9268f048eab25c45708cfb16662d1c2d782190eaa0ba40cb92df0e2e2e12202c67b145e2c2a0fac45d01ba28d44a3819b0cfa19ec33c87d3046e28b42d740dd801a066ca04929111d60e241ca834901ba10143ac8669108607d42828bc283eb1f741d4871103ea14145e448438a0a2eea3acc40501ba14145ed440581ba066c4c4867d0cf61f4c5ec84ef09f62fdc5f892df046e4be206ec19b001a0374202875910861f4c0cd867b0cfa4a441c483951102051410e84f127ba1174a04822d0f2619e411b85051a2a26e468b85af1e4e12243818bf29103051410e84f127ba13f43df85051a7a34fc96c847f1a75210e4759291072a0e24a0483490cfa19ec33c87d3046e267c1d580d510862214666857302d613f407b8880910b15cc3ee821d0cfa19ec33c86690fa6051c44081970ebe3bac4d28bb909e216bc96f8cd09103269c66d85af09e24b7c66e48438a0a338a3acc7590eb74a441ca838928121d6a3c9c2fd00422df23adcd270f7e14146a247598a0a33b2202c19b0cfa0034a049291072a23ac1a480dd19f610140a283890cf619e43e982370eb215cc0a2875b274e05ac692475b93a2350c2d784ef09f6357c96f8d5a8eb308746598d891a563554217c073085b05ac3af82e90326407c41d4405828a37b469b8d6f0ae60c760b593a681bb066c00688eb06924a441ca94090cfa117433480dd149e28e45288a45147628f451f83ab111d037622e819b0cfa0034a049291072a252410b8a69158a2abc67d8a7f151a0eac06e857302d6065c17481fd113639620e5c5051935066638084c4801b066c33e806f08ba1f3c3e4800d063a2e4458e8a3115ba2dcc5c994191612072c10c83910ae60eac202839507660edc0ff8385085a0d240cc442d8882040469885f120d5101658e8b9315ba0e443e787c90cd21f4c5a181970ebe0f5c597836107724f4c0ff820112560d0c96291f30a5e14a45c643d78ebe1f7438882e91272225472c4199875615cc58e83910fba1f3c3e4866907660edc1b081ff04022cbc388819917020f5c91c83851686065c3af82e92a31)) (q (ReplayFast.packedGroup 6 0x358e16d823d01aa19c42ea937d020d1f5e3e787d70f9238749294d6186c61c7c3a94d5f8b4616a418193da9abb357467d835d182535761ab835b18952e4e5c98b9724f525964b280269ab318dc21046118c1618442d7417d82fa084a6aac7cd09b9354e9e380b69a8f16ec2db85bd23792b0e2d1859d0c2d2a4e2d385a10c2d279e2d585a10ccd240e2d1859d0c2918c646b88628af7387c55a8ab68a23184c3f883650ea511e638f834288e74be4358442988623b3a213c0fd01710f9e01881bf017908462e985fe83d312bc97d41878c521952069cac32082070c82a409d97be37042a08dba80a30f0448f8e8280231f2c1028511002201440698f090d361f5c3e584410d6e08441028e7b023604045534051802211043eb82110f96081402884292a6239ec7d08f0902361ad40808699154d01467ba80511f4235847b1801108821f5c3e5857b1e121ad423c4051856e35847b18011084e081410880110882046c73d80510af635745494051802211041f340119f0a061c06983fb1f0a01440c38011093212b42528d631f4501467c2818701a616dc0088035078a22a448288af104622946aa8f7500a239ec1548ee7013a18c2028c18701a616dc0088035078a22944578823115224146aa8f7503d2240c04c86311dce11cc0288fa31aa60aac7d0862711de13244f34473830e004401a8d47045e1ff423980531ec518c60c38011006a351c06981e90b6e08c431887fd11de11cc6a98f631f46014c0284d55a3ea061c008803501a616dcab784292a623b9c73d8fa11c6252b491182d91e1111b611880970ff9061e4258e4f1aaa00bc0c38fa108da0f0c6ac88ae88db061c7d08d671eea0adc73d80991aca16f47d1849908d9356615b8e7b1096393c4118d591abd359615b8e7b1096393c0178d551ac9061e6b38f751096393c0178d550b8616ec313926d115e22a440b89051ad23ab40c38239007e39ec04c85bb005e15d42bd86510d1a37946ad4187830e098c143807d03123cea6b4c5c30f96081493982870771359e4258e4f005e3554ab784292a623b9c73d8fa1012e16ec6b2cd591ab5358ea9d8f8e901f0544407807c9ac315e42bd81ac9abf02e4a5680991dce55bc7ba4d5d82023c226add3c924d9356607e8f08830f15e42bd80490096061a6abc4cd28cd35562bc857b07fe0fb406981ad1ec50f9e2bd8f8507f60f9c1fc80d31ec63b3c7274d47824e04946a34d538d7e1af46a3cf252ad63e3a6a1c461170a118a18dc59323ea0a52037c34f05d21d7c371806f10fe0c6a69fc7f90d6101be443889300dd34f61748e590296037606e88969a6334c4620410581aa041269bc39925a134d610083b89a6334c46184d338e3a1352698c4fb15d934be37d86f30b5d34b697c86b6835b17741ee41a9835a06a2695c39f274134a62d487069a2f1ffc1e84d1584520ec25ebcbd719d205145aa43b586c60ed2687c2031cbd342e0d78777070907e62a193d503f11bfe2e086fe9a1315bc2b68dcc9a0b4d7c6824d0789623aba0d4c1a9004d2dce26a871d1a0e2dca681c0151a05341e27e8de89a0b15b41fa8d7899ff06bc9ba4cdf945a3dba3b7c76f0ee616ba66ec67d087532462de8c9099b715c42b68dc499a700546cf4cbd8bb61c842d74cb3807e08e2209c8bb0825000e2b9856f000532c663481c1117e23742a34ca1840e1362209c5730ade02743188412917b003c05a4673807619ca45ac7f3168910367ca8a2d1d65000e45a87ff117a22942068003078931a62b9856f18d115162b7856d0a8932462518c9099334c1c1e34c91878e4c1c647c56f0ae21af423a4c898ade15c425186bd19124a622a2c7850a8932269838474881715cc2b78627081531fe0c5850898f700b4024949898f315cc2b8948698d7234c2844c6981321032631c1c10a8d31562b78571024e11da602c04b07a5300e3f783b28c5b174c02488a50c5a216494a45818fce1602327c7870b72193a5ffd34f0b364d925fed2491af2112c6b84bf78de21bdc3004bf58e3e1f625f9c65b26e502b6056950c978701945e14bf18c1a181c2d74bcfa38e09825e4ca5300e62b925e3cb1300e229b25e1c5e907c12efe1f49020977301dc03a8a22976f1c9426d4bb18b46167430d4baf8da60bfa5d5c3e91fe1281e5ce807115a11b965d58a07143a1b944da4bab972e281437189ae972f1b8491240e7a402039c20f46d18daa1b443ec4b958e421f6436a84dc9727370467886e31b7d2e1694887f9170a0ad498c40e781ce0b425c8c87510352e2ea8985dd284e01940b24b85a5224cbc33f85c3054e2e125c3c217043228aa5c2c2cf05a2017414085df16fa0d8c12f4b83952230c40388b4a97030ad49484b7f8d961b243ec4b7d85024bf25bdc3a125212de62e4870696ef1fc49174b718cee08f42ea4b6f8b7e18525b6c71b0e3216ba5abc65d17152d263948ada968f08ac9594b458e3a1d2a5a1c4570cfa1fdc35b4b418fea3b6a20bc417087d1eb63f487ac8ad71bc42b54b3f8e3a136a59ec67101aa2aba59dc4a722f52cd61ee94a7166317943ec4b2b9c3a185258bd2b1162d2ca69ac82d30d12529a591c7f30b112c86013930900b20b4a58bccfb18aa1b9c6344b1189c22812587c5a5284d25264a4917b096e4262586c3e300be10ea044c05b01112c1e1cf928495ef) (ReplayFast.packedGroup 6 0xefca0d87d109d225c2182c171282d072628189ce82e316840b8801911d905c64bc94051c26270c3fa8503138d05b610a894b0a5e498c1dd83bf0432133c9c48171060a251c42889bd134a26dc2b980d7071a05141d381970ebe07244208849101224d40b3816d258a27044e3871d09b9251e2d08019139223b69038238860b05c49c4894b24c600942d68323060a06cc47689fd13a615cc94648ed939608642978b19135505c64a5926302e2035c4b34171929605c44ad8851a40e09fa0b8d26310a24e240b8819712b921462b9896682e34e241d4821912e625740b881fd11363964174895882e316b42d085ab0b4e0eec1df816702e2135c3e8475d92ce14044eb44cf8fde168400c83a11ada0edc10184cf0cc6059498c82810471133e10a938916f6252c29792630432009400f802300320eec1df89f313ca27c44e589650ae6035c943819709d623b44f68851283626ea10ac215099e17ec4a787f51c26251c27b870d1299133e4a885fb281a253a10ac2152516133a387c06f12b5133e2678225284a27a44c244cf9a5648c493183bb077e0e7c709938925221f6c3e387f513de26444cc899d132a263c4cb899b0ae6035c33784cf0eba0e9c0ce822111c223a447b88090e1e059c26e899293df2a4c23289f305b627dc4f285f5089a45a24f4c5ad0b420efc38084c0874708941d192ce93cf286c4e989fd142628744b989c90cde1f8c1d3819d0ae6035c3b2821d1dd52616918802500320efc1cf8e13252227a494587f524b2058437292ef13e227e429989ee842b008c00c80cf042925fe3e283b6889720b40834215842a09fe2d080190471085610a8a0f089625fc15785ad004a168400c83bf13ce2e1499d920b02b6082410193e7284a397c380827f098e1b9481c8985171a52042818a1692ff498c4f9867f1a862452225d38924c64a4479882bb13f227944bf89cb13e20a3c225845c8ceb392c7a386749e63279c9d08d9b040609e40b24a0f9ada1fbc6f5820304f205944f94215a40e498c5079389042a27e46b687ef1b4e09e46f587cf1e610856346821513cd4a364da82e91316009400c897302b605ac0a2834d274e423210acd6d0fde0d9c6f5821512fe272c012801f004600641d3819713ca26ec4b289ab13ee15cc06b82e91bfd41d63f7839927024b42507c7df240e498c9c489cb13ca25fc4dd83a7032e1d7c2b980d7089a19bc10c8a0f004a007c011801925ee259477589f6941f27c47a389aa930b4e249038a0f130e25dc4bd89790a6601bc4c2898927ce07fca124a0f8a76150450789cf138626c49f3806f03fe509450a5039a0ea40e407e917aa487052c3739242a4f70e3ca2552638d120eec1de80ef087d49662d685a10e0d493638e92d6a4930a249965231834a4f9a912c50309d64894502871d13fd489627592d713fd47f607791fca3f30d8c1d951f786c61c7c1a1820124ad47a62cd85a50c0e11ca247c6d5091d47364f58c30a38f305c572850118211e8e3d1879b0fb13bde67d8ef70a0a13fc58e4405880a15a254ac38f152946f61149256a35f1b4424a51ad8d6a1adc2ee9300a34706aca6c5111973a3d1c61350ff81ca116c08d50e38a82086c9b150cb9dda107a860c523098d41b602d933e94b713dc52d46338c6618d43ec506b9e620eda832c59b297940f62818aa4a067171436687068c734af42d7863905a140863ca879b09913e8634894351f41407e2ce94b2a02339dc7e1c13d11ad3e8e10187c905a13e8690082ce9c0b13dc7024f9d89061e360ba878c9f331d4c3f487069f1f1b3424a4f8d8de21bdc2d74f85873e4b0a7bec4551e8d35863fa8d60990f0d346434f75a39a468a7b7d26315d93d9e24184c49ec71fbca7d4f518f522de27a7c2bf0c52213c00482949e770a14a2a4f35a82a15a21ebc3d70ac93b8625f8ee09ce716a47394f3184060b4a792c03507893c8e2db85d31d51334e0628cd29e4319fc0064f098f8e1f4c35b4f0586da53a414b4f018066025c05c8819104647d445782950b1e0f1277dc7a5292d3bc633e92fe9dcf1fcc38e87529d6b12b48b64ead81c60b4a043c03b010d3a0e072867d08b610ea3c6c71d09b11a763c6928d0d3939ee975814e9cef1ca480848f187fe23c442a48a18a322282432c86528dd39ce14f92be9cc70e34174924728524f32136c5d304d9380e0248e028c6318c49854e0384d6522a430c4b91c050b7e13486971be2218443a82de9c9f09ec01d8ed89c5b0af47184e298c7e147c2104c6b8c1a2db245bc0ad2672107221acc6b116d029e05384350839386e2a8808e9c3316942cf861495ef147c57b4e1784be4b2402e82d09c17143c0564e0988620f82212c42529fd380e3668519092937fe0b594bf157937ee8fc928e9a5316746944df3a5361c026f8c2bf1c6137b62598e6a88131464721424190fa08bc35f812511de1ff412084089bd70e841db4de98af24ea26f3c5a50b3e186a1b9c1a1032e117444d84411092046c0588e76865b0ba447288e11116224c1ba837303e20a3c196823b059d37962cf866686e3065c1b84d2b844a34aa6d9c4c91c4a1312428c3a902d621426d0c7b706e9367e94887c29b371fe41d94d938eda1c4a6b6c3a1180535ae3fc8eda9ad316dc1ff94c49acf1fd47094d658b361694383406f871a01ba1dac7f50769))) (q (q (ReplayFast.packedGroup 6 0x1f94207496d8436333a3dfc38b0f7d25a62d293d085f31c8c17c49678b4a4b7a4b2c2171fa125863f08fa692bb4ce47a1495b8fda4e624acc201068d0a461ba829106ed255632488ee92a70d9c24e4951832e490a195c225276d0a46148832a86db44c41b69118929f1f149a1494d86820cfc3e38d34929708740388192865f0ba46d0832e928f0e040ff897f070523d6113855903c923b60a38149177923861b3808c8d131a24a1a488d83be02949b648518d4a1ab45bf4775806a1dd23edc71b0bd51f4601a81270eeb556c1e347659b1e34ec6ca8d8d1cc6344a3aec3fd07ea3dc2387c0190ee21dd45f8470d805e3a1229cc5390a8614fc70840d381a6416236dc67d02a919de833919f038242ca333c52d0a4e1dac2b445ad8b7e199a2d5c5bd078d169e1b38d6c8b431fc498c4561a6d2082498b455b8f9e1ec2276c3ff224d138e38f8344877f00bc0e443bd8eda0e6c97343bb8fda15821cec349265d007e2b9801e833b19f4358416d8fde3b6a0b3c223019629c20aec35706ba33ea012c2db155d008e1c79302803f19dca754019804a00641df801f09c6008c4a384c302b6007c271815d0046251c926816713d1008e271815d249a008a0b3c15d07760efca0d85ad004a0c041ce816706920e8a0b3c4e307760efc0ae84d70402007c96b87c70b121f4c1de820d087e13b43e6852502ce1c2c926941b02da25c44e38a1119f6274410f819d05d20cbc4468e67129d05b627183bb077e057426b8201003e4b5c3e385890fa60ef4106843f09da15cc3e6852502ce1c2ca0d85030fca256c4b6895912ba0ea43b282e91c0e222c0b688f489c70eec1df815d09ae080400f92d70f8e16249268025003225bc50a84fd12a6130c2718a172516056a271c01f077e05741dd84d704024b5c3e3858912de493450a84fd12a613042d685a12ae913863f78dea82bb007c2d685a10b56169c47084e10fa228240ae855b286e27a450684fd13fd057600f802500320efc36d88e109c2007c0128019077e27fc0ae91c089c3007c271870d09c1138e00f870f12ca156c4f484e28e1f007ca1b88ec89db1d744fd44e389da278c27189d889db13b4588401f92aa007a011c4f712a1007e00c870f004a007c011894b13d91c3e38789f10aae15642d680250b42006411c815b25d24bdc94b470f92c216b42d085ab0b4e1c3c926894d13fd1c3e38788510fb62832428c4fd10a12596a3f8a14879b0f3455d4961804a007c011801913aa13bc4b24955804a007c011801912ca49344fb850513a9254e9128a0092a313d44b8416d8cee05b44aa494f82da268a3edd24d0fb525363e884fb13b9252e27589648dcb01c46b144e18dca25a427089608dcb13943724947a44a25a2476c96f09de277a470c8e109d6139c4b048e18b5a16842d585a70fa214044ee47db8fb625c4428c4f912c11f6e92684fd09f6278a387ca0512d214144ec46e589de2762289c71f0e9d082e10587d88a231c7c1a044e98ea233ea23ec5710ade11f226ec7f5250906560ca8455271912763fa83b2889b09f412f4449898a1ea426143738e3e1442196c5bb24d90c1691383c683f316ec328921b24d90726763807c83331f343e2874e82e3175c289416d82da05c40cc80e3004a00641dd83bf04524e240ad81c925220edc3e487f526a20a3c19683051312261c0fc941b09d2260a182c229076e1f249a8828f0b5a16843fa87010fb64a449c3938906e60c1450b8a151e9625ba1b9c3910716274a182d389060a2744281895c860b086c2d685a10e0208a40719263077e065c1b989fd143a25cc50d8449060a0514a058cce865b25dc4da89a7136208561c7837283930064114801f0b4e0724a12925704be3b04156808b246d072600c802502b616b49c485a1077e1c040e48cfb131228744e88971042e051442889c7163214bc26385ad0b421c041df86e5150228120e4c389003200940ad81c9042a0c144c084fd12a50c1637285ad0b421c049c48305139a13f44ae43058b5a00949c4830310a20c143878972860b065c10b8145214e0ba44df89c90ebe1f7492142158b5a16843808019004a056c97441f992f6262c0378978839316b42d08701003200940ad938912ee26d44d389590ebe1f740cb92e9042e26d437281f9135d0666340816c82e305b42d0801911da169c0718b0729763e143e4849d05a505b693182150a5e252c0b68171060a06640e489ad136619bc196898d05b6501470989b10fea4cf42fa8cfa865b252c0e489b3044a14bc9459425136a33ec38887df24c626b43378573271250144d389b1289e238494341c98646252c2979263077a0efca0293891f0a4a2c70983490f8a1f243fa950313ce072450c8a1513a24f64943838d0659072603781c912b90e9e7c2827f9c261fd41b4419984fe16b401285a100320efc1d383671312254c0ad850309fa261c4c0855703310e9e997898712a614044be43058cfe2e141828d2b130e25d44a98503131250941b386d70406366c157933a860b098c13f40d9843a01c406c40d78fc6035a0b8c16d02e2085206bc0d7089a19bc16d85f5266905c64a5852f02e20c144a9839f074d133e19d825e874f08949c483b712b21fd4a028d2b12de133c1d389c4899f4a1c471891d074e27244db89c70ebe0e3496243a78b5a16842d585a70776) (ReplayFast.packedGroup 6 0x179c12f51e98cfe1fc44e087d8a3cf2e7c22e8c288e4348e4390482b896a20aa8f2c82b096e4bba8edc635237f1dc42d751af89821cd24e3c013138d37a66f487250b5d28a65148a98a24f01bc6d1510ba6a21f2476d50d5832206347e450bb826e4b327e0c63907c11c9e3938fc707da42ea393c3ff07d63f02391c7270e4616ba867c6870d06273476850c18c7e1f627dac73f0e8a1f623c8c79108060fbc7da4ea984ea3aa27f2c0331d5113b686084ed1fc943061f583ed1fcd3dae1fe8f6aa0cf3afc75e5059a0b2419a4f2c9e50dad416608080fd202d133e2f384cea0731b4c19e86330b5d2dc63f487ae9583266c10949c7803a271a263c28316e1076e26387c283ab076c0ea82128aef12bc0c58ac10eea22bc0058576884b1094900503382623baa76bcab90e5e3b5c45342fb85f616ba7e8c9c113453e9e3f7906a9f1b1e745bf4ea98b6e3aa2514ca9b0a0628a27c5c0171dd53e1e114811a902b01242e988149f07548c3a885c513813e0609880269ee31e143c591549edb33eca0e8afa9eb706a42944f4b8ede14927a1c7c70fa61ad279bc99909ad3cc646985069e0b1c7496c4bfd939a2ff277fc4e709d62baa775c6d306013ba638787d8835706ac0d3802680ff0624138807e9daf20043014ec78b7e51f2751c45b24113a4e3f8861326312b262df8ac886f30de48f94e7b8a9a03e43e385888db3134428d851d0fb2004454b406180c20174109413d827a1b64a7a4a11805e28421f9c04b04ee0fcc73d4e8f8b6a47aa73dc189005a01f2739c5bd263d399e13a85d31d1d391e1888e92918f12dc46392930b55388626d8b3f272d387625f946a9c2313640ba8160905720ac25084b3219d20ae41590d49c0f1db41cc87b09bdb107c20e863f0a51201640285ac833f084c0cf86b89bd712f481949f186ce366a4eed1f717ea1b4c4ee4011802227c24efc01113bd18e6008863890a3004442849938022264a5d7c011175d18ce00886329b4300448d747a380221e8a0bec01102f92e560088b94906700444194b2b80222caa6cac01128551b4600886d096ff00445bf4b3580222cd25e7c011179d34ee008934097eb00445fa4d3580223882697c0111c391b4e00886d290bb004442e4137802204da696c0112749344e0089254925300444944ccf80224b5265ec01125b9269600889a498d7004493c49a38022268a628c0112419313e008921097ff004492246b980221ae2577c01123fd1f6600887d8842700441094a4d80221b4476b44df89be293462884eb189d293627b8a4c89bf2bbc57884df15e52ff64e0874e97ef00440e786b897e700444f883e097e3003c00280b896e300dc76c4b6d8d2a488a02cc05905064d825abc5a50b3e1862598c18b1599255e4ab84df09ee2d42566c5bd15991f2e2de92ec8aef205c4ec45758d7a101a008c0112ac5081634b82e08023081400887cb0aea15dc70983a10ac92c861348b2082e33ba40b8428185024faa590c3ff1d1e24b258cc01304712c4693789d8960f004c9ef4acf808212fc9de4acd8622442a558c5c304fa49ca557c071017511362ef844c95270634540c03529e6228a50ec18d25d9286e2ee83e4943300e40ad4a178bbe186250ac0351cf5284e01a815325260f0a508c0ff1ab5283e3768597250128361ef85ea941716dc01a83c89413484c01a94f2940b18b442a42058f9608141db8e13074215d42bb8a03940637646e6853b17c9280e5018beb0a662f8a501c5350a82374a38dc71b0e321f4c4db86d69403147c86044f389e613ec5b24085802a02124ffc21f028a1504a0093fc93fb2ad470f49e98b8627a248dc6bf0b721e1c31486ed123647d443e8f048e431c840ba84d693f717043a385f093f311fc26b49f78b8a500a4f9c5c10e0d27c60318a0a81bb037492349ef81da009a4a8c75f12a127b63d486cd1eda4b424f4c28724e51c8626a8e1f0e420c020a8c0010016054223dc12708f5279e2a18dd893cb1f4c3e4874c93c715342c4820101f1277e2ef85c10e8648345bf89dd8c8216ba45cc6cf0b92559417f8017049608e2302c02f28ce012c45c87ff102e23e403e84fd28c5180e302858d0c05276601694988c7317845984019803218e24ebc0191f19275600c8b5693a700648f449d1803231aa4e7c0191ce5184600c8610939b0064697476f80321dba4e5c019197911ce00c8472835300640d449c9803234b24e3c0191641067e00c819e938b006456649c380322b3a4e0c01916d926fe00c9378937b00645fb49bb80322fc24dbc01917e50bd600c82f48c03006430049b580322ac24d9c01928911c2600c870893630064a1d424f8032093a4d7c019257926b600c93709357006497c49a780324afa4d2c019237d201600c88049347006493e41ed803207b24cec01924b9266e00c91e4933300648f349978032476a013c019004d16be00c85ae8823104467d49958daa146c24b4993803248343208d2e932300cc1e1498f8f9e1ada4b4c59f12d126361cd93948c5b09ac31645798af22dfa4c5ca0317f9262616a8b7092cf1c644b349878fea47e24c2c5bd1bd9260e3fc922e930309ec5ff456b8e3215aa4bfcd051d4525f66828efe92f7341472349799a0a3e1a4bbcd051f0525d66828f3692e734147c549719a0a3e024b7cd051eb51f9600c9308881f)) (q (ReplayFast.packedGroup 6 0xae406180c91336018c087810904261d366f38f59270d019e14192f515120ae4199833701860324359810b02264bec0338ae3260a018c3fc9285166a0e5456d433580360972141c2b9066a0a0c8934335a5ea018c3fc9285072a1d3419a86a706f720cc00b9274866b4bd415c833300c61fe411492850e9a0cd4358867b06f63afc5f994b486f704341bd934e8e9b047c42586b28daf0a0c1a242f98ad2159428e84c480c70ae41b080628497235ca52417388b64b42031c2b900c6196c33081730192030c17c89b70e46094c4df41738572018c125827b02e50a0e5e194b482e7198432d824b0e46020c1a28341137e0aac1038201041a05cc63880af21fe1ab4352952f0fb21ddc419424b8cc2196c08f8edd14ea1c8c3569295068a094c81c40638572092c06480c300c604441418f43137d018e12582b90dae184c03146d78192030c4cd86b3051a51149068251068604e44d640638572092c06480c313361824974845b1c7a3d0c03189db06864d647e189ac84970ae41b986d70572092ca528981156d1b5e15c8edd254a184c23c89290dae19e43a652a5823e116c76e92f9051a511495252f9823e116c974c2b925b34d04a5a4449873647cc2245215a4064b6490a927ca59b1b4426c52b3a5662da2494c6130cc624a26b5c6130e36548a15cc2b91ad50bee17d8386a3cf479c62649d38fe21d3a3a6d4450fe2274c3a689cd0d9e2de27c5cf8b0471465e32d8f82a013465c89d827520113cae49b8a4b9e56292a91ec08b00b64ba2688cce1091b35f469c8d7f00de344215cc48d050e0ae2246d38705660ae49b5923d259a0ad424652cd86ce0ae291ec28505731a0415c4ea3998a32146618c7500de324a68cc3fd1ffd29e668c8da485734b3415c448fa88a2d8215cc36925f218343a387f125ea274c751936b057234ac9a48ebf1dba29e4635876f0aca08a45f99277247a2cfc2478a851b754d2642592f986d21fc497a89d326d60ae4a2286b10e9619e44e684f39af213cc6dd52f5856a4e1a973c6630c26283217dc2a305f60e1296ec99909b14b6628185011af90ae615c9386a51f26ac94742b985660ae414382b525b24b7415c857d091b1fe4114848d29494b761b382b8891b047c22d8117046a08dc4d8848d08e54b6614282b89b43270c3a392e685731a0415c4a0d8fd6274c358867917b127de6bf8d391e8e2f4a4f2cbe91bbe3d1c6a749958afa27da2f5c99509910ae61b489e51a5617ac30687f10572274c3538c6b0ede4be422d9285072a1d043a3834924ee08e491e80171b424b6454290d50a021d9467245eb8fe20ae43588679288a274c4f2845b0e9627345bc86cd25b2275a15cc5eb05724d3407182b1246927de4fb809c85730ae49c349f78a7a14fc5f542b993ca1a9435585eb08b60ae475f8edd246a08a41ca80e1244a196c33089c10fe21f643a58b7f13ee26dc3bc80f9141917ae42587f10bd6511401d8b61a5ae08e22f5c7f1250a2794157934d0d4a1fc432d8661138251443a58b7f136e41b42f54ac5958a4bd24f2c9e5259a047a4f2c9e50c1a145a4f2c6b30cc2145a4ebc9d709ce14045b049d7a5ba2d2a4e2c9c50fb1092e125930492531faca2289d313ca24a44eb53419786177455b83dc9bd337a43ec533f938631aa245c7f113a504fe245813ea67b1b3409f53338cfe29a298fc9c1249a1e543ec40ab8156107298bc06104b9031e06080c7004d0df61be8832a61b1dac3ec47b38f9e1eca985d4cd244549763e6925ca02b40641f79014a6131b3c4d55303999e096a980ce77156a506a4fec9fd1ced4bfe10380af1335354e0198d5313214bee4cd8027042604e41a352f9a6d615927f8c4031fe114d629a8d78a5bf30c496f8c9aa5df2e545db85ae83cf16dc0f383c08e4b1c942f5528d82ea4a3251cc67f14713a0e5768503188d2fee4eb87ae8a6314c45fd4063956e0d144df8063014a3a0c1f252eb95de04dc262437b8b3e0dea40ac26f10294ba67769494a5bf08f468852dd89d635d296bc5c90e9530d661b8aeb09d630d296ad1ab216e2b348c452d1a94a52d45e18e76a59b0acc9c352bf87fe3ff295ed1511fde09bc87252b59afa1b8c6bf4995932a1312712ce2525c92f664eb8ed08eab1d545ec52b396d62ce40378b269d3b26c474e428385062a22958c50319ed4a965e18760932f043c4cb529d831a06447de529ba5b2083421d52958e460d0a77fc20d06720b4a578caf31dfe2bc27b6c723068d282625b8a08990f089472f4afd9eda2bf41ad8c8695fb2bf4585528f8c8a16ba946c48309ad494e697925299732c2465c8cc2a0fb099c83e527d8eb235e24cbc10915de265a93cc229149d49be2e08b7f0e0143562628a8516bd3c163668f04a157435485552638fa61f243a751bf8bba2eda5ffcbff237d497632289caa4b30ff41fa902ca4ab0ff41fa900ea48b1f34922524d93821d2a57ec34f15f949163228722a24f2adca524d419332084a428c5c510a21c1a52dcb7f2795288652d8a208a5705142954d199a8234648938ce8867b0cf4775498f8f8a263a921cadf261548c65bf9296a44b018412c5211a41a36540d8433d867a0cdc1464bcf999e2f3a906c1130216084a8ffc7230fb1097e02e825e938f006c4e34c3395d630dc27b8c32a3f32bb45cf8145182547ae3ec82d30e46) (q (ReplayFast.packedGroup 6 0x2adc5e18379267129ae575834d1839297e52f8fa91635297e277835119a1139e1ab834b164a2cb42738b2e949b332c58983511821250609c83028c670c0491c878c8bc350f491c8d0a8ad7529449b8ef70af605741ac8f868a630e2c1c88d6e85f714e429e853083b318cc2d641d3807207640e98d3a8293052c0a48ad2836315ac2f08b94821f29ac6eb4037806e02340d882b309b900de04681b1021e4aec02d80371dda0bec99783b9116f1f1ca4a42fb83620234088858b03624aec02d82fa90ef45348b691312232246c8b5482b8fa649123f6c59b26351f6e8489155062244ba3a5d097063245b237dcbad05ae2f9a0d8c7db036113965778160892f433c756445b905647920d8d455036110563f987ed0e0506c60468a5f09ca29fc7768415022a125c836845b265e4a442fd803b0ce60a9c76c93f7280a015c6898ec10362147454284d721aa27342778db689cb515442588770df6105452f808d022a043424b845b15b23b443fa874b197a1c6438e8ead21762a1426f84e505ae2d7c65b84eb196921de37d91bd01191bee20a87c28de73574576441590961052261c87705b9105620a8941011a1fcc9a5854d14be045408694550fe613147688b4514991056a2a884b128210543a844818a0222dc563441592821fd404691bd14be0434836845b1dda29fc22f884b0902105437d86f30986180421f44159da2105421f44818e3a34cc5a2903909021bec300494192824cbc56a94a486b730441ad8aea95ab3bb44a0808d20da00eca1187c71db5294662582d71bb527366bd8c3105ae326a4a0c36914be023408a810d20da387c9a78f3b0b3e131409b8ad505f522de5728ae91e8e2be23a6cc1f189a2e7c3a68c2889cb13945284497892e1f6e53f8a1914be023408a80390116344c0e981d10bf60edc3e387f5247917be6748b1309d6339a24bd455088a125c2f787f516be11146b984ef1b6e1c74425874a8e7f426c8bf83112269125e425945514fe17bc52f808d022a13242628751269e19cc2cf805b00ae344c59f84968bf313142648db30a3255da2f7d4552a6e111452f845b0c3a023408a80f300764d3c04585b10b3a17bc6894139827204d410945ef9a7a17cc82d909b22fa0f2445288af115222c44118905243225048af85ef22ed17ce5b085f9189217cc62544978a3a125a261c6fb0de61cfc6ad8ee90c0227347da87db28a247f445b8e29098540e659f9411041a10fc7e1cee908413e1e1a58b329eb3423c8a48311225910566d984c50b52105424b4d29894e12bc84c463b8c7618fc6358ac28847218428c84b9004234a42114f4b8fde4c3279ac7071e134fa45bf4ee98c764302261c52309853b5e6188c49089e311a5a7d585169d237ea1a88de9d9f424c8ae8319229534f601a8033208131de609879398de0b5c67c444388861e4a604cd29292d29ce1fa83fb22d1297e046803b14fe34f2529ca5f1832294c16c8c0894bf297c16a82db18ed297e53982d714bd38f65158b6708aa2d92544c745151138d69aa92ee9c0f29942d64e058862527c75c4dff8fd21ec26f2d19f20de06fc863456b8ad6275246fc8df0fb1356ea1a841f083a1dcc7da4257853e095a5c7cc31189614145764a658b46167430c44e589ca29945c744e589ca38120bac4db09aa05d44304d3d93623e1a638cf3513611e4e3c98d78890b12147a545eb8bd631aa59dc4ad16752e563f4931e95172a2c8a2872f22912db616a82db19552d866188d7d0bea35ea12bc2570b5d2cf639189be95b716a46f24ad5899213142a6849692bb2ad42f4895c900f2484403948295131cfc31989cc8aef0ff42bb4a7587f63b5a51cc7f11dd128461fc8a1093fb16cc5b6491b861e246a4a8c38d12a11f4625287d08e9b1b9c3a648c7806a231a402c635100927b625c89ec939f16744e7457f806615fa4b4c5a912d1076e02081da93ef1fbc70349298bce1f62207c503081d1a763ef869c80a316f40284833805e356a00fc3ab003d07e631481f887530ea46ff474d871e34f236bc2db167914ae71a8c4685f752d41b441a7834e0bea22dc05901190f5e8d284b72165021601b8085019d0dee8f38c4685ef1b3c99e4059a6d6016215ccce11afe35f45e98b4b1aee0a0e10b852a80cf065c9fe405980b246f415c4063a6c2004c93a4059a70e0164033806305720ab49a689fd294905ce4cd834280b30ae402c806702e6047a0e3cce113ee35e202cc067057205cc031805900ce0ae46388f09068e28e49c1405980b2047c22d82b900ce4b4202cc05908b63b3ca5a82b880b3016414186a91c25016614186610cb631c403382b9038e01647b641c785061aa403186a3235a198432d866318e20ae40e3930501c6095c8f585af0d961b543b78b950aca46ba141c063057231c40338f43068e28e448a40678572019c97a828300c61fc438f837b05ee4b5c239437b8e3e0dec00b8b6086f71c7cab2874a85070a0c15c80670e3e1fc403186a71dd20dea141d2f500c61acc93a884b26f5076e73f859f0471019e033867d25ea116c48a406783b60ae403392d883b70ae414180c30192266c03392f5288a1b5a033c06705720a0c06180c91336018c0ed874d2419076e3fc9285072a47cc033868113f608a414180cb019204ec41980c325ea2b5408e8915136250d41eb81da9067) (ReplayFast.packedGroup 6 0x3e2c00c8c870052309c12d8ce7234a0f5c73390b28ccb0b3455a41b18fde0edc100865d0cca2a3c0d88b330df238d4a5241b18cba19943e181b1167e255a547d28b0cba19943f7924d0f860edc1008e9d20422a3a74ed24d1ade12ec32894a4951f529455f8e35151e37a262eccad0a062c0a51bca6f146e33e262ccc5918b9399e18885ab0b7a43dc8c38e672001388615585c723b6251c0d383009c2f005411c4e019f8a03f482348f19fde4544872826f11e137269e388549adf132426081332555357e1158a709abb48049154d5ba67202b48fe4cd19d7e334475e42f985f2132265ac03d245a04ec097838098132b6c8328cb5181134ee916949d025a04bc9064b0fa6b2235ca494493a10e42d47df849320f50b3699c8bc3134e2c3c1664d2d84f249a2689c0412779343e68790a30632463a687c30d061e4322673ca8519cd23c68a88fef11e243923a5c74b229933ae4058e5c84c309841b2825c99cf23048a88fef222e025c2db883283c7082410181e299a3055c0ac8e9c890f0b3c4d382cd0fa61f3c3f28131090d32de2778dc887eb0fec1fa83fd205532d654493ca990f513464394f917b5321e1c8838b1a892b265cf839118990966564875c80bb2ad412c8a6900ba10fa62ecbeb071a2f2a47bc67111ed31661c8838b1aa127be07489ee93d727ac8e58d7a8ab71f242ad4725a952118a1edc3db0e49309e6368b1319d629b46658c110dcb087437246518ca21362611c5ab0b7a4f8a60ec5db0f4502be0578998983746cc25191b6982f19944ce87b0981f266c1a34c0b803a53f22a1cb9f0a8631325fcc4a717f130063e3865097f312b424d91ba979b46c425191b4971b300429b8bf8820b0eac0824b6199fa2ef41c78cd8969f0bfc9f48bae96671bd43ca863913a92be6600838d179919463e687d31bd10d061a08650948b01640cec19d0d6514b65228f1688c31dbc29641c9805e01240e4419d833a1182579ca5708a2311a573c0fd22712b5600a82351762108252fc01d28c11206696848114bd2ade82c810102063eca542d055229a03fc7f74a5f9a5a2d8221dc3dd07be168ca7841ad87fa0fec7db40ed835a0f8c00d80ed1ab210ea50fc4fb09f22da24fcc9ab0d69037699780dc93bf0ffc75449cf81da0f8a4e5c37f184526fe8aa91530f0a453a4d1cfdd057e3fa249bd04101fe425a3a1c03329bd1c8e31494de8683486c1e2433f86820cfc391820d0c6e4bfa379c20d25fd0d666ae86f3162a0d645b4473d82ae073c00880268caf088410d8a1e8ad7465c3f886a30b7e181c32d89d117fa195c3a740dd81ba101615a8d9a81bb1fe406e8e0100b20a3430987c3294a397c1008abf13561ad46438d9b07420a9c9378461080a4aac94684830862497426c4405a7c210144fc40dda65e0374a2295230ad6529456a87198ff24c622b5d32f01ba5114a918719166615aa38cc0dd288a548c79546ff8dea1bf42d7463f819a03144df45f9925e316206ed32f01b915e68df85af13964b32273cb7f0dfd120615185ae81bb24dc245857901b9117660b8c1b17361174607435b982630a45cf8c4d1e8e311a06ec0dd126e1fc424086a70bf206643a78bf50e3a0d6c57884e714bd17e649b84810d4e1cf451c80dd0c1a122c3f8868d1326314432b89a324e649d4905876f09322ff400b80290c42357c1ad8f8507fa1594a6f90ab171a40da240c9370c1a122c3f88f430d6a48243a7867909022ff4a53875d12ad037649b848b01ba15e631f86a70af217e231fc60d09161fc45bb8f430d6a4b249ed93090e9d17e63f881990e9e2fd44e88cb704b515e635380590fe21cf44ef8b7f14722d144dd874326721182240c48b0fe21ad49048f051355037649b87f10bf22bc438e874f0dba2adc8e3860d091618fc22086a70af228e44dd82ff139e1c645738d6d1b363e143ec848107121dbc5798c5d174630b40a280dc8e3330746058c2705d244b487a8993057e448231fc48b0fe2495435a8c330cf22ff22fcc9370c1a49cc93a8013002a005c0148b4f0c1a122c3f88d9b054e2a14353863f0e9e1c7438c83e30bf22be44ab463f8c1a1fc4346865718a212645fe863f2a4a32d2542ce5f0402122c3f88f43122a4954904874f0cf22a7c5fe8e2112ad24de49b8a851b3524de99885c30c3617742ed9275005200545d8868d0f8624dca528499169e5044a928421196932f601f9274996f0a7c5a24cb5a27e43f4133900c969f404c8808267228d255e4ab8b4e961b2c340d64c598a9a478a61ad29d2559308e320877897db016430e434597860d125dbc05908c11c663e68719251d264e4c9865695d710f4076936093f327e42b2435d9a5e16ba1a2cab707ba2fb42f2834486ab0d54575435186a20d7468d4355983a0d5461d4b61a73616ba202c4c5099213442024b458bbe385a599cd0f02c92bc661a8af10a0213bc62c4ae795ce14046114353964a0d4c5ac4b2f8e460d02596d3db25912c6e017807881af01c410e80d694d722ac3978f30949b2bbc8e148f18ba623c23a1d361003a357a32bc7430e7a268c5bf89f286b72934535834b06ae2c920aec35b02ba2d641ac8b128bcf235c43184d509ae179c32b4af987fa0fa48054ad58af6096455a825b02f22eda1adc35b18752a16a5289371dee15ac0ae834b06b22ccca5a921d11ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a4411492890faa110c43b820503e923d61598043007a042c0898d3b1526084c060899911d74a44a52485b87fa406a3e7cf3729491e4694883868987555c15f84c310b5010e1438042892736fc2828b5e87df08ac072845902390e1e3e1950f29490be602c8018827f37fc1f78ff0808704fc15b804283eb46848818a59202d010e3c8813f04f21f3c1149425007e098c06582a9008607d49448229076e1f149df8387040b0fd464341f5893203cc73388eb1eea124c17280351a8e2e8a021d2892522010c06180cb03ea0be4220920d1332103a0fad529019607d2021c1130216126407992eb1d8626b402182048f9f1f3c3c8c2b3027d1b4e3c48f71230113168bc878722f506b636989cb0fb104fe09f81ad0991088e62c8b60835b04fc0d6823525221314668928918e248d20d6c2b5027e3afc0d6822311ea293a296c5b90b6645fa0d6c13f1dba3afc1148361075e045c3ea80e10992378c0d68fc107c20e542fc41ad8452045ca1284c90a9a3e5c0798235054e4fdc4d88f67057206b429687270062351c3c887710dc632dc95949c18ba6091a09fcebf027e0e7c75e413f827e1f3e11494251b3d04fea1687c3045629c408b811f08b23b7475f827900b208d44d8888120221a042fd93f7075e159c5a7813e8f47187453285bf144a381c4e087a28f5f1f243e787ae9de33e643a84eed93e61e5c6284ee38b7620ca76cd51304b13ab60248b9c80bb02b402e4709a1361c247de4ea98c521952710d47127e903ae0758d5a903f207c0a64d69a07609a47ee4ce799ce3ff2102ce21040a53146b485bb235108167e990191fc6406c2e982049d3b246c8014e679fde43940248e209c6b40fc18c8fc89c433fbc6b491509c3f45f481d8267221d19562dc86552436484a700c02f287e2c6a5cecb1b005e531a290cd2300de3532055c5210155200e2de8802913b2e7460845eb8e8e17aa3c8cf6b0f2222742764a4f80b2293a2afc5b50abd37fe7fd83f122b1379675f92372449378e02c92788807405420183f1233935763478f789ab3460489b88c7213934d687090f121e6246c86d41d383a64b6a687c26f22fd33ce31487428caf2e1c32b8be499cf3f847f78fff12363faa65dc0331f590bfe17f827504d23f62241c5d328850086010848325b91c8670f8720878316dc1e04cb9a082417c1889052993b4264899831122f530ee6f68526894312cc250917483a307440ad4c27a676097c16741778fa639dc1a381771de1305e13790ea98133ec4137904c980f12bc84b4bfb873e023a208d167225210448844bf78ada15c42b98de297a30b546374bab8e8e4c725d1cee3078d1e0e39c878294b316dc52c4ae1a032099c8824add95ba504c570492984b629a48f1892888230afc2084b8da00209d48c349a582ae2692595c0fd20892ca68b784a322f52c8632e8fd096172e8c27b8ac694b300bc52c468584d23d3a1bec7c506f90f6e34283da8f6f0e647b142918f6e0a420cac7e703290cf63e3833c84830c441204ac581962b12582c113242127763fa89dc93ff0e444ff4a9383fe2fda52cc5d3164128762578a9293bf12bc50e460587de18121bec7cf06f919b63f48bfa893f00bc4ef42fb893e0bec5c6466b8cd619b44774a2194422962542c3b31f460ec2057c207041a02ba3f2c15902ae009a33bc6771bc91bce37983428caf087c32b42d18fca26bc168436d86da45322a1c5430139194696e89990ca127de54289f6947f28fc8174af98f8e2c1256dc0411a692ade89d9149061e44b2542ca85213e0c4c8aa4a85862a0c5c84849f7a276452418c908e827304e417e49d591162af24a3c2cb26c11c26137907880bb218c8fe805c8dff45b43c491668cef1bfc33b424d849a1c22481d1510e5e4552145c28b006d201600b879ba9ea1694a7e41a7872a069a3b8ccfb19e613c458a46898d221a22230c1a908c11a266ae86888ca31f1c3284767850a00da00cc019006e0a1400c473d80b6385200cc2b5056e006494892788b5b03bca49425987fa2eaa00cc2b50031076680e83eb204d006600c81d90b5a0a1c12c45ada52211a2166ce171ab103be99c82cc81d72ca407580ef07bd076694881d88a63251c1c3877106010bfe81a826722190b361668bc30b363cfa0ecc01908d20fd200cc1d900320a1c70341d996f607620f6c1d70e7907660f6801903b207b417f8018882332e465d8c9d1615103e2088531081e2b6a2adcab715090bfe48185ac83b31d243a081d883db1fbc00c81ed0ab60bfa37fc1c3038a41122adc79524a50bfe00c83a103da1bfc3cd87ef2512156c3d889f720d61d9c30e836305fe11a44f58c2713d22be23cdc5bf25e220143a38dfe8dff07b43f780190b7e1e6c60341ed80320d9c59583a10fde0edc10085bf17a20e843f783b7040219744ea8c170dfe07b436684d90e692cae3f7879b0b7e2caa603cd2f0c312f462ee85db0ec11e763ca879d165500665c08018973b30f48888c3680330ad400c4a33a5ca41f45194b3387223fba384c2cb0e112be668790b3234a0c448c245318a62301c1c68bd095b72be41c59420951f09a413a8fde87af380484c41b1987a30ec6088c371f562e7200cc019056e49e200cc1b1181206c456d906513d611a4323927d130e1fd41b38e13076e080caa182b70b8e0aac710823915ae) (ReplayFast.packedGroup 6 0x272c65945b385664e8ca4e45b185d240022a5c2b70d61144e607834701923b720d1c1ff0412068c56d44c38066152a21ec03502a64a4c1e4436f8b8a2d843ce411d81c604721a7d0f121b615fc826433783564b1a194c32924d62e6a194c14518290c9e3e383371dd50b963fa83630a250b7e804827304e24062076c9cb01d90b3660084d481db1aac35486a30b7e196c17287cd01da17744db876f0da20b3416f40ed81da196c17282b50d56162c32d86a90d4616fc9d08201040615e421e94a500b2262c69586630e1e071a076c6ab00b20c9c83680ec864f02343ae42e58d5216fc6278d2f13a2186a16fc5dd161a4a6c2bc40ed8bba1aac35486a30b7e272c30d82df01ba0ad432d93a118d608043b7857901d90b7e2df82ab0cc90b0e25b8e728583170c50b429384fa285a121c7510b9506f63a3861c83730c240928a1c829f12ac0e1814e8113187497e80dc80ff0ff4701404f82221cf2026c04d056a0acc153919520c644e48928629009e401c01580fd295a206441191f5121237c4718947b21f60af40319192809f013415a9195054e449431482b320c644e4425919305be51ec87d8901130247d4716404d902a460c0269063055244e4892804f232632f413e90fb057e1274542894d15f9013e40a9183009a418c89c82b7232a1a5c6cd83b1093a0ecc10087c706863352026c04d00fe401c079804f04f643ec131884b23260fec42591930ba644e440a9183006616dc1e28f23114a229c34b82d910b220048ca8f5f04864b04155918d069e03bc636404f9096464c01d9537269e46542d88033009e02241e288a7100244e48368697299e4632027c84b232620540279182809b01fc803884b232620548c1804d009f09cc89c404d80fe401c4259193231620548c18f2f1e5a0134149827b009e44e487d887310f221ec2e98859104223fc4848245048e130c16082c3064e0ca489282ab232a16cc34b947b017617f431281b903790a4e03f8037200d013e4259193102a460c13d913921f6536c17291250d2e0aac8ca404d80fe401c425919307f644e4000800900fe401c4259193009a0aac8ca869701722e44172404d8002002403f90071096464c058918b102a460c7978f2d224a0aeca9b827b21f6536c15f85d3009e0134439887910f647d442c882111fe0a541498243016a4b043b1862b06de0ca40dec1bd0e6e493a18dd359243a16b216ec2710092536c15f84c3063621ca03fc02b231620548c182dd0556465489c80fd0b76127c8c985c3103643ec13e8ab114e2321c03f90a690370b741559195005644e424f91930b8620548c1827101fa01a411d804901ba51a41f68c87231a17744a9861485bb44940158ae7295a208c457881b10ea20548c18855232644e413894db05ba43ec15e806384fa018a643c3ed0c3217748c64815997644e465a90071a82464c13a82b720c600ac07e83ff0b6e351c13c90fb190e20526a3c01900b229526a0ccbb056e418c65a9007227203f400c80590d56463c1fc8a9099771d9c80383fd232a32ec4f491930ece401c0178d4099771d9c80391951976462c1599063054e449489c809701fa3b8a65dccbb007e35546a391929aab0a1c93a4d47a32a1d9c80390a7005a350624f91389977429c3b39007232a418c0df85bb24da22bc4118ae7017532de0c584af07fa285224fc3ff0d2e16cc24f8593068102261f58089231932d617c8856990f1a3400c40bd812e47b440e890528de02f41c7818698e346dc3468697003246e262cc28500852b265648c12951f2a3c7624c0b8ebe0e3c8714bfb878a49b465d4bcf806a00cc825463f860e44ca271c71f0c7e474c27147698ed20a921aec79f0f2e2dfc1ae49cb850e272a4e1c9c315c52efe0398a5681af2d7c6de8dab1b7e2a8406b8c40965315c42b78dc294f729ec1e444a189422ca25dbc09902dd2e8e02086b89717167c2cd8c0b29e92d863f585c10f2a19643518f8d06b91cd634a83f7068115ee3488b8a88bf115c9044157976e117a08cc3630af503061cf8041045200dc1db87f50232030406f80e101c626c47c0813316c1030611481170182073c6a0411984520e7c1db87f5252201040ab89b1023a046439a415784520e7c1db87f52522055c39a4b61a6020da208ec03702392b060ef8d3a952700dc08f415987fa3ee208cc037008208a40ac815706d226c43fa811702320eda0e8cee10bf505660ab8159045226c408b8a9301822b020becaef03a205f25a7c629052d139e62884e682df00cc0b7939c964301642214ae1a4c62c823d9c7c90f6517861d08fa6872f0e5c2f04a7187120d246cd4a258bba38223a4c7490d5e18724f1c13710c116262a6847f13c616243e68f10939709f414480dc91eb1fb45b7487786223ada3f2c8592aad1f5633180188ee30fec1fe8bbe87b747f421f8209040608346aa8bce85730f6c3b740bf817e387a102cae104ea09a47e941f59ffe0ffc8bf411983ba34ea021d42d03ea047c02c801903ea010c9488de28087010c5fd81f51bc607d40218279046e1a0475f8edd0456084c06f80e10fca4aac099953d054e04646b783af0a9a029c10283950faa1dc415c47d5a84e17e47e0477189ae1dc4a6a92b2840b20ac1a341f5808627a417c80430196023c24c803d027623d49eb93bf0566016413c82a9196a)) (q (ReplayFast.packedGroup 6 0x200e30c85dd1ea91e7602c8af48f030ffc3ce477d84de3a3a376c18b07fa4b52120c2872771068625b80350d7e049437692a1141210f43c0877d114a22ac10b81b510fa242c723887728ae05ac0d08711112e226c44a888b03fa24e419880930c4609023cec035096e1e72022c19728964d9c54a893508da01140fe47ef8fde070c0df90728fdf41a40e091a68fcf46240df90608fa31afc99347cf84ce51a23e5c7870b72283a3d8c6ed0b2e19523d6c0ed02a91e7640185aa8ef3281c520476581da00623b1ce2512911bb62dc86ed123e4a82213c02b084d1cde86882751f891c563ec8b5714ca1de2387c67105910c7e190831f06921c5237fc8851fda44f48a2885500961744772408b938e022a369c0371f791ade04b85bb142218a40dd81b500563a141a0926d10661f7c45280f523ea38c433886a1122e07f4091804708d91aa61918e468d471e34a8046898b061e7c2b4467787fa062c3e8448581da3e0a08ec11d23b101fe017807e8043005c010445f8b4a121220bc7f708bd0c9e3e9832687330e646c940e981d2105a315c661003106561108194867b1f4c19e43418b760d02242c59f0909183e2e089928c130c5c3e545ff895e16ec5178b9c8bdf1be43d645bf845616a62a68b228903183c30484808b031adc07686b48a7f19f40ab453584de302467990da8a6719f41d1c05913150cae02c82af2672350a158c7e30fbe36a2129d1cf0b5e094c180415f8b520ad40af866327421fe46bf822d056211044c5867d01da1ada158d3a1045a35e45a58d2b17a6366c1a48e4b11ca238c41f926119c227fc93e89531705057e2d48a91056a191c6bd80190eae35e44f5846904421f9c2c0815f01620ac448c8a851935057e29787571af216fc0af8bd307460cac6bf85331aed057e29787571af214fc2a085351ae635fc6bb87ef259e1dac0ff815f0f6116063ab8d790fce08842c088e311ce2474489869f19364e247c28c031a722f4c93d8d7e8b7f07ac33b8bd28b530ad402c80191a2912461b083671a210fde26c84d70bca0f82178cffb01fe45a2170c10726fa2622160c0ed2411021e043828c806300c41e288af10720b040b742cf80620f9c0df82c1801e0532003c491000e436484f83f705c2212c7e5909f059e098c13382c121050b3e4258fcb213e0b3c00390d90b7616a482580fd05e116a600390d90b860b3c2df85bb078a22bc40b8cb310963f2c16785bf04fa0a1c2f74495a90a14642d480a7092a32fc09b42cf87fa0fec16745efa106380c85645bf805e1242262c3ed1ebe202c93642938b860a4a02ac11100a90b762188eb8800f0b8400c80071f96171c84f82e1215a16fc15b904b01fa131415582b52116025c16e9083093a4bc22dfc0071f96427c856827121ae0adc82580fd0b670ffc2db82f089d300247654491800e3f2a171c2770e7206444a242e1800e3f2c17090d9213e0b8c1fbc49f21ad0b8e17090d9213e0fdc82580071f9603f42dd82e307fa0bc6765800910650b8e4e5868d05c2436484f83f72096001c7e5802b01fa1244845826704e2420c85685df054e42e41fe83f720960b8486c85bb000e3f2c84f80fd00561a345fd83411066229445788a90b2e003c43e882310f6241405d865307220e3c17882e3009a0af4199825a892316ec98543f785c243641fb90c50c4e001c7e5868d005e16ec1fe834087ef0b8486c83f721ae001c7e5849f213d0fde01f80a500b20b8486c80071f961a341fb90c9019e1abc70942e1a13e0b840038fcb04ea13a2170c2e1056e412a170c0071f961a3484f80fd0922420c02480ed21ae0aac2e982e1211512460038fcb213e03f4330805909222954155866507da42fa274c0ed21ad124615a82791b350fe615e8b0e87ef16ec1fb802f068218a4154908a87ef0fe41fb82cf9f96212c86b40079096435c1fd909f1096435c2db82cf21b21a5c2488bcf0552422c00392228923427c42590d7059e436434b85b7078a0d044538593100217fc1318036859f212c86b85b7213e0aac15b908b20962f3c1e288a5115e47d441194ad01e64b8c84182bf0922326c8628689059d001e48091f510b2001c34282bd1302420a262c2b7055609f484f904b2116420c07e809705b90ae615c8de883ab16fc9878615183a419202bced102a9015670a948f00aa015c0ea4343856a0aac542425f841a0d0c12f43f5a6c203721c0c233297107b64df86d30989077e14292c283b744bc8aa830b2275031601e82b300c2076c4a9929103be04cc95580c503da22dc8f0434780421f343e986451801077e01e82b300c2076c4a99291293a03140f687ce83b701841598953252216cc154803d011e4ef4a2c81df1f0a478494581db069227a414283610f8e1f143818c9508d238441fa8bf90eca17ba13fc3fd0b760efa0edc1a30701035e18a84e880c30acc030949d04fe4b0a030c061293a0aa4159803d018a47844cd87c70f8a0d1ca0381da80c30acc1548cb30b3618ac4c3929124ee4cb42d9803d293a077c0e781d7134a47849458061262e51643e28f5b2672472423280d70d462e4c8d240d7a522119401b80d7094228fc60d827518991a8e94884650dfe035c5cb8bcd18e24a9a315cf8507662a14a9e87c727b5127e017849e8bfb44d48be911b123645fa2e5cab7060e0c5402645c58b86) (ReplayFast.packedGroup 6 0x4a4469f93a1188e19a433e8aed03fe1f842a08c3f09d60e146f78c4307961c821ddc6b308820d6c22b8c31187e07de2b98c29173e065c1ad805914ae303406a83ab04324cbc1a48aed23f201cc27781f7188605ac5a48c1e873314fc234432986522d7c563814b15c90e4e2db93c484af18a41a042478bbe2cb20f4c73104ee53da0b2c1890c1101d6131807482b33c8469f40dba0ba03fc8b540ad80c2032ca9e407b90960a1c65e80db1f7201ec0568d550052004c2e18ffd02ca0a9c7f4809703d21d1c0ac9475098620642c791f5052a0af49b089a283d3212c1438cbd01b63ee40b282a71fd2025c03d80ad207e16f425b84c282cb212c06d8ffd050e32f47dc807b015a27a480d81e9207e38d425b824703c62e6c0b282571476040416a82db205a2e9c5e086a70d5e41aa12bc05901c62f0416b8ba682cb059491a8a3a82cb0b5416d8ba702ca2f020f1d06703c634ac529939f1c25091e03d80ad1aaa00a4009884b089a0a0419187d1200907a61438cbd01b6212c80d8ffd1f7201ec0568d550052005c2e1874702b207a48028125061a054c41a889f048e34ac12b42478e8e0a1c65e82bb1aaa00544f485c325e20eec123425780b228ec080902d07261dec3a441e98f3e55941cc89fa82b3126425287050d9a40c206dc07b015a355401489e901b605640f4825707fa02d407e8d5884af0df43a3828713d2170c6aa8015197a0aec12383bb00f602b49d1929106d239dc0c58adc848f37cc3d987130bc241d43b441e982b201ec0568d550052005c0f48247230221cc0c583fd095e454c4c888af1072208c16741e982b201ec05681e8848f03f405a41e9896e16f40c583fd0061056606d8287109601ec0568d550052005c65e815920a2206c02484af031627642bb880d102616342de8859106e41dc123814d064604948ea906081b701ec0568d5500260a1c65e884b089a0a0419180db02b241840c584af118e04943ba90770b2249fc186837d20d102d60c583fd095e07a403c80090016207c05a41e99026204441b881d117a053206dcd55005202b403d83fd031612bc45188af1072208c750814c80f702b41438d550052004c65e89e90b86212c7e4904900f64204226936101b6095c84e80fd0176208c45783fd15720f0c00386cd03d1036e6aa8013050e27a403d908126c20af465e904910963f24844909d01fa15ea03dc84b13d23f240248287197a41246aa80290b86427407e807a815b0a1c65e89e91096036c7e49049015a03f484e43bb8b860a1c3a387d6815b27a406d884b1f92355401485c3213a02b4840804900f7099c1fe807b1d96205c2de88af000e0f0c3a38499256e07a2056c2870b8627a46aa801301b6212c7e48cbd20920f8485b81c521a6199484481b30672113414093610646429414f82570d7602b485e83fd0776122486681e902562644452887d05e60e2c17744898bbe1b5455943bb928e286c3188abf091215e41dd8566815b27a406d866521120a1c2e18d55002611349b08257128e0a041f08561214a133c4258fc9197a412485b909d036600a41e5804b07da02b490090c30132109c41988190b7a0e0400386cd219902b68fe80ad1e96088a332c287197a0f8414782ba87c30a1c65e89e901b641244258fc91aaa004c153909d211203f41f0857b87fa3c021f0c2bd057e4d84840432781fa040c8384075970601d403b8a2a81b735540148013050e32f44f485c310960c9c173879b0dba0c443f286ed054e1f9c7fe80db0af63d5433289a307c115ee18886bf05862314452872b10fa1aa41b443e19eaa200c280857b0bba0f8420b8c748fcf0c440928943106e22ac55c46ed8dda1f9a3f2c311037e0564405479b850e32f43cd87e510411f5e98e87d715860d723f2c2871aaa1d1c0148327109632f43f385c30fde4bf43f247efa2a606fc82e47e7a626406a3f2c18b0fca06fc07e910710b601242578e008fcb062c092906902b2414418684af0092099c407479b850e32f43cd837d20ed1e6e153828710963554014801306fa40fc8c0912b07fa03f43f29361057a3c021bec3a10e8e170c143837c8bcf179c4ae47498d5e1a9c9374327850e32f42e18815064e013483087e70e8e07048c887a906fb379c3804327850e212c6aa8029002e004c65e85c30f360c9c3f782a706fa1d2443990770fca40fa439d565073627ea3f2c18b2226460489584af009203f41338ead00f216343f2880c8fdf1fbc3cf8821a35606fc83b479f864e1b3c4fd879f0f2e1f644d59252902b0a1c6aa8017002632f44258815071206fc3f38fb902b22ae43cd88af20a2205c02489d91037099c82e4815850e355400b8013197a212c40a84b10fce406c834885b0b7a1e6c0c591071d5a03f48a94815850e32f442582a7103640148309137224603f404b881490370a9c25886dd13d20a1c4258d55002e00540098cbd06fa1e6c193881b1f723ff47f489a3012e1d2416188a523ea248414a90290c423e846d98ca48e933d5492c8749152e1f6240dcd550026005c143879b054e12c40148cbd1096062c43988791042025c40d487981fa4474878921300922294236812722e621d61ca91f290e723040ac9051157201241338b109037062c258881502b2206c8284821a1be0ff440dc5bd1d5920561fe85bd1065202e25b85bd29dd))) (q (q (ReplayFast.packedGroup 6 0x242c48280bd047e1c240209273265a167c17b87870f964a04329830f0b26165c31191350dd2477409887e30646092416280ff1bf50b164118dcb017508fe16781bf155d050e05b90ef01b20cdc15a917d254222a448288af104622948fa85bb009208bc7858f0d005e0a9c88d922910be18a47188723030e11b41b5875f058a08fc3ef812123f623bc36186bb060644d205bc0d904c60cdc13785b7125a229445788ab115247d4411890b120a02dc3849543265a43c417b81431812060495e82a7070a436c1a7853517e237dc914885f1c62061c34980fb1d12008a0c0c7872502194c2cb85f50dd1050e13180b70e124cb406c954304de0cdc15982a9015a34d495e40b781b20cdc49688a9120a0ffc137833905ee02dc82682b705660aa487892bd21b61e1c18c86290dde17d432740b786720bdc06c8337125a22bc4118817114a0ffc13783bb257a0ad487880b700e22b348708385024e06041bc91f31ca6436a05bc385005e003c00580b702862c6a1ddc92d115e208c1ff85b7005e0c640df8a13142a003c238433981b2098c19b892d115e208c45285b704de17246598c09067243ac0938385257a06fc33b4385805e0a9c86d846d00da52b219cc0d904c617246598c09066e24b4457882310720ffc2db826f0d9a062c01890ed09723d4416792bc806307040184337866e12bc384433784c64cb425682f683cf09dc13590ee8303305c8b840d984c6079c7ff932d0e1212bc7fd826303ce3ffca29803f18124cb438485b701b20e147fe40d99ff6098c7e781e71ffe514c01f8c0900524cb438485b72542229445788a923ea208c48280d9257a0a9c7f0857f10be1c8c71894ad030e27f410c81c10ebe4a8c06a882681b3098c95088af104620e445288591152514c01480170b6e174c71c8e37037e02f416783e701760874004800f0126025421e830d1fd64754191824901b2188c163886f030207f206cc5b70e861cd49bf80d883cf3fec36e81e70e1212dc19b8017007e30241dd8ffd25420ce445485970d761afc35e89051fd63fdc181836b10be3f841bc928125790eee7fd86dd03ce1c2419b803f181212dc2db8385856a0aac95e8fe1037e0dde04b84c286733fec36e81e70e120cdc01f8c091f9e12dc2e992a1114a22ac45484071216241419c433784c608e42e38ffd066e3ec415482b31fc24af43c38ea8866f098c7e78ffb0472171c7fe84b70ba64a8445288ab1152242c4828337080e0ce67f082a7257a0c643e5433784c608e42e38ffd25422294455890b1152241419c8ff70b2e1afc9408feb257a47cc153836b10be3f820f3c2631ff60bdcaa193371ffa0cdc60492a1114a22ac454890b120a0ce47fb813303ce165c940893f257a3fe425d8e2286733fec2da8fcf0ba61af42ba8fe1054e4af43c386e90bea194a0f3cfcf1ff600cc2da85d3045e2214397899103ce308c4aa88a4866f550c15482b3015a339a17bcfff1a1e43ca150c2a1004d0bd613c8b8b04710bce2e080ed1df61e9456b90650c6a31445b741aba65a01042e486cf23ae04c456782d10356006c4ed8251167a1c7c94b865d276106ae567813123ae1b3c73f932d008217240d58337273650bc12984e32a790a8e17a82510545058601e85c7018a04240b0808f03ae2bba138c67d27ca2baa108c0f304e23efc971821085df1cbc0034211a122104485b82ef216a1a5c83d82690b760bcc84382f7042223e418fd1f510b21a12179d09120f60bbc85a83fb05e50bde17783ba85e7174c20890b70d2e09a47f282a920850bbe1c2827187fa104485b909104e2127c85a42718b8642440178411216e16ec74b8e9924da229445788a910fa205c411890505ee410c07e842717e202eca8494ad082e002404a80932162421c83d94691636190c13e85df04e2085c2d790a90d760ce46aa8013089a0a04267832321420bcc177818310124c8c42681fd1106226c18f83770c4a24fa17bc03f1aaa104485b85bb24da22bc40b802f2122122483d826700920bdc03e448984fa32f220bc0490f9d03ce20890b7082e001c07990b521221a5c2448fbf04ea29d2244c417006e316468a40f389ba212c7df85c3082242dc02c80f30912129483d80490f9e424220bc4dd082e42d45f682871a2912964258fbf00b20fb430a85dd215d122613e92f0882f104485b8489082e3efa244cf3b1a29105e24f90908823104420b884b2169105e1fd815e88233efc1fe815e87c317443c143bb87f642d2054c0a90866153c0ab438590963efa0eac6370d563b1c0ea87a300323bec3058ae085ef064485442a385460a8459e4209875623da08ec203023a00fc08489b1041a082417b8384868f0d9c1a34385a8a650b41a3c4e1252d04761598109019613743408790821300fc4d881310212042c06f8203070a0d1c02182390566166c08e83b189ba4a141b487c70a250d1e01f838501c60aa44d8813301ca042c06f820304120164215932d0b9251cc06585871bda30ec047834708860d9c2708a0308210e1610182b30761076e2e581da83ef2b246098385189a2e7c02c8a570ff200dc57683bb03ee311c1ad850312ca0e5462580b107661d0451c83990ab507de1dd8417252230fc1ca81f718610eee3fc8059088248242c5852a870b31341dd83950d661104571805914ae303406a8b9f0432) (ReplayFast.packedGroup 6 0x1dec00f92b325220e249978349030234945f48d4f1b6a05ac0a2857301ed06063bd85052565007e06087f900b206041338a6f18de2c5467b8d2b043a4bdc9489409177a003467d8395199a16043ee8cd90e2205ac22b875f032e007c67742bf954a311c16a8ca88303060413342698182016458182d51455099e060805914de2f44609421b818201645548c4b05aa32b20c0c181018233ec0f1c3671ad50606395857d1ded03060608181154e2db462481e31bba28dc1338dd504362f9c6b38bef1bb5099e97b932f2522376c1b083950a41086e10c854117de376ca12895306ce2d9c1008395028a35349928b9905ce11e469141e3830203045538b6d18920e845bd895315190606060818114c60b6c60681e3195e0e845bd821a83c706040608a6305b6303451b81e3175a079e6b3940503cd078e0f18c8d072a4a4410dc95303cf317465441e39efa32a497b932f195a0d840378c7c8303030416c82d714ae060452181e307120e541d08a83146e2aac0f3836706c22aa40378a7683cf1f7c0cb875f265e2a9410d8f470a821a6438b81451455078e06082d905ae295c4a98aa914564a4481e41df86c235b20c0c0c11ace50148e88aa881830604060868103c6066c0f38bea8337032c1cf81df0335079e0f1818103cd09962828bd283cf09945698bbd285a2fa41ca8bcb00de2f141b0932f03cd0996a168be915a64a440f3c50317c9078e0c080c1006e079c0f1819b873e33420c0c18103361a04133826904ca0b1415f8c470a06150462584dd237a0e5460f8b9918510afe16b82be858b32a42818541195a13748de839518fa2e6464642bf9baa150454684dd237a0e546918b991a9909961328cae84d31e4c0c08c1284cf060463b8181168e03044e6803707de1fec9fb86810336099c6068505195a46f42df892904d20182133c181033605145a380c1139a00dc1f787fb27ee085c340826504ce46f42df89290bf614bc1348061185231cc60f42698e82388438a42678a0a2942132cddd05ae3132124cf2718890606a16868104922c540c08b4727ee0d849594249a85a0304124921504b750b43408ddf19f62d1c9fb83611a9e34945cc853b1e4e3742124c68103022d1c9fb823f8a0a12420c0d42d242903060c0820503c61a041cf94051f0a03045624205a85a0814945870318b23e12102d42d15a62f7c5f4868117d61b84047870311da001a0f3c0cb03c71bec5cf41818d02060426e816083372d9c58182d715d905860d9808f029205820c0c1b3072a023c0a48181194a36f416b8c41285a05865c981608303023c1148181000e2e4ca128b41237a0d2463b86e70e9a377416b8cae830308a43818d65284a2d048de8bab0692096c030874d182505260d9814716be052458a4147828a051c67841618e06001a0a9c663288a198c3f589c50d61050e2978b2281b3198432d87f101da493205fc67d0b0102de99f8d6c816b10c421d40ad895a12bc003406184c600dc05b8061006602b405a80d904d2050c15a80bf0d2e1c8c1538fcc828702dc06c82690b6e02d405680610066098c1028143017e1a5c95087432a4a229445588a90e46165c7ea88c9121624147e681810ca62a3c3c5932d28a60bfc7dd801710c23f5c705847a828702dc06c82690b6e02d405680610162098caa182ab25c20ddc7e640d9816a02b403080b1016e098c7ed82651496036410281431ad2550c00c82ab1f8e4bcc9058fe7057e058418c830d151e054c801416183c62e9a0a9c5c70472005c3ea91d5130e066a0a1c2051fb600cc05882632542229445788591072208c0a18a8f265a514c7e392f3002e0f9c05d8009001e0b5416d81530e860c342c9900304920c8c8ea4143a54222a448288ab121622bc41188a510b200cc13187cb02c24884940830f1f8e0b6c16b8593200649cc05c859f00124774191824881b302dc05a8fdb015a018415a80bf254222948fa8df1054e3f9a05ac0ad00c200cc05b827501fa099c0a1827504ce03f406c907f006608140df80b482c30c643c387b082870ad488792a1115e208ca5682a721b9036601982630082550c996910f151e4a8445788ab1152208c4858905295a02ec86e81b3054e08143e5830f027643e2056c0b704c6036413a8267095e02b483f40d9816e03640a184af1f8d050e13180ac81b302dc1318269095e3eec056d32d095a2a3a030c0b704c602b406c814304d201847d784b7007e514c547414381b202b424c80b704c63edc01f945319662a3c0b084b71f8d03660568499016e098c827827504ce00fca298cb3151e058425b907e815b02dc13180d903ce08140a180611f6e3f1c15b932d017e2a3c15480ad1d3a3f9a030c0b703ce098c139826914963ebc7dd8061015a030c1d841e7816e079c13482b31f5d079e1598fb68287036405b826302863edc15b803f017e514c54782a90f0e3aa47f3414381b202dc2db826914163ebc45482b7120a0aa405f83a51f99036605b8263209e09d413382b7007e0acc882910f28a60aa454790dd0f0e246c31490f9015a195483f40b784c60cdc05b80d920b60adc15982a9007e45f495e911b28a618a417b85fd0f0e02b432a870881b302dc06c81e71496050c8be801900b201d20a1c143257a036405b90ef0092098c19b802f0b764a8445288af115622a442c88391046)) (q (ReplayFast.packedGroup 6 0x30c0b38ddd17ce266c01382830a2a373a060c0c1003e1f8c1b58037001a045c92d8441246e08a4071872b06d21a04a5d80c90186059c5b58cfd04462fac4cd89ad028605140cb85151bb2280c4b640c1803e00dc0068117246e030458a85031f1233da060c75f0182007c2fa87e306d600dc08b872b06d20e340a1800d24b648dc11480e306921caca5d80c90186266c10981670352051c3e1416784523a2c12a87c91d820ab41db41478dc61dec3958a03160a4b1449889230e7652943858020828700dc00681171f1248da08bc01f0e56030404e80f3022e28ac0a181010a062a94a0282c482872dec81e4117813a0304079801f0e560da416d81171bba2dec5464117813a2d9c00f872b0ef613c46e3817b151a50141168be70506058473d8dce82032aac16d8ddc81e733e416d8a6e81832bb400f872b182603045bd9405189a09245cf40c19d06007a04ec09d003e1cac90a40b7a65203b4917409d970a003200fc0c1016e02745558c4d05b6007c6ee409d81e6007e04e80c1001a19fc00f860d0c0e04046a193390d220a7c4ee886323d21dbc6ad41018cfe1eb45bb40f3813a030405b800d03ee4e246b3818105b62f9c67c8d4d170e07c2060c01f001a212c65e9236816f027400f800d016e35b43a380c10d0e26e458040c1816e0a4c2f040b78cfe02da04ec01f001a027494580c117d219fc4c68d4f16d233ec1d0838b028a49dc108409d9896007c5f68ddf001a2aa416d8ddb170a1fe49c48d2b1bae52046a78be90cae1f8404e844102023aec917409d97d2353c6ef89f513ca4e4a00fc00d003e02746258ddf01e62aa416d8ddb0cfe4e0c38c8b85271234ac22086471bae353c6058be881e7027400f800d01c62da401b94bb17d2496c91b938919f6088c69d8145056603ca04ec01f028600dc10d8167022e099c0e6808f0ad202745f28bdf132a23b439b409d8ad2051c39b809d132a279a0e6c00d16d62b4c5b2925b246e4e242208149044602c40e64117803e050c10d816700c200dc00680e304560fbc08b8d5f17862934061821f286a0b2c0ec8ad31696052439341d980b200340ec8bd31ae635ec6bf82170fbe4e2467089511a71076602c800d057a01dc39384ed03b2201c2878567028e2f9c5f58bdf0bee14dc81a4167806e059c0064267828600dc00690cf01c648d410fc21f0019045e00f8143006e0034071822b022e433c10fc2a926a1086e0a18037001a038c62694bb173e086c6af83ef186234c4867849726a24da45e182ad18520e3c201421b82862bb4623821f043613dc620421f989a00dc00680e329762e7c623854100b231243ef935126d20a3c614837b0d322a5210dd0cf0019050e0068143189a07dc33f8155088200345c28d6727120d6a0fbca57001a31246b3938915da2e7c6148c131efa311c99783630bf6307c2978b98828700340a18d672712060416d8ddd16ce2f9c6a68cf9043a07c60f8852f0a8217ec6ea41f196ce05146399325035e348a0c0caab1456290c5418a6f170e05140c08c73264a29dc0d7c2e723ed060629785410bf62a920a1c00d0b4219fc0aa91f11a85007e00f81430fd6198c3584143803e003406087e90d024a2c01b898d07422dec6b6898706922ebc0a18a5715da2e7c6148c47182647e460f856d0639050e0a182db17ce35345b38cf91a4601c41c585b082872a0c5378a4314ee0e2c1748b8c81fb0a9c16f40eb81d6055a00fc00d0cfe007c060cddb18960b6c3408aa8803f0034341868717b1003606087f9003e003433183a11ada03f410d8da109161ac457186790cd903f600f800d16f6099c2818268801b007c00680c100b22aac65782d51899007e06087f903e2007c5bd9214803f03f40608d2b003e003402c8aab17d633f46ef875b1bb103f62be9214803f00340608b6b25ce2dec5b48b6509fe1d62006c0c10ff2007c0a1818101fa34ac56981e3001a2da42c086e308824fbc4b08f4716c6191c59c8d3f072a06bc24040fd830203043fc80fd03e30d9c309871b0ea503f606080fd1a56050c2818be881fb050c00f80c1030207dc28181450a820e440d9821f0fc21dec15f8e4b039a25b47a388e501fa07c441f819306920d346cd839513ca0dcc68642bf828615f406087f900b211042c0867d131507de02c850303c62aa20c0c1430182016413481810a022a420c0c269018234ac0a1877b030207dc280815e8303050c13482d5243d050e0c082d7057e050c134c26915d90afe0608d2b175a0b545cf414385ae0afc0c08267265e0d8c1a4822d25220e541c4801f028a0bdc63e8c8d02862e6217bc21d05aa307c614842f18610b5e15f818104ce4cbc1b1834901824a441ca83891a56007c02c8a5714c628ac5218a77150601d45c3814508590afe0c08267018234ac00f877b00b2086c15f8a2b058b290c0b082831e4e2a8a15fc01f0302086c06082671a561dec15f826905aa2eb40b082831e4e329a15fc77b173e2bb4124c16105060922133c0c100b20afa0c0c0c103c603040c08b65003e34ac5f2814507221fe40068dd7050613c46e68dc504ce0e54685923f04221ca481942679a562f943bd81611bae2d942788dc50506373423f8d4b00de235c6904181818234ac00f877b0ff2016497b932f2522502400683950b02115c248818114ee2aa40378a828303) (q (ReplayFast.packedGroup 6 0x102c45d9298855f009410f831d1cea128c64788cd11560abc55c8e26855f009410f884b1cfa128c64788cb11a215c42b682ae863b12ec145821f004a07147408e690f0e15bc2b682751b7237044ad8dba804b009410f81c512e616e401984ad07920b2c455897911a612b42b8856d063a141c284873312ea212c4f4897b031625fa18ec3fd109625ea145c1331c45009610f828b00663224012831c85bf15cc2b78d771b5e0fa42188f5c804b09d410f828b0b720ab4012833905be3a7c25d8d730b720ab41658f7707fa212c72242df8ade146416f8db91aee10c425d83e91d350ce601985b9079222ac46e854511a63aac2b8856d05963e6c4f4884b1e72393439983fd0a0d009610f828b04ea00cc2dc83c9115623742a288d30686087c145827506721e1c01985b9079222ac46e8545055a00940068ef8804b1f042b781ef03f61ed42b6851905be37346bb858508ae11646e78aa3004a311416d800d1a0a1f043dd856f0f6a1a844879425123a37449628cf4867300cc2dc83c9115623742a288d30ade15b419c83430a3236e46e985571b990d0e2b8856d05963e6c4258e4d07fa31fa19cc5b9055a1ec418883191e3e21d47a443378ae615c46db8d731b5610c46998492865715cc2b68bf708fe378218ec00d1e050bfe2b9857107b10a2e0e2821f0b7a00cc25682db055a3e947bd828b1ed210a417f8e551f2a0ff4648428b838a087c16d8fa5095a15c42b683e90b56229445587ff11a608ac2838e550e660a2c7a042ff8ae615bc21485dd086239541ee83fd1b0a11fc6c042fb8ae215b47578d0718fd0bde0ea928285bf15cc2b785711b5a36bc23f8daa85b712b413442d7801a25f2165c5710ada1cbc1fd85072aaa0f02162c55d07a509a62b8856d04d10afe2b7856d18c50ae62b7856d1c8a32c472642af8e5e0fec28342ad98d222ec735429b8b7a16ac91d88a70b2a23ea0e2c00d0389086e6f482b90a3e1dbc28d85e9043509d6256821e838b0adc10f81c51cc1099e1f585ab03ab489c63c41c5856a3bcc2b7856d03aa3c1c3c481c50952152446e88ab130907561558ed512fa171c2b8856d0b7a00cc25682671df20754786826987f629ac2d54267882639aa12dc3eb18f109560ab8af70b063f02124c1b32a7908fe0199282845715cc2b8804b07da0f4a10fc00d1e29086ea0d83da842b48dc98842058d264c9401186bf108223bc2e78d5c83ef31ac5d841f18fee1ac20ecc8512499073632f86591729071e79085808353115c33e87f70b01066e2f68060830305245ef416780b2212c021861c80cf0e2c0334161832e0dd20a3ca7f1431050e07c847f14f9045e93a801307e9040617d8e650a7237e42a08df4811700ec04540fd843a4d4a07bc30d061e001a079c7cd17fd038e1d184428183062c2ff401fa4a61e645d5400d803e0034903938901821a04a16809d01e6038c07b8ddf0a06376411f932e81ef50b434080f702c2027407e8d0d1a9e140c08b8d4a81fb50b407e8d251732096c9fd40fd8a0601bc14181471a4103de5e28be9179601bc5f540f38182007c0d9819b0409038e060800d271233643408cfd177a038c00f9207285a027411f8cfa81c708a400680e3265e442c67b828f042903060069389003e03cc1d080f701fa0404a1283670406030499d82af1d25040600f800d240e33ec2828d1081fb03dc07983a1073e00349c4801f240e04041b380fd003e0034903938901e60e7c1d080f702020d9c0a18aab1aa2377c69387bf17d5050e00f800d240e050c6928bc502c20a0c0a3cf271a3d050e08b8d4f17d23d4c5cc411780de2f2c0b082831e4e3522080c0f701e60e841cf800d2712007c90380c1265e19fc3fc858106563a4c07ec10101f903de07983a1001a007c9c49207013a0d9c0f180c081e7003400f9389240e254c94880f316ca2da404e84f516be03dc27f815e81ef35b413c80f68203007c00692070202140c69241018a06353c6ef8be929022e62079d291003e254c0069389240e03cc6eb8d2119ee352c07e806f2516376207bc5e113661eba079c01f12a64a44280927c81833e146b6800d27124cbc00f92070182027407980f701fb34845528be51bae1efc6a540f78182007c0069207271235b404e80f3265e03dc281938a81ef140c4f240f3a65e4ac467d40c19ada00349c4932f030203045b38b6b16722c545698f7d16c903066b6800d2712060499780f317ce2f9422a80c081e735b4006938903024cbc00f920701e6348c6668d0d1a423df469340f39ada00349c4818104464cbc00f920702d603cc67b8d4b028a0d3417480f71e324fcc74a40f39ada00349c4818112d635b40069389265e030628081c6813b4acc58a401f801a02749c4801e813b03047c2401f82020a3c0798441028600dc08b80c1013a007c3958d6d01fa0dea080c0f3022e003499c815681e700dc08b80c1013a007c395800d1f0a4e246b6925b028e4ce48e4835906b603cc80781010dc609d48cd931d2331051e01b800d24b603046b693891f0a050c08b809d003e1cac147814701fb187407e4147a39a0dea0a1c00d07120304542834305520e24060800d05760a6c60192c30445045e99780c1822e030400f800d27122ce40a185031a95045e01b800d022e48dc11480e3003e1cac1b4809d16ce33e434094bb0192) (ReplayFast.packedGroup 6 0x3445888a508de05842578e8c82c3071400680a905ae00cc01286dd0f821eec2b9831d1b56370434e84571b79043e05480e90a9e153401c835905ae14bc0e280250dba34143dd857303de07ec3da8e9f016a00345ef8dab1b8206fc22c878f1ae62a8449a83fd089503a607480f981520b5c68287c10ae615bc0f781fb0f6a36e40068daf08ae11641a78dcf15460fec1fe933481d315bc1ba8d76816b00e42578e9e815315bc2b68dcd0ae615b46d885711b8a03e4074852f016a0b5c01286dd0f761ed40f2810f086e069467f88d71a96348405485531bb20e3c3c7892b112605841748cf68153009416b80b501d215c42b68dc5021e15cc6d88437034a07946bc8dbb0ad21a24333876b0152082a0d2c4b90a36134434487d8821f15cc2b68db101d202d416b8025034a12e428d8dbb0ad21a2410389bd021d081e2b68d790ae237143ec80a98e3a02a20d2c1e50ae615b46d885711b8a49c421f820d167e06920f2c56d0ae636c42b88dc501d20b5c28c84311a66480a0d2c56d240503e605a856d17c903a605a856d17ca00e40e2800d1e0e070474640b5807215bc2b680b51b9a069411281e4816b15b4684855509e502a627c8dd6807302a42b684f3016a02a401c80250ae215b425f84bd0a4a149c3e6820701f2371205acd090153009405484bf0bf502a62b780a9016a35da054c0a9016b386c01c808f129e2dd2054c56f06f500e601c80b50152009420a9343011d00e62b9856d1b620b5c218843319b602d4012856d05b6390c29180e90f861c74628942300721dc46bc42db85ae10c40548cdb016a15bc2b684d51a66135c3e682070a520dcc6fa40b581520b5c012856f0ada12f405a82db05be10c426a84d70f9a081c2948dcc85bf0b5c0548025097a02d41b282db8ae615bc0bd84311b5e050e2c487c7028505ee26a8af909ad02d62fd8cda81530b5c01284bf081205ec219843105b6115c05a80a90f4a18dca4b40b585ae160c012833709360b7c7ae851f0a9e0bdc2738f908153009416b817b08660b6c2c18b7f081212fc05a80a905fd0b6e66d82d702f610c40128409097e34cc3e1417b804a102425f817b071a0b6c2b6857316e6378216dc02508120e3416b817b09ae083416d438d86ca0b5c1c2c0ab15ee16142c1801180223f0217fc1c500663e547948fa50256126c983827482f715cc2b88dac816b0b5c01291d71d6202d417f817b004a10242b98571070a235c6c14385804a10242b785710ada10c4a0d8d971c3636620bdc17b05ad0d962b9856d1b610bfe012856f0ae212fc25e82fe83473ac436781a323ad02d601282d7016a05ea0d1c5c9265a01045bc81a3121a0d94151943282f7009475891d7070a12f40bd8015277905ee36791d725a61ca40bd838d0862136a1c6c157083e105477443858ae615bca1e8b291b5e10c4a0d40b58d9e475c25f8409277a00e4054877111ae02d2054c9f328da02a477642f7838a00cc1f582f682871f140a142558862016c12a437b9b720dd627d8b6286e7383c27e8b8886b315440d2822703c90d3e2b7854d1aed0d0e1668d3329c50ce6255816685ff50f446b8d9685b7010425f858509c9015663c80551ca10b2e020945a855f163468b88ce82571b1c095847c84eb0fec957426787f616dc64c8c5483ab0fac0ea83ce843f18d462841c5801a39820b3c5710ada062c1f8843500ab15cc2b88c04808728b47b0402584ea00940b38043005e0abc0628043004a00bc10f8343038a087c75580551d65009610f84ad004a059c02182cb1c9a099c0628eaa84cf07140218f9f05ae087c01a831d1ee602947028f6104ce3e6c2638ec905fe1ffc45283e905850b2e0e2821f059600d402a8e5505b6212c7d242db843e00d416d42cb82ce009410f82cb04d2212c0628e2a84d303147574025843e059c02182d7004a07147408e791c4e12cc2a288d90ffe22c42058e7125c6396c17f8e6d059610a473e41678086087c0b38269069e12cc19c434f869e0b5a19cc025043e389c42582cb1cf909a616b80251cf2044472641678086059c1ac40558b7a01520b3c21f095a00bc10f85710ada2ae41fe833904d222ac0c888d311ba141c39585451e72059c7cd4359805e071410f8f9f09660ce413481911f4a01ec7a0434f82220d62157c21f0b7a00940e28e811cf2015653d8544800738ac74f80030455010e02a82af05ae0d3c5608373043e0bec0218e4506863a7a17dc02f006a38aa021c2d70226016410f84ad0ae215b41348377192216ac45588d30a0e1ccc1ba834305f63a9c74a9485008618ea1bac3751c550dde1fe83e91ca2390421885dd01562fca1a7c21f095a015415782d706e60d3c722888d1c5600d41348e5106ea0fa47208431144a02ac0ab858500210dd610f84ad006a09a472882d70ae215b41618c91114a22ac72487ff11a61464a42850724ce16743958733086238ec72082ff16fa38ba1a7c2d7043e00bc55c83fd0686229464887ff04560d3c1ba8e9f29ca3a9a1bac88d19bd0dce10f84ad038a0d6401783fd06860c74648840c86b3003471c4339895a15c42b6833915710d3e7ab888d1d350b162b985710ada0fa428488cf11a61ffc45582c480ab0b5c02a82af804a087c1578e57006a12dc1348e7d0686212c7134343896e15c42b68ab903160ce61fe9558863b))))) (q (q (q (ReplayFast.packedGroup 6 0xacc0138e3b1c7e06341898b5f007a392462a88310b3100f60018005095e00942b7856d097239340a781c3106a236c2a3402787fa009a01cc003000a12bc01a8275007222940c5818d1c760044012803f08560aa415b8e2f1c7238cc18f8e5480070014012884b000625e479d8039031a25d201cc005095e00d42b8856d07f6556413a40038022013c001801112de00e47208111007a0fec7b28289011900f600180110072390400284af006a00942b8856d05663cec7a28f33031a0c4c28488d511a620e4455814f04ea0f1c7b08f650b76058201cc003000a12bc01a85710ada0ff40c5850911a622ac1e385bb014e3da2013c011056600140c5856d25222d52002c0030022009400286cd007200f425e92d3008601540138d95013e134c7a281dd2641009e008803d004a12f409994af004d027e0088025097a1b34969803d000615cc05280a3277a36542698f1b1dbe249c7ab4055844e4c82021c011004a12f4099804300aa075c8e14043802200940998e43007a000c04f89ef004e0cac02f84a7008501560088025097a1b349698055007a02a405081cf019d02a60088025097a1b34969803d0426334c4cc4055826600f499081cf03ae031c4d88179042500e60028003002200944bf8e9b00720444089810b1c5604dc1fe80550152126408794cb1f1e1474269920c815315bc2b8856d1b32367423f8d9080ab00440858113022215cc2b7857107de360c6c280c9018611fc42e8d810a3a043a01cc0391c560ff4002856f0ada02ac05a80551b3a11fc3e14055807238ac1fe8055015202d40018e9b12fe00142b9856f01d2361423f8d81021e16142c186d881d3000c74d897f0862115c74f80191d660cb445d840a816b15c46ba40ab807238ac1fe8055015202d40018e9b12fe00942b9856f0ae215b46cc8d871b3a10dc0558fb4816b00e471583fd0ae235d401c8e2b07fa015405480250e8a000c74d897f000a15cc2b780b51b0a11fc6c0810f0b0a1b6205ac0391c560ff402a80a900063a6c4bf80250ade10dc7da8d770157001423f851b021e35ca054ceaf1c5615c42b68e9503221ce45a88b551dce2d6202ac0391c560ff40018e9b12fe00942b9856f0ada17042ee80551d2a06445a98b55169a1dbc21b845718a202aa02ac0031d3617740128747048100e60018e9b0e7a0042002c0030022001474d80b50e7a0014753849b00063a6c2b8856d05f638ac01c83fd1d5e02a402a85dd0322141c74a872b048100e60028e2b05f63a9c24d83fb015200e40c88e94807300942b78571125a229442c88c908ee04ac0908e9123aa0c8c1998038816b0014753849b00063a6c4bf8011004a15c42b6805902220bec7158e8d07fa02a402a81910a0e3a5439580ab1d5e29642358e86815717042ee8614815315c42b6849b0a1201562b78571119e234c46488ab08ea16441e34005800a004401280c5265a030c4cb40058022031415b80cb021234ec9254003804a15c41e58005015202d43b880550ffe22940018e491f22059c49686052a9e3a9a001c0a9016a0f2c3b880550ffe22940088025000625e44bd8167125a25fc25381331c3a25da001c167015603e407480a9016a3abc2db800282cf02d405484af02ce075472840e9816a0bec05483cb0ee201543ff88a501d216dc08783c681d302d405480e881f302d417d80a907961dc402a87ff114a009424c84b9078e16dc074ceaf1ca20ce47cd40ab804a02ac00840b58152004407480b512f2044413440e9816a001401280e912e251744bf40e98022044412d87ff11f2174405a80f901d23a5439c944304e63a3207ccf3b004902d605480250ae615c42b683e9095e075479d8f3d031a142415782c4815700f4a2d40a9804a02ac05a86cd015225cc07680f9136a069207cd06501f106961b7879518a103e64da85c116de087c2d740e9818a004205ac0ab000a029c7ca40ab909602a41f4897b0b7608ac3ff88a524d902a61f485ed0151000e1f48011092a28b400140a9802202c468287c10ae607bc0fd87b50ada35e46b8800d08ae11646bd8a91105e1a82053c2b7002100e672e8e86800b15cc2b7857109360fa401c847708ea001405440398ae615c446588cd116622ac1e883d30b1a1572008c039002203e40e280330ae615bc2b8849b07d2029c23b84750153002c2c8830507a5029e00880f907d200e424d81c5006615cc2b888cb119a22cc455952707a100e600880f9004a0b5c05a80e90152161405380391d4e12bc0ea83e9034a3e42008c2d7016a03a405485850b0610c40558af7002103e601282d7016a03a40548585014e00e40e280331d3603e47ae84af04ce3d92053c519014e278a07cc0391d3612bc07c8025034b170405480e90ade06941a78d8e834b02a407480b5004a15c42a6854f0a320d0c6c640f9816a0b5c07480a90b0a00e41fd837704aa3a6c25780f90a9a146419b40f9807202d416b80e9015216141fd837704aa3a6c25780f882c30bcc7b440e98bf602a205ac03901d202d4087c4af094e3aaa05ac1c501d202d463488b1114a22fc46e80390066043c1e183fd02c2212c71540b581d200e40e2856f0ada3dcc74f80b50382151c46e88ab1146282c1fe8f7702c3212c15c410f838a0ab42db80391f360afc75740e9815203a42a7854d0a5e00e40e2810f18d2) (ReplayFast.packedGroup 6 0xa005c1330d9a0332001cff50bda24b445291f50016425c0208003226204c402391410c5a43a4074916d265a172436791d71d620a8c19e82d104a2010c1b5825322320244310829681d324b431690e9114e200445588d307fe16dc0f4873122ae06449ac84cb0a15011e09880410bda00bc17a90e900c2174c0e1832323aa07148b640038016425c0208ff5125a229c40088af102e0ffc01780472282046c001916d265a10ac074826321d201240b9807d0e56162c6fe4003846624b4455890b115e208c45283ff0b6e00bc77e86bf061e453415a916b0e5e157c55682b3054e415c88c857f03f2217c31480032959046e49688ab12160ffc2db8ce501d245b435f949081d34504020892d114e20044578817114a23241ff802f265a10ac25e826321d2459402481732956517a023c00b212e3fd449688a511920ffc2db85ed005e046c31690e9008e33940e6916d097a4594171945f22ae132c9ac4047925a18b411988a523ea0ffc0178efd060e453415a82a7056645ac88c90570b6615fc0fc885f1c6202cc07d80f50e1e0bac0cb87fd10de011c04f400b828207540a08ff5125a22bc40b883907fe16dc2f6802f027a450408d81890c5a0fcc03e90e922ae002c0a8935902ca1dd4189916d229a1b3c159810501d205e45bc916709721a8a09ec92d115e205c1ff85ed027a455c69690e900c231ea09ec92d114a1ffc09e8d5722c904f62f69239027a0c8c874806102e1075684b8ff50316075484b9131024a08cc7fa892d1152241445285ed133e16dc9768775061a4534159905701d20ad48b582a7223207e442f82ed030e1a4c203866b0147173c05141d5a12e44c47fa85ed133e2cc20d2ce4f22821cc436e85ed14e61d440d241cfa2821b742f68242839b1cc414d41c58dba3ad413a872f041d070e675892c835b170c2ee81008143028443682c6834b2d6467d834d265e449c68d41a387f609b49e18274834345f43979180831b02d42bf41438a9a050a074c0e920ad01d65c18075177e2bb20bcd097062e0c248b6942f226105862d1859d0201057e697810082ab2ee45e4401188720042080c61b13961852075c06d08d9022e33f89cb0116170c01c808881b300347f640398cfe1fc406c89cb0c0e183401c80eb17fa055438f8bf51472274c320933b241622e412f40eb81b2181c4e5867f18d62e141b18c270c820364303860d0cfe31ac3b78eff01da2ddc3f8857901d500e633f87f101b2016401c8c6b0c0e272c0af8c270c8226ec368874114724cfc306876f035a0a3c3a380ed16ee110401b8b851ace158c080808f08b62d7c0b0800d1ff232745dc8d7282c330ac62b845d17422e64610415f86c600e606c860d01da1fc433f81550e3e00e45fa89d30d961c1a0aac0d90c1a181c4e5867f184e183c0cc829f23d103663f8867f263205843f893190ad605543f89319151203620aac7f100b2168c98c84850cfe05546a188e10d2217a43b8815e82c3196c0b081550fe219840ec40038432000a02bc87100ad05ce137848282cf003484741638e062c5c047800682c30734506414f847a17543de8330826f1afc18888c4826b0d8c26e82b30429046676d932f08cd03f64e586b280e72b4c1328bd300e61404569407397d22f9407e813517ba01645218bd3088e2b4c039821d001a48cc09b84ef17c2272c5cf882524ca2e145d6811913122f1209bc05914862f4c09a8bdd088e2b4c039821d001a48cc41288c324ca2e146b08bad178a0f344c48be1173e0d9c773413597a62b4c3f98457271e19f4100820319ba2d0c30684ef17c21c74774857881fb2fa45f28be7045a03f45f5892f17be2b4c27d8bd281fb4a441c492f7173e1f7c0068395177a2f2c2fd858b0ebe14bc22080fd25461b7437382e517be2f142a6834b05d22f8c731924717c2225c44c88b51116244c56985ed02d64ffc35040fda5ee2e7c2c58441072a2f2c3af87fb0fbe003449a892b126620b4449891317a617dc92886a1175a19a43378bdd03e63dfc56980fd148504ae2fa8121806e3fea08dd16904ee3fd2066c04116f24a2c0b14087a65617043f58b6113f1021615989f1056e32f43f886b11dea0adc65e848b0b42021c02c80cd291a021413080610ee230c2066c0cd0fe232f415b848e82271c7c981410f84f22ad2043c5c50fe2021c54b854a810f0164695948c807b272c02c803d010d042e4448a1f092504263ec876f1f85036e19380da820724dc0818b2a820b1ea43cc87a7020a17bc0d186f70d9e1e840848bf50c0226ac38f839b23e60c0c8e08017026a00346b9823929a61c945134105820a04261cd9476820b041408486fd11010426367870507363ac4224410591ae0e6c8f940f9969635f42788d7481d3070484b40e5999e0972067c06109bd000e0018204818f000c10440458006011205ac0030d6d02ae00181a08153000c08240a78006187a052c0030751028e00193448143000c429409f800607f202dc0031011015e001893c80ab000c479404f8f421e643ec40439f0205ca01ec05b051900e64e18bf4804f046c0728b20804b1744873401187ee0f7a002c0ed00ad000e00880250ae215b40028035095e000c01c8027007a39441fe818b007e10ac03085091d9a235402494c0807b009c0088025007e0a1ca294027800a000c25780350022)) (q (ReplayFast.packedGroup 6 0x2c209acaf318610486100820d1281017699c805d0d21047e0aa8bc71821046608f812100e602745b2813516d62c5408c8f47072a2ce208fc09d16ca047c09b8b66823302a408c412182320e7c0544119823202745b28a2b0442047c71e813516d62d9c4b19389072a2c0c0ca8e4b28624a1c0398b630a5e14f41cb877716be0ed468094a482332ce409a8b6b013a2d9458a811f1c7a3d1c0398d67242902765a5932f003e1fec04e8b5f023e2d9c09a8b6b0fbe384c9488073072a2c545c38951167102763fd809d248201ca04ed32f045a04645158149023e2d9c09a8b6b0fbe00345c3929100020e54231809d15da023403a85f70dae0484581861d0d220d8c4318258813b04d4a1283610139046608f815108b21fec00f811882a3002c0a4c11f16ce114c515813d8ff6007c76d4137889e2d2a09ac3a1023e003494492911c7a048e2348000823f047c1d0811f162a1fe49d093a303fe01cc091838b16724f043b69075077a198c38986cf0b9226ac1ae847282474e8c08f877b0d1a003433191530ca6241c456800d22a60164060849925324a8401a9055018a084208fc12316d22d2c08f929109fe2d92091c11f00b227c403a808d001a2dac58a8123044a2ccc0394123a742047e5b58b150ff20164515800d023e2d945c2822d160603540918135284a2bb40468075026e1b9c5af92410b164e3c172807308822d745938b8705c104de0068ffe826b048c08f8b6516d62c5402c8b690dc604d4a048395013904d6006808d00ea3ffa091c11f16ca08b40068b4b1cbe08b402c858b271e048c3a387488247221444788e10fda3ae208fcb6b162a0164515839f072a01cc59c8f4708a22d2a08ec00d01a607ac039411b8446453a084c0fd0cb64e0c7908367090903a6218838502ad03862db81a281af119c06b40dfa94a19f42b287f90435035e8e48000819b18f43208c6a81971edc8eb8d36819310cc08440c38cfe19ec33e833528690306039808f02920842058c67f0cfa408a022c6bf00660c4449281250f020b0c4638137159a22940dd87dd02fe21f402288768153007c68a40898ff2272c0a98a5b0d61007e02c82290d02006400f82b301960324154811d252213745d180890152514c1a38361253e1d6453c40a981960e1a044c01f04520acc9488059003204740658ba309ba1a041c3801f05664a4405480590032047492584410452032c0648d5509ba0aa406186810b92514c1a3901f0d9a4a7c7618651081d007e054805900321a041148089246a3b7475f9237149e116407080df25221fec05880c1003e17247848f35252e04d42fd8061097230c40088770818308a40548a4f0112116491a80e10182003476c88848183003411480a9149e022422c805900323afc91b923501be02c49fb80c1149249dc30e8a6516ae170c63584450b5e17ec2fc8d72818308a40548a4f0112116402c80191d7e48dc91a80df016203846708c3100c2379412e81350666166c93985f30e7d02c6340805906ce3164a17901f252e1b2c78483af28f102a601b80810ce502265498285023d021e70c932a80ff30e42828c64808f062c84e4043801a4542005c00d0001000e41586f28003000442580028003000c0009097006a301c005916d22d216dc2e485172282068c32690e8800700046038043000645a2021c001212e3fd40c58a27180e010c131827d288243a2021c00b22da010c89886cf24ea005c8ea9565008e0e544c34047808e170404440478e8e0a1c043861c8087289c02190570bda000484b8ff50316301c77e8125008e45043b2916b0b762a043ba830d016a45341539118808f289c00081b9212d010e7fa8001212e00fc1598d55229a450418980432262049415b89df0b7645aa021c03f1aaa45040009097001645b4159914d062602c42e0818b0d9e0aa415b8cbd22d6098c13e80c10b7615dc4d3821913be06dc57d81230151002e0009097096200d4005803b109645a4539872f04ea04dc45391311002073c17a90e900c23a3a005c5bd0002425c25886dd1dfa3fd4513800303162ae45669169114a22bc89891f5102e002c874807f1d5a45046aa803f20ae010c3a582a7056a44640c6916a8087000484b818b196e28f40df80b322ca45348f98379056a0dac88c8b4f22d5002e7fa8ab9115e2244000909703162b34898827d24ea004c140844d22820c8c399831706bd0006005916d00023fd475a8ab9000622bc8b4881713d2450403f8ab121d1002e0008ff5008645ac9968263001645a44f493ab228243a40c8804904fd002e00080030932126c00591648003212c8b487672282011c996826304f643a473788f910b2033400089c106460c948eb9130819b1d9c8a08047265a09ec874884b22d239bc47e88ad14e6010c941916a808f1d9c4259169034a45b2021c0471096289c02389e922823fd40c882b5229a010c8b683151625011e021916d22d21cbc15a914d008e035c8a040478b8e0adc82b954304c6010c8b694a30a2e43a47fa85d300560712021c2b50556010c0239169019a3cec3ea80031bd6126c8b240cd94e645348a081ab22620db41838cd719f64aa41c14047856e0aac99682b5229a171c020924913d209f45139141035643a419f9131064a0c1c66540438e56010c8b480ed06de23d2021c72b0e72450479d87d51d4a) (ReplayFast.packedGroup 6 0x22ac505929922f9016602c8d7a81130224123409d801a3fba046c867047d00863f880ab2a464aa498c81128017002c01087f708ae4cbc1168363011a36246718b4d09e213f46c18d81248224bc9e78bd51b160a0c6c2408d80424cbc1b18b8502f20164006809d00ea35f45488c9b043a48cc41288c309e22aec7c98d74804300841a480590d1a34ac6cd8d6d072a2274046811f19da0d5c5ad411f823e0d5c4af8b550cea2b4208fc17914da2eec67489a92725023666b8357166d0086695802106c60164006868d02f202340ca8d6d1b3647dc7f6811f2a7a0e543bc8167028a257c5ad8675166d065602c808d001a30dc54c931516a9008602c800d02f2065461b8a991b4602345aa807109e236643948bd71f7a1f0c020802102b506563aa8119032a01640bc808d001a140c6258cfb00e205147de804102b604cc125419582f228a202cc19500b24a441ca80592812078c688405980b2272c3fc80ab033906564e580ab00b21fac5bd819c831b4a2c6b38702824727ac0914039807211a20c0d0f121e61e148764157a2fa45fc3c2917680ab1b04362805481e70d541a88352816b025c2dd80b502dd00f60c8827e8077016404689cb01e602ac02c808d1396511490b803b265e393c01e949481c7038c0ab800a81e74cbc05580f2807f00fc6aa41179096272c08b416584f205920bec9ab0b0102861d580a0803b00747ce83e281530c043198a5e804f12b4286401f8152007c997822902f20acc01341798072002a0bbc0330e5905d62d285df2ab905b620d841d0b3a385a0b1cc350231057e921949282a74274a348fbc827b0c344054039845204f401c80a90566293a09cc8ed023104566e480ba82231c0422f8a02821b04640a28072808f011c7fe40fd8ede3d6a057d1ef108e008a056c0411f01006e00d80fd015700642024083862202aa01cc039109600dc62c87510106043408a816d265e3e1435c838681033d6418b830b211900e672780a9021a00dc04182a701021a0401c92970d9a02b42e486c9050a50bc80f8b2f0fda044408a813909aa136416e80ae827305f46f940ad8d0200e438184b90fda00dc0408083050a172494b86c9265e3e142b28461294a09540ba4039a85a00da00bc49d06ce054c09c87f525220edc10080ad0b86355401c8a49002e299403f85790bd5054e4f4849c82731274084c74706fa057c14381bc81e317040a9810081db19bc92f935a81bf119409c40898e3e4b2200cc0891a560062044c0f1003218ac32d866301da272c1b387f902c6037c084804101e20064076808f02b604cc1b387f902c619f404484c082c7055c07181c7000103c6084804101da00644e5805916862e1411680f08213058c00c80ed0212000400c80ed13964e0c2c585328213272c084416381da0d9c5c080190d5a198c3528a5b070d052648188f0826b174c1c940ed81da0062078cb070d72340c07840ed81da08b415a93a081db0064331862b0eca03b415582b50472005c69593a103fe05dc03081350a620d6a09ac2b51a561d9409a817700c2058c9d082010c560be411c801724e6023435683990cb6198c076864723fe0d8c7b68a5b0362483c2648a03065205220bbc13502ae0aac99c9311021e0d8ca5a416385f204d435681570732196c331862b0eca159410d8af0826b1d9400d40ed85f227ac07680e305f227ac220867d2705042e09a80591dad01fe03f8d7281cb141408c407f80fe03946dd92f702150396280811880ff31046b9807f00ef01dc08c407f821600dc3fa800d1c2606040478fbc8037039400d85e32705006e030803701ba1acc3308663131e1a3400d87f10db6272459a8fc112ce52bc03f401b8d6600dc06e86610cb6263c1b487f9270605dc31c867d153e529c965801300361942072c0e50cfe4e0a072c0e5150e30c2072c6b30cc2263c03087f9163203920b0c5c9196504e68e4800a80ff01fc09c832880ff01fc09c803702aa058401b8c330a8615a486384011f8905862a18059010a15a41eb8a2082ab17ec297813906c64a441d08395189a04646148c1f00e62e6460941498ad243441ff8fc4827334ac03f40f38fe2291203fc13900fe31840798af480ff17ec2ac807f174904e66298c3909f62bd203fd29115ea0e8409c8c19028a0e546178c67045a01fc52e8219164614bc5cc9325035e309209ccc19028a319c0d98c4b02c60a0c2788c5f0286316a03fc79d02aa01fa079c501187102fe5188ffa81634d8c605862f052d001601c817901e61d1c3f880050d6a0eb41b180bf072a0bf4058813881e7272c6f380590ff20eb416080bf072a25048118302817f272c07983690ff202fc96840f38e8e1fc4002920901c6002a066c9cb156a052201ccd55002a004c4e58cbd0072170c4f4884b02be1d043f8860701da0aec06682a51376063407986a70cfa2a7c3ae83b703fe0804a3c84db12d2255a0afc03902be170c4e58de7135603b448a415f8482176c0b08d55002a272c65e80630b861aac35782bb02be0a941bf83b712b20da201cc67f007205e435785c316fa41aa0c6c741147105e6076898282e7177412c417180f645f20b2c2f5002620120aac01f1681054e3f685db0bb2013a0a8c319211903de07b87da804f11040134149939609c2079c7c501e5041608285f0826f12ec14540b180b2))) (q (q (ReplayFast.packedGroup 6 0xb6010917d10aa229c40083fd0efa43c40b29137004f1afc1fe802122fa215445388010efa22ac48588af104622948fa85b70036031482e802b095a1bac374830f22a60a9c88e8177012e51d407f80fb005a01c40138541016100b61c986030b261f7c4348294804300142f6801b00f6451c020829321e209ac010915b035a00b4689813b2872007a016c00507fa17b403d9147052643c4135802122b606b489b8511064a0644592401b80d205c404485b700b24afc2f68069213a3ff40168f25114a216400d8a35006244dc0b290f100c208bc02481351cba1eac00594410646035482e8185010a0aa405287fd01364472018c059257e42747fe801b23023c3c022813d20ba0acc8a9401b8b6e016495f909d1e4a22943ff808900d23ff4016803104c6066c036816102ca417406d9137046604943fe846d013244748b09489003500c62db8059257e427479288af102e3ff40188c7b21e100c603485b700b24afc84e8f25115e208c40b88a523ea3ff4016827908d6417402394b700fa00c48ad800922f2043c1f382bd22a60a9c3d4911d2672179c490842322c1022602c92bf00d24274044816504f244dc045905d02c20acc8c0813d22a5022e02c8ffd0b6e4afc84e8f25115e208c0458097223a0a9c08a81bf22a5011609e80448117427402c8ffd005a02e2044c5b700b24afc2f68ffd21e2018478e4085824e04948b99239226d011e02c804680ff0014149406980b242747fe91470312046202cd09d095e0162031c84b22f9016684e8035006e1d9c8a3827b051243c4070917c804345f401783ed004246042de83c5115e205c02583bf0316532484e89e9228d008602583ed005e04248a3819129920efc40688170b1a1ffc45794651146133484e82cb22e5006e04c9161084a456a005c5d301ea03ec07f802b009208bc78780690b6e4afc1c9926d1e460efc3f188a510b23974122816b0d3e244448b888b013e2af40949506800b021408c800d000a008402c80ab0d1a01d47fe8ff31f62189c019952509f60d02002c063000a006c04280590116003403f80cd25922ad42208259001501fe042800501b9018e0bc801a800b006c0bc8109000a1abc03182411aaa27a4697801515aa28040068e290a4601fa031c0050d5e181c3a0860d039a0322002c01b0352001200dc0590036030c0ee80590036030c044920100c62d14073833b0ff23ba200dc059011205b400d8015286a107c3b981f703b9006e044805924ea003405b806101c6006c22080590d1a22140aa81bc816f145c2ce90ca8113021402c80dd01860774045811680430084042c059006d0086010803f02f20acc94880e28043032c04280dd0fe2016405b80210c1a4b24044871f0e9e1b3c0be40cb81ba032c02c93308197006c22080dd00b20034442800b266603cc431811f294a132c37f40258ba6009202cc0cb0076272c346888500b1032e4e581e302b102ce3b8805880b706cc1318357028a016c0598389071603440ea8107019e0da40b392cf03fe032c6a585031a9d041e10e80711a4e088c0b59389032632bc41d9265110e053a068c389043a01c41318757045a0da40678d27044605ac9d0938903263774657883b01aa24ea059c26300e206cc0a280b300b603440b583a11a4d0346131807103660514059835700b608740c9883b24ca221c44983a11a4e053c65793891aa2065c19740b38422051c04e405b80b60e440a28357036608740388263001a07140598369039e051c04e8041072a056c0d88f9d13ad02ce0a281b3001a059c0a38fec80b7098c0388357028a08740e284990bf608b40eb81b3001a162c22081cf018a06ec25d8ffd1f6238dc7fb8033253202cca9e8ba3114a3fac0688381020e05a402d41cf828a1b4a0e2c1b3036b003404786d283630514690883d1a95009e3978ab92aaa009a03fc4a100fd016e10e8829104a20fc02d81b51295033e06081d716e2005c56c40c18dee03042d382388183010406081cf001a34a2060c0cf0f521be494580c0819f073c06781c5036213dc27d8ce88363033c37b86f103ca26ac0e289af039e4a2c56581b1163e2c7457d93ad0b4e2b92067c6f10dee07943e987a9039e1be494580171de20d9c06781c516161bc437b81e50f52005c6b089af0fa61be4778836714d20182067c7a925220e2c0f287a9002e358437886f7135e1f4c37c8ef106ce29a40e780cf0c6607ac03081e883d727b46508d3683d32ba427b8c2c819f07943d480171ac21bc437b89af0fa61be4778836714d2033a0f2c7a90f2e3ed43f483b28023083400841598156056209ec035027905e6055817883bb02ac69f41d983ae369a03dc01900f5020e2dc80828193032446f414f85aa053a018c4b50061017e10b8f4c8023017c00841d79702075605581c283a700ec14641cf8df201fa0e6c0151aa9071e5ad8c3d00e206920e2c7a92521070e006801e837b1a34005805906d1048e177909a81bf17ec06f401f803e048a06bc01f01ad031600f80c48377007c0e94075803e01d20dcc01f170d06de00f92048363007c51141af803e29820d5c01f14c5069600f8a9c8347007c54d419d803e29ba0cac01f14cd037e00f80de82f319f469f414d8b86185a09cc13900fd047e05581f08077007c42b803b001a048c00f8857265d044e01a814d106e) (ReplayFast.packedGroup 6 0x322a02dc02b19262bfc2808c8a805b11540164037805600a200bc263010232a401681ab181a04642818cad08aa079c0398037195e01d46468395002e358402d8068810300ac65681cb023101f62ed812102e901ee11f926d1f6101d67a3806980d200ac67d80e519c101a60368cf680bb0b64338886f122e175403486a08093007400040378742033a015c22d0ff60ee41b3803700f6003411687fb16f601d4948807d287201242d4858b072a017422089291f9e4b7c01586d3174610e412c402b80e606e4040810d005606746668d6318dd02068fc94391edd01f61d38139036901ee116925680f30a1c023407180420aea00ac69b0029019e025803c80bf2d6c0368da5073a01c40368da5034a00142fd858b0a5e110403c8c3d038e01ec1b18ced1a3a05ac3728ca3280a4e245ed8d4500be4d1c033407b80e201b46d285fb0a5e01e40e38c3d000a00346d48047025501e60368da506c20d9ca028d1d19da36a45ed9291072a351403382e913aa2112038c06d265e369200dd339003501b62be802880d317b411d81d280c7000c2dd8001144e1a5405f905b05e213a45084005800a35ea02cc005010d01460028e18809f00142f9404d800a1a2a024c005036d011e002861c808b0014663403f800a065201cc005198100d60028bb4806300144d0402d800a32aa015c00519f100760028038803303140159025003a030400c82cb0ece003412c802902f603e200ec019265a0104015808f097e0d9c2fd929702b61b24096876080330064996801d06ce1fb200ec2cb003200ac047804102b604b40188b07003a00b40cf4031957e1e3494b402d939e0f9200ec2cb0056023c25f8041160e172407e815b1a06006400e9297203e1b2c21085fb034e0eb400681110235006699685c9008200ac00c802d097e1bd4018824f006a1804681953d02b604bc69b803f133a076201fc5a30bca0a9402782ba806b001401684bf01bd00c601686f5265a080c1a3402d811e00ae0c684bf0bf600a600281c2804f45fc3c38042802b1a54001401380560b8a005c00706320e244fb80132136002c0b290790ba6018469e8123001e0e4a009c00700f616e46aa8029002a004c0138165007e0064173884b001e3ef48209079047e012445288af115622a43ff88171046242c482802d210a0a9c108922125021e1c2c985970c42189c84a803102a601e405d80d3006a308c24c88a1146500d6002884b1f7a0a1c39584f1029a51942ee8ece8063425482085ed001e001c07f80f5020628943b18ecf0dd20f543f180ec805b08fc4548905115e208c45291f50b7237dc0bb946f28ea061c07d9324804f212c2f6800f000e002c04082b3054e16f403d8d3d197208fc45288af115247d44118905004e3ef4846908503f208cc35f8df702ee51bca3a8187245219ac07d80ae804f0c447f58eef016a4452007c0070012212c013800f0101009e00280091096003c4fb82a70b86075c2228a27186a09642ee81ad0c320664931802712d22d7a013c611015219142188344801f00142e1828702e61862004c03b1109001e0168007007607d2003c02d004e00c44fb800b22aa00640b282e721e60084001917f000e00d42e985b720be08fc0df8fe5026a2294454816f0d1e216405e8009001e024404c8093109e447c4e09163058e190c3b1886b13aa044a018c03103ae000a018c04505ce0a9c1c4802d22fe16dc0038021223e18a401a905f0062025c742834102de1d7c0e08e5923be4a8a022c2a7223e08c4016917f0b6e001c01a804d0612452400c80030c52008482f8031012e3a141a082ed02de1f7c347808d0382028a018c03520be217c0a58864804f00b48bf85b7000e00d403080310016013415982b50612049482f8003229208fc45291f5004e3ffc153800320be08fc452911f01d605da018c02d00c245fc0b289f722920acc15a827720be000c7ff823f1302229415382bd23ea291a016c5ed1e26001c2e1884b1ffe00b4659905f1a3200c411f80b5115e447c222883910460a9c0c582cf22a900c6001807b056a27da016c84b1ffe001c131828704fa452487981890092075c13f8002804f05944c082a7057a38c488f8ed301064452010c00d1f12007e002801e8037001406b400b8fb603dc0a8804c8007000c7fe8e4f21e2000c7fe801b018a41740198767228e002c07080628017006c24d84ad22e60b2c8c040038036009c2e48003004245f400594a30e72451a013c00300420682005c02100c243c400d80c520ba45f41fe85b700163c72001c01b018a41740158041004245f41fe8f0f0b6e215445288ab114e47d44858801005a451c13b8a050726518c30190f10b2616542e785cd22b601940019181004e44dc6898f8100621264048911d0dd21f7c02280ff10d2029c3af8298808b344c24c82491aa5009e0018027230100c600191810036031482e802b07fa00848be802d228e09dc1c985951a260a9c24c9153062a0142001c02122fa00b48a38a0521e22154453880104ee518c8ad80650036031482e802b07fa0e4c2c988a523ea01042d980db00060a9c8a98031226e04c41508eb080630c1c24e8cfa8007006c2e480c520ba010488e8097052a4ae415e836b2926057c7588431000500b600d80c520ba00ac020802122fa0ff40169181265a10ac131813521e1)) (q (ReplayFast.packedGroup 5 0x368a00fd15d229245fc7ff802f07c1007600f800d0039007e0038037003203c40e9401d856a01a4001803b0022098c01b801d00f2096495a915d229243cc7ff80530079007601d8011006e04fc00282b100be0ad40348003000e00ec09f80050c9214b40208237054e0134010838904c6007409981371676055c0c08025045e007c955911f20be06cc2bf401d800e04fc00286490ce2074c1a4852d075605041318037003a2e5c37186df0046278401287b8803b457488f90f3064245d42eb807b046221fc02a8866802300340038041002201949ac8bc30bd2008411b94a3054e01ac18d85ad07f204c40568adf259627bc20c91a2802300dc01d8021035a074c008801c803f1b8c36f87b8803b075c1318885000a018c2fd801c802300dc0d680210076075c003804104c6078409b8885000a018c00883ad0d71003e1fc9359006a1942003c00d001e008408e806f000e08dc0078037203e383400f82cd11d5007e131803b0042001c0368279021222140eb80371c1a407c0028063002200fc02292310b06007a007c00d00d200dc00380f10076221400781d7006e001c0788389000600ec442801b046e04141538263051a0c6c61a8b590e72036489e804b04fd003e1d08361072a1232003c00d000d002e11a823723e60a8c91c4007800e01a4010803b001627dc14382790291001e00680690742001c01b800f256900fe0248843007d0026006800880df2dec00f406d8076058a019c03b0ee1006e010803b1e16010c153801a8047416c7fd90ef223600cc78e81c90c52095c2bf8df710be0874742875f032e008a00dd05b21363fec05a911a802f006c00b406b81de005a02dc24d002d0136243801680931a4400b4045857a013201fc2d3002d00e614f8016806b0a7400b4031812a0282016c0770055008e1c780d50ce20eac3ef806b004621bc44d8935018e0b248e282908047212404f817f004500ae016802b171d00b6006810b0091005e040806d002e3034016839512a600c464f8b08806301b4661402d823200b40368031006a3324282805e806b00b4036803100b6005c6068b7b03aa330c0ef83a1190a4a2c034807105d22ecc1478abd071650a41b84031802e303401585a7198900b6022877b002e30340168225006a3e14a128030806b089400b8c0d284a3172016c02d00e500c600b8c0d06c23a8a016c05b008a00b4654807508aa06aa016c017181a00fc018803918ba0d9c7c28035005a19d2022c05b010600ac02287dd00dd020e0158cad0fbe016c037c017181a5014997806906c201bc0d78ba9043a0a0c4a884f1190632940a18c8080b7016c64b8aff0a0a) (q (ReplayFast.packedGroup 4 0x45bd8028800300dc0088069000201e402c8005001a076a002c037046e0004080807900a200440eb8071000e010403e82a323b90006008806903ae01c411b80210076001c020803700020064165942f0e06407c0e984bf001e00cc059800d00be000c325802f000a1e2c31f4005813a010c82a801322950006008806903ae01c414780210076098c004800d000a017c00180270a5a1a3c000800b04f205241c8878722ba3ffc82f90f300a607242629469031e060c07a803102dd002e00380110012003403481d700be00140018027002a3dc401b82b100e201040e98a8b03b604c4011805a80030024006800500d2075c008800300be009c00a800103da14b4010803b01d2002c13c814907221e1c82f8bb722c5002e006801100d2075c0388237000e074c0ed800b00820fe401c800e8023003400e807f054e0ad400382372946008401d823b0022098c01b813f00060014158805f003e0b2c94b80630d761104017802503a2005a017d13d0dfe13348a14025827e098c0128ffb00ce4562012c0050ce20eac325864904c600dc39c89e10346008c3dc85d50efe173c02b401f856a0044003801d00fe00ec09f805f000a00dc1588003054e08dca51802104c62a2c0318441003e1e14011932f002d008e01b81a3000a01744749287265e) (ReplayFast.packedGroup 2 0x340028001265a00dc0238007213600ec7fd806903ae000c015802d00c2006c0ae830d228a059489a4005806e00040238005001a00240eb8003000e009c037805e8013001400680370002011c01d82a7056a000c034800722fe3fec88d86290e1a1dec95a4007800200dc0274005806e000402380088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32061 : (runProg 6 (evenMask 217) (s32061,get4 s32061 0) p32061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z6807,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),Z4660,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 Z1836 44),Z5189,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2671,Z5852,Z2671,Z2671⟩⟩,⟨⟨Z173,Z3564,Z7066,Z173⟩,⟨Z1005,Z4837,Z1005,Z1005⟩,⟨Z2112,Z5437,Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6095,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,Z3810,Z7341,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z4956 u76 76) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2260 44),(R Z5568 u90 90),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3013 u90 90),(R Z6376 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u44 Z569 44),Z4164,(R Z7566 u88 88),(R u44 Z569 44)⟩,⟨(R Z1494 u95 95),(R Z5043 u76 76),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2478,(R Z5761 u100 100),Z2478,Z2478⟩,⟨Z3188,Z6631,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z6853,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4734 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),Z5240,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,Z5890,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3613,Z7096,(R u65 Z225 65)⟩,⟨(R u86 Z1057 86),(R (R Z4869 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u34 Z2141 34),(R Z5471 u100 100),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2884,Z6140,Z2884,Z2884⟩⟩,⟨⟨Z406,Z3854,Z7411,Z406⟩,⟨(R Z1314 u18 18),(R (R Z4978 u76 76) u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,(R (R Z5621 u38 38) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4357,Z7715,(R u79 Z646 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5066,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2528 113),(R Z5783 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3216,Z6696,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3451,(R Z6887 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z937,(R Z4758 u100 100),Z937,Z937⟩,⟨Z2030,(R (R Z5278 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z5995,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3668,Z7148,Z275⟩,⟨Z1135,Z4901,Z1135,Z1135⟩,⟨(R (R Z2183 u98 98) u108 108),Z5503,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u49 Z2926 49),Z6260,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z459,Z3884,(R Z7505 u88 88),Z459⟩,⟨(R Z1389 u95 95),(R Z4997 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,(R Z5668 u100 100),Z2364,Z2364⟩,⟨Z3106,Z6487,Z3106,Z3106⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R Z5112 u90 90),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u113 Z2569 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3244 63),Z6739,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,Z6969,(R u65 Z128 65)⟩,⟨(R Z969 u81 81),Z4800,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5307,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u86 Z2792 86),(R Z6047 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3758,(R Z7307 u88 88),(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R Z4919 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2244 44),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2977,Z6316,Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4084 u76 76) u100 100),(R Z7544 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1425 96),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2396 u102 102),Z5698,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3136 63),Z6587,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z716,(R Z4581 u100 100),Z716,Z716⟩,⟨(R Z1814 u100 100),(R (R Z5159 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),Z5819,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3267 63),(R Z6779 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z6818,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z5208 u90 90),Z1886,Z1886⟩,⟨Z2680,Z5859,Z2680,Z2680⟩⟩,⟨⟨(R Z190 u100 100),Z3574,Z7080,(R Z190 u100 100)⟩,⟨(R u82 Z1012 82),Z4845,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2121,Z5442,Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6108,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z380,Z3817,Z7379,Z380⟩,⟨Z1291,(R Z4962 u76 76),Z1291,Z1291⟩,⟨(R u44 Z2264 44),(R Z5581 u90 90),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3017 u90 90),(R Z6388 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z579,Z4184,Z7586,Z579⟩,⟨Z1500,(R Z5047 u76 76),Z1500,Z1500⟩,⟨(R Z2503 u108 108),(R Z5766 u100 100),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3196,Z6644,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3394,Z6861,Z35⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4741 u76 76) u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1980,(R (R Z5249 u38 38) u102 102),Z1980,Z1980⟩,⟨(R u49 Z2707 49),Z5956,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,Z7107,(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z4874 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2148 44),(R (R Z5477 u38 38) u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2896,Z6148,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z423 1),Z3868,Z7470,(R u1 Z423 1)⟩,⟨Z1350,(R Z4983 u76 76),Z1350,Z1350⟩,⟨Z2344,Z5628,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6443,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4381 u90 90) u100 100),Z7730,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5089,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5788 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3222,Z6708,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z6899,(R u1 Z91 1)⟩,⟨Z943,Z4763,Z943,Z943⟩,⟨Z2038,(R (R Z5282 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2755,Z6007,Z2755,Z2755⟩⟩,⟨⟨(R u86 Z285 86),Z3697,Z7157,(R u86 Z285 86)⟩,⟨Z1154,(R Z4906 u76 76),Z1154,Z1154⟩,⟨(R (R Z2188 u98 98) u108 108),Z5508,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u113 Z2940 113),Z6279,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z475,(R Z4012 u100 100),(R Z7511 u88 88),Z475⟩,⟨Z1394,(R Z5001 u76 76),Z1394,Z1394⟩,⟨Z2371,(R (R Z5675 u38 38) u102 102),Z2371,Z2371⟩,⟨Z3115,Z6503,Z3115,Z3115⟩⟩,⟨⟨Z694,Z4468,Z694,Z694⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5128 u100 100),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5805 u38 38) u102 102),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3250 127),Z6746,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6990,Z141⟩,⟨Z977,Z4811,Z977,Z977⟩,⟨(R (R Z2082 u100 100) u102 102),Z5312,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2806,Z6059,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R Z7313 u88 88),(R u79 Z341 79)⟩,⟨Z1236,(R Z4925 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2248 44),(R (R Z5547 u90 90) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2986,Z6340,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z517 15),(R Z4096 u76 76),(R Z7549 u88 88),(R u15 Z517 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5027 u38 38) u76 76) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),Z5704,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3152 127),Z6595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,(R (R Z4596 u38 38) u102 102),Z721,Z721⟩,⟨(R u44 (R u34 Z1820 34) 44),(R (R Z5163 u38 38) u102 102),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u113 Z2636 113),Z5833,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3291 127),Z6791,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3353,Z6826,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z755 79),Z4704,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5225 u90 90) u100 100),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2688,Z5865,Z2688,Z2688⟩⟩,⟨⟨Z194,Z3587,(R Z7084 u88 88),Z194⟩,⟨Z1038,(R (R (R Z4859 u38 38) u100 100) u102 102),Z1038,Z1038⟩,⟨Z2131,Z5449,Z2131,Z2131⟩,⟨Z2863,Z6119,Z2863,Z2863⟩⟩,⟨⟨Z392,Z3828,Z7396,Z392⟩,⟨Z1298,(R (R Z4967 u76 76) u90 90),Z1298,Z1298⟩,⟨Z2300,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z6396 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4224,Z7628,(R u44 Z585 44)⟩,⟨Z1519,(R Z5052 u76 76),Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5770 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,Z6663,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z6872,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,(R (R (R Z5268 u38 38) u100 100) u102 102),Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z5968,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3642,Z7120,Z247⟩,⟨(R u86 Z1112 86),Z4887,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2152 44),Z5484,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2907 u88 88),Z6160,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7494 u88 88),(R u65 Z440 65)⟩,⟨Z1366,(R Z4988 u76 76),Z1366,Z1366⟩,⟨Z2349,Z5643,Z2349,Z2349⟩,⟨Z3086,Z6448,Z3086,Z3086⟩⟩,⟨⟨Z669,(R Z4408 u90 90),Z7819,Z669⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5097,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2541,(R (R Z5792 u38 38) u102 102),Z2541,Z2541⟩,⟨Z3226,(R Z6717 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,Z6930,(R u1 Z103 1)⟩,⟨Z951,Z4767,Z951,Z951⟩,⟨Z2048,Z5294,Z2048,Z2048⟩,⟨(R (R Z2776 u22 22) u38 38),Z6019,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3726,Z7167,Z300⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4911 u76 76) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2229,(R Z5515 u90 90),Z2229,Z2229⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z483,Z4044,(R Z7519 u88 88),Z483⟩,⟨Z1402,(R (R Z5015 u76 76) u100 100),Z1402,Z1402⟩,⟨Z2378,(R (R Z5679 u38 38) u102 102),Z2378,Z2378⟩,⟨(R Z3121 u108 108),Z6524,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z703,Z4508,Z703,Z703⟩,⟨(R Z1786 u33 33),Z5136,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2597 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3255 127),Z6767,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z158,Z3543,Z7020,Z158⟩,⟨Z987,(R Z4822 u90 90),Z987,Z987⟩,⟨Z2095,(R Z5424 u90 90),Z2095,Z2095⟩,⟨(R u63 Z2815 63),Z6071,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3767,(R Z7318 u88 88),Z349⟩,⟨Z1260,(R Z4931 u76 76),Z1260,Z1260⟩,⟨(R u44 Z2252 44),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z2992,(R Z6352 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),(R Z4116 u76 76),(R Z7554 u88 88),(R u15 Z531 15)⟩,⟨Z1468,(R Z5031 u76 76),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6608,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4608 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 Z1827 44),Z5176,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2656,Z5840,Z2656,Z2656⟩,⟨(R u127 Z3295 127),(R Z6797 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z6836,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z5232 u90 90),Z1913,Z1913⟩,⟨(R Z2696 u100 100),Z5871,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3594,(R Z7091 u88 88),(R u1 Z201 1)⟩,⟨Z1049,(R Z4864 u100 100),Z1049,Z1049⟩,⟨Z2136,Z5453,Z2136,Z2136⟩,⟨Z2875,Z6127,Z2875,Z2875⟩⟩,⟨⟨Z401,Z3832,(R Z7404 u88 88),Z401⟩,⟨Z1307,(R (R Z4972 u76 76) u90 90),Z1307,Z1307⟩,⟨Z2326,(R Z5613 u100 100),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z6403,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4244,Z7670,(R u15 Z622 15)⟩,⟨(R u96 Z1530 96),(R Z5056 u76 76),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5775 u100 100),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3210,Z6672,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z6880,(R u65 Z63 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4753,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2010,(R Z5274 u100 100),Z2010,Z2010⟩,⟨(R u113 Z2733 113),(R Z5975 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3651,Z7127,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),Z4894,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2168,Z5495,Z2168,Z2168⟩,⟨(R Z2911 u88 88),Z6236,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R Z7500 u88 88),(R u65 Z449 65)⟩,⟨Z1375,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1375,Z1375⟩,⟨Z2355,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2355,Z2355⟩,⟨(R u44 Z3091 44),Z6479,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z679,(R Z4432 u100 100),Z7832,Z679⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5102 u90 90),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R (R Z5797 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),Z6729,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R Z6955 u88 88),(R u65 Z117 65)⟩,⟨(R Z964 u81 81),Z4777,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,Z5299,Z2065,Z2065⟩,⟨Z2781,Z6032,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3742,Z7172,(R u15 Z315 15)⟩,⟨Z1192,(R Z4915 u76 76),Z1192,Z1192⟩,⟨(R Z2238 u108 108),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2958 113),Z6300,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z503,(R (R Z4068 u76 76) u90 90),(R Z7536 u88 88),Z503⟩,⟨Z1409,(R (R Z5019 u76 76) u100 100),Z1409,Z1409⟩,⟨Z2387,Z5690,Z2387,Z2387⟩,⟨(R u63 Z3125 63),Z6572,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z710,(R Z4564 u100 100),Z710,Z710⟩,⟨(R Z1791 u33 33),(R Z5155 u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2621 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6775,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3550,(R Z7054 u88 88),Z163⟩,⟨(R u82 Z998 82),Z4831,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2107 u33 33),(R Z5430 u90 90),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z2834 127),Z6087,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z359,Z3793,Z7329,Z359⟩,⟨Z1277,(R Z4936 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2256 44),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3003,(R Z6371 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R Z7562 u88 88),(R u79 Z556 79)⟩,⟨Z1478,(R Z5038 u76 76),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6620,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4620 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1831 34),Z5183,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2667,Z5846,Z2667,Z2667⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6802 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z6815,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4661,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 Z1838 44),Z5190,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2672,Z5853,Z2672,Z2672⟩⟩,⟨⟨Z179,Z3566,Z7067,Z179⟩,⟨Z1006,(R (R Z4840 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2113,Z5438,Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6096,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3811,Z7346,Z372⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2261 44),(R Z5572 u90 90),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3014 u90 90),(R Z6379 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u44 Z574 44),Z4168,Z7577,(R u44 Z574 44)⟩,⟨(R Z1495 u95 95),(R Z5044 u76 76),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2494,(R Z5762 u100 100),Z2494,Z2494⟩,⟨Z3191,Z6639,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z6854,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4737 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5243,Z1923,Z1923⟩,⟨(R u49 Z2701 49),Z5930,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7100,(R u65 Z226 65)⟩,⟨(R u86 Z1058 86),(R (R Z4871 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2144 34),(R Z5472 u100 100),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2886,Z6143,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),Z3860,Z7421,(R u1 Z408 1)⟩,⟨Z1341,(R Z4979 u76 76),Z1341,Z1341⟩,⟨Z2338,(R (R Z5622 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3057 127),Z6428,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4364,Z7716,(R u79 Z647 79)⟩,⟨(R u96 Z1542 96),Z5069,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2530 113),(R Z5784 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,Z6700,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z6890,Z88⟩,⟨Z939,(R (R Z4759 u38 38) u102 102),Z939,Z939⟩,⟨Z2035,(R (R Z5279 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u113 Z2745 113),Z5996,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3680,Z7150,(R u86 Z276 86)⟩,⟨Z1136,Z4902,Z1136,Z1136⟩,⟨(R (R Z2184 u98 98) u108 108),Z5504,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u49 Z2927 49),Z6264,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z460,Z3885,(R Z7506 u88 88),Z460⟩,⟨(R Z1390 u95 95),(R Z4998 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2367,(R Z5670 u100 100),Z2367,Z2367⟩,⟨Z3108,Z6492,Z3108,Z3108⟩⟩,⟨⟨Z690,Z4456,Z690,Z690⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z5117 u100 100),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5802 u38 38) u102 102),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3247 63),Z6742,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,Z6970,(R u65 Z129 65)⟩,⟨Z970,(R (R Z4804 u38 38) u102 102),Z970,Z970⟩,⟨(R (R Z2079 u100 100) u102 102),Z5308,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u86 Z2794 86),(R Z6048 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3759,(R Z7308 u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4920 u76 76),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u44 Z2245 44),(R (R Z5543 u90 90) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2978,Z6320,Z2978,Z2978⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7545 u88 88),(R Z510 u90 90)⟩,⟨(R u96 Z1427 96),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2397,Z5699,Z2397,Z2397⟩,⟨(R u63 Z3139 63),Z6588,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z718,(R Z4584 u100 100),Z718,Z718⟩,⟨(R Z1815 u100 100),(R (R Z5160 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z5824,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3269 63),Z6782,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z6820,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4685,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z5212 u100 100),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2682,Z5862,Z2682,Z2682⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3575,Z7081,(R (R Z191 u76 76) u100 100)⟩,⟨Z1016,Z4846,Z1016,Z1016⟩,⟨Z2122,(R Z5444 u100 100),Z2122,Z2122⟩,⟨Z2855,Z6112,Z2855,Z2855⟩⟩,⟨⟨Z383,Z3823,Z7387,Z383⟩,⟨Z1292,(R Z4964 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2266 44),(R Z5583 u90 90),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3018,(R Z6389 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z580 44),Z4188,Z7587,(R u44 Z580 44)⟩,⟨Z1506,(R Z5049 u76 76),Z1506,Z1506⟩,⟨(R Z2505 u108 108),(R Z5767 u100 100),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3197,Z6647,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6866,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1983,Z5251,Z1983,Z1983⟩,⟨(R u49 Z2713 49),Z5959,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,Z7116,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z4875 u38 38) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2149 44),(R (R Z5478 u38 38) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2897,Z6155,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z426 1),Z3873,Z7488,(R u1 Z426 1)⟩,⟨Z1356,(R Z4984 u76 76),Z1356,Z1356⟩,⟨Z2345,Z5630,Z2345,Z2345⟩,⟨Z3071,Z6444,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4388 u38 38) u90 90) u102 102),Z7732,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z5789 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3223,Z6712,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,Z6900,(R u1 Z92 1)⟩,⟨Z948,Z4764,Z948,Z948⟩,⟨Z2039,(R (R Z5283 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2764,Z6008,Z2764,Z2764⟩⟩,⟨⟨(R u86 Z287 86),Z3699,Z7159,(R u86 Z287 86)⟩,⟨Z1168,(R (R Z4907 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2189,(R (R Z5511 u90 90) u100 100),Z2189,Z2189⟩,⟨(R u113 Z2943 113),Z6280,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z478,(R (R Z4016 u38 38) u102 102),(R Z7513 u88 88),Z478⟩,⟨Z1396,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z1396,Z1396⟩,⟨(R Z2374 u38 38),(R (R Z5676 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3118 u108 108),Z6504,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z695,(R (R Z4480 u38 38) u102 102),Z695,Z695⟩,⟨Z1765,(R (R Z5129 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2594,(R (R Z5806 u38 38) u102 102),Z2594,Z2594⟩,⟨(R u127 Z3251 127),Z6747,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z146,Z3539,Z6991,Z146⟩,⟨Z978,(R Z4813 u90 90),Z978,Z978⟩,⟨Z2083,(R Z5418 u90 90),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6060,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R Z7314 u88 88),(R u79 Z343 79)⟩,⟨Z1241,(R (R Z4927 u76 76) u100 100),Z1241,Z1241⟩,⟨(R u44 Z2249 44),(R (R Z5548 u90 90) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2989,Z6344,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z518 15),(R Z4100 u76 76),(R Z7550 u88 88),(R u15 Z518 15)⟩,⟨Z1447,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1447,Z1447⟩,⟨Z2401,Z5705,Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,(R (R Z4597 u38 38) u102 102),Z722,Z722⟩,⟨(R u34 Z1821 34),(R (R Z5164 u38 38) u102 102),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2645,Z5834,Z2645,Z2645⟩,⟨(R u127 Z3292 127),(R Z6793 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z6827,(R u65 Z19 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4708,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1897 u33 33),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2691,Z5867,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R Z7086 u88 88),(R u1 Z195 1)⟩,⟨(R Z1044 u22 22),(R Z4860 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2133,Z5450,Z2133,Z2133⟩,⟨Z2870,Z6120,Z2870,Z2870⟩⟩,⟨⟨Z394,Z3829,Z7397,Z394⟩,⟨Z1300,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1300,Z1300⟩,⟨Z2313,(R Z5610 u100 100),Z2313,Z2313⟩,⟨(R u63 Z3031 63),(R Z6397 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z586,Z4232,Z7631,Z586⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5053 u76 76),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2514 49),(R Z5772 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,Z6664,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3413,Z6873,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2006,(R Z5270 u100 100),Z2006,Z2006⟩,⟨(R u113 Z2727 113),Z5971,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3644,Z7121,Z249⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4888,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u34 Z2153 34),Z5486,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2908 u88 88),Z6163,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R Z7497 u88 88),(R u65 Z441 65)⟩,⟨Z1369,(R Z4989 u76 76),Z1369,Z1369⟩,⟨Z2351,Z5649,Z2351,Z2351⟩,⟨(R u44 Z3087 44),Z6459,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z671,(R Z4412 u90 90),Z7820,Z671⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5098,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2542 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3227,Z6720,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R Z6946 u88 88),(R u1 Z104 1)⟩,⟨Z952,(R Z4770 u90 90),Z952,Z952⟩,⟨Z2049,Z5295,Z2049,Z2049⟩,⟨(R (R Z2777 u22 22) u38 38),Z6020,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,Z7168,(R u15 Z305 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2230,(R Z5517 u90 90),Z2230,Z2230⟩,⟨(R u113 Z2953 113),(R Z6293 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,(R Z4052 u76 76),(R Z7520 u88 88),Z484⟩,⟨Z1403,(R (R Z5016 u76 76) u100 100),Z1403,Z1403⟩,⟨Z2380,Z5683,Z2380,Z2380⟩,⟨(R Z3122 u108 108),Z6528,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z704,Z4512,Z704,Z704⟩,⟨(R Z1787 u33 33),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2598 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3257 127),Z6768,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z159,Z3545,Z7032,Z159⟩,⟨Z988,(R Z4823 u90 90),Z988,Z988⟩,⟨Z2096,(R Z5425 u90 90),Z2096,Z2096⟩,⟨(R u63 Z2821 63),Z6072,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z353,Z3769,(R Z7319 u88 88),Z353⟩,⟨Z1261,(R Z4933 u76 76),Z1261,Z1261⟩,⟨(R u44 Z2253 44),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2994,(R Z6359 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),(R Z4120 u76 76),(R Z7555 u88 88),(R u79 Z550 79)⟩,⟨Z1469,(R Z5032 u76 76),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6615,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4612 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5177,Z1828,Z1828⟩,⟨Z2664,Z5841,Z2664,Z2664⟩,⟨(R u127 Z3296 127),(R Z6798 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z6837,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4728,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R Z5234 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u100 100),Z5872,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3595,(R Z7092 u88 88),(R u1 Z211 1)⟩,⟨(R u86 Z1051 86),(R Z4866 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨Z2878,Z6135,Z2878,Z2878⟩⟩,⟨⟨(R Z403 u88 88),Z3842,(R Z7408 u88 88),(R Z403 u88 88)⟩,⟨(R Z1310 u18 18),(R (R Z4973 u76 76) u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2327,(R Z5615 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6415,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4248,Z7672,(R u15 Z632 15)⟩,⟨(R u86 Z1535 86),(R Z5059 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),(R Z5777 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,Z6691,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3432,Z6881,(R u82 (R u65 Z64 65) 82)⟩,⟨Z917,(R Z4754 u90 90),Z917,Z917⟩,⟨Z2027,(R Z5275 u100 100),Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z5983,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3661,Z7142,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4897,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2169,Z5497,Z2169,Z2169⟩,⟨Z2912,Z6244,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7501 u88 88),(R u65 Z450 65)⟩,⟨Z1376,(R Z4994 u76 76),Z1376,Z1376⟩,⟨Z2358,(R Z5665 u100 100),Z2358,Z2358⟩,⟨Z3093,Z6480,Z3093,Z3093⟩⟩,⟨⟨Z682,(R (R Z4436 u38 38) u102 102),Z7839,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5105 u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z5798 u38 38) u102 102),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3239 63),Z6732,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z6956 u88 88),(R u65 Z118 65)⟩,⟨(R Z965 u81 81),Z4780,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2066,Z5300,Z2066,Z2066⟩,⟨(R u86 Z2783 86),Z6039,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,(R Z7293 u88 88),(R u15 Z318 15)⟩,⟨Z1201,(R Z4916 u76 76),Z1201,Z1201⟩,⟨(R Z2240 u108 108),(R Z5525 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2961,Z6304,Z2961,Z2961⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4072 u76 76),(R Z7537 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1410,(R (R Z5020 u76 76) u100 100),Z1410,Z1410⟩,⟨Z2390,Z5691,Z2390,Z2390⟩,⟨(R u63 Z3126 63),Z6575,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z712,(R Z4565 u100 100),Z712,Z712⟩,⟨Z1808,(R Z5156 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3264,Z6776,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z164,Z3551,Z7057,Z164⟩,⟨(R u82 Z999 82),Z4833,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2108 u33 33),Z5431,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2837 127),Z6088,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3794,Z7331,Z364⟩,⟨Z1280,(R (R Z4952 u76 76) u90 90),Z1280,Z1280⟩,⟨(R u44 Z2257 44),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3005,(R Z6372 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),Z4144,(R Z7563 u88 88),(R u79 Z557 79)⟩,⟨Z1479,(R Z5039 u76 76),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6623,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),Z4636,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5186,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2668,Z5847,Z2668,Z2668⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6803 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z6816,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4668,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5191,Z1871,Z1871⟩,⟨Z2673,Z5857,Z2673,Z2673⟩⟩,⟨⟨(R Z188 u76 76),Z3569,(R Z7068 u88 88),(R Z188 u76 76)⟩,⟨(R u82 Z1010 82),Z4842,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2115,Z5439,Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6100,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z377,Z3813,Z7350,Z377⟩,⟨(R Z1287 u81 81),(R Z4959 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2262 44),(R Z5573 u90 90),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3015 u90 90),(R Z6380 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z576,Z4172,Z7581,Z576⟩,⟨(R Z1496 u95 95),(R Z5045 u76 76),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2495,(R Z5763 u100 100),Z2495,Z2495⟩,⟨Z3194,Z6640,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,Z6855,(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4738 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1977,Z5244,Z1977,Z1977⟩,⟨(R u49 Z2705 49),Z5942,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z7105,(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R (R Z4872 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u34 Z2145 34),(R (R Z5474 u38 38) u102 102),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2888,Z6144,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7422,(R u1 Z414 1)⟩,⟨Z1343,(R (R Z4981 u76 76) u100 100),Z1343,Z1343⟩,⟨Z2342,(R (R Z5623 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z6436,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4372 u90 90),Z7717,(R u79 Z648 79)⟩,⟨(R u86 Z1546 86),Z5070,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z5785 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,Z6703,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,Z6894,(R u1 Z89 1)⟩,⟨Z940,Z4760,Z940,Z940⟩,⟨Z2036,(R (R Z5280 u38 38) u102 102),Z2036,Z2036⟩,⟨Z2750,Z5999,Z2750,Z2750⟩⟩,⟨⟨(R u86 Z281 86),Z3684,Z7151,(R u86 Z281 86)⟩,⟨Z1142,Z4903,Z1142,Z1142⟩,⟨(R (R Z2186 u98 98) u108 108),Z5505,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u49 Z2929 49),Z6268,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z471,Z3886,(R Z7509 u88 88),Z471⟩,⟨(R Z1392 u95 95),(R Z4999 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2369 u38 38),(R Z5671 u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3110,Z6499,Z3110,Z3110⟩⟩,⟨⟨Z691,Z4460,Z691,Z691⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5118 u38 38) u102 102),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2572 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z6744,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,Z6981,(R u65 Z130 65)⟩,⟨Z975,Z4809,Z975,Z975⟩,⟨(R Z2080 u102 102),Z5310,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u86 Z2797 86),Z6052,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3760,(R Z7309 u88 88),(R u79 Z335 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4923 u76 76) u90 90),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u44 Z2246 44),(R (R Z5544 u90 90) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2981,Z6328,Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7546 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1429,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1429,Z1429⟩,⟨(R Z2398 u102 102),Z5700,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3140 63),Z6591,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,(R (R Z4592 u38 38) u102 102),Z719,Z719⟩,⟨Z1817,(R (R Z5161 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z5826,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3270 63),Z6784,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z6821,(R u1 Z10 1)⟩,⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z5213 u38 38) u102 102),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2684,Z5863,Z2684,Z2684⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3578,(R Z7082 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),Z4847,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,(R (R Z5445 u38 38) u102 102),Z2125,Z2125⟩,⟨Z2859,(R Z6115 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z386,Z3826,Z7392,Z386⟩,⟨Z1294,(R Z4965 u76 76),Z1294,Z1294⟩,⟨(R u44 Z2268 44),(R (R Z5589 u38 38) u102 102),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u63 Z3019 63),(R Z6391 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4200 u90 90),Z7604,(R u44 Z581 44)⟩,⟨Z1507,(R Z5050 u76 76),Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R Z5768 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6652,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,Z6867,(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4744 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2001,Z5254,Z2001,Z2001⟩,⟨(R u49 Z2717 49),Z5960,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,Z7117,(R u65 Z239 65)⟩,⟨(R u86 Z1110 86),Z4880,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R (R Z5479 u38 38) u102 102),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z2899,Z6156,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7489 u88 88),(R u65 Z434 65)⟩,⟨Z1362,(R Z4985 u76 76),Z1362,Z1362⟩,⟨Z2347,Z5634,Z2347,Z2347⟩,⟨Z3082,Z6445,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),(R Z4392 u90 90),Z7779,(R u79 Z659 79)⟩,⟨(R u96 Z1644 96),(R (R Z5093 u38 38) u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2537 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z6713,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R Z6918 u88 88),(R u1 Z100 1)⟩,⟨Z949,Z4765,Z949,Z949⟩,⟨Z2040,(R (R Z5284 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2774 u38 38),Z6015,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z290 86),Z3703,Z7161,(R u86 Z290 86)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4908 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u44 Z2191 44),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2946 113),Z6283,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z481,Z4024,(R Z7515 u88 88),Z481⟩,⟨Z1397,(R (R Z5013 u76 76) u100 100),Z1397,Z1397⟩,⟨Z2375,(R (R Z5677 u38 38) u102 102),Z2375,Z2375⟩,⟨Z3119,Z6512,Z3119,Z3119⟩⟩,⟨⟨Z697,Z4488,Z697,Z697⟩,⟨Z1770,Z5134,Z1770,Z1770⟩,⟨(R u49 Z2595 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3253 127),Z6764,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z147,Z3540,Z7006,Z147⟩,⟨Z979,(R (R Z4816 u90 90) u100 100),Z979,Z979⟩,⟨Z2084,(R (R Z5421 u90 90) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6067,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R Z7316 u88 88),(R u79 Z344 79)⟩,⟨Z1242,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1242,Z1242⟩,⟨(R u44 Z2250 44),(R (R Z5550 u90 90) u100 100),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2990,Z6348,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z519 15),(R Z4104 u76 76),(R Z7551 u88 88),(R u15 Z519 15)⟩,⟨Z1452,(R Z5029 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5706,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,(R (R Z4600 u38 38) u102 102),Z723,Z723⟩,⟨(R u34 Z1822 34),Z5173,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2647,Z5837,Z2647,Z2647⟩,⟨(R u127 Z3293 127),(R Z6794 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6830,(R u65 Z20 65)⟩,⟨Z758,Z4716,Z758,Z758⟩,⟨Z1911,(R Z5228 u90 90),Z1911,Z1911⟩,⟨(R Z2694 u100 100),Z5869,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3591,(R Z7087 u88 88),(R u1 Z199 1)⟩,⟨(R Z1046 u22 22),(R Z4861 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2134,Z5451,Z2134,Z2134⟩,⟨Z2871,Z6123,Z2871,Z2871⟩⟩,⟨⟨Z397,Z3830,(R Z7398 u88 88),Z397⟩,⟨Z1301,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1301,Z1301⟩,⟨Z2317,(R Z5611 u100 100),Z2317,Z2317⟩,⟨(R u63 Z3036 63),(R Z6399 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,Z4236,Z7632,Z618⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5054 u76 76),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u49 Z2515 49),(R Z5773 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,Z6667,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3415,Z6878,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4749 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2007,(R Z5271 u100 100),Z2007,Z2007⟩,⟨(R u113 Z2731 113),Z5972,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3645,Z7125,(R Z268 u22 22)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4890,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u34 Z2154 34),Z5488,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2909 u88 88),Z6164,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7498 u88 88),(R u65 Z446 65)⟩,⟨Z1370,(R Z4990 u76 76),Z1370,Z1370⟩,⟨Z2352,Z5650,Z2352,Z2352⟩,⟨(R u44 Z3088 44),Z6460,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z676,(R Z4420 u90 90),Z7829,Z676⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5099,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2543 49),(R (R Z5794 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),Z6722,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z6948 u88 88),(R u65 Z115 65)⟩,⟨Z960,(R Z4774 u100 100),Z960,Z960⟩,⟨Z2050,Z5296,Z2050,Z2050⟩,⟨(R (R Z2778 u22 22) u38 38),Z6023,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3732,Z7169,(R u15 Z308 15)⟩,⟨Z1188,(R Z4913 u76 76),Z1188,Z1188⟩,⟨(R Z2236 u108 108),(R Z5518 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6295 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z485,(R Z4064 u76 76),(R Z7521 u88 88),Z485⟩,⟨Z1404,(R (R Z5017 u76 76) u100 100),Z1404,Z1404⟩,⟨Z2381,Z5685,Z2381,Z2381⟩,⟨(R Z3123 u108 108),Z6532,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z706,(R (R (R Z4556 u38 38) u100 100) u102 102),Z706,Z706⟩,⟨(R Z1788 u33 33),(R Z5149 u100 100),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2609 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3258 127),Z6771,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z160,Z3546,Z7033,Z160⟩,⟨Z989,(R Z4825 u90 90),Z989,Z989⟩,⟨(R Z2104 u33 33),(R Z5427 u90 90),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2824 63),Z6079,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3773,Z7320,Z354⟩,⟨Z1273,(R Z4934 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2254 44),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2997,(R Z6360 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4124,(R Z7556 u88 88),(R u79 Z551 79)⟩,⟨Z1470,(R Z5034 u76 76),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6616,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4613 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 (R u34 Z1829 34) 44),Z5179,(R u44 (R u34 Z1829 34) 44),(R u44 (R u34 Z1829 34) 44)⟩,⟨Z2665,Z5843,Z2665,Z2665⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6799 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z6848,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4732,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5237 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2698 u100 100),Z5874,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3596,(R Z7093 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1052 86),(R Z4867 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2139 44),(R Z5467 u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2881,Z6136,Z2881,Z2881⟩⟩,⟨⟨(R Z404 u88 88),Z3847,(R Z7409 u88 88),(R Z404 u88 88)⟩,⟨Z1311,(R (R Z4975 u76 76) u90 90),Z1311,Z1311⟩,⟨Z2328,(R Z5616 u100 100),Z2328,Z2328⟩,⟨(R u127 Z3050 127),Z6416,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4252,Z7702,(R u15 Z634 15)⟩,⟨Z1536,(R Z5063 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z5779 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,Z6692,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z6882,(R u65 Z66 65)⟩,⟨Z922,Z4755,Z922,Z922⟩,⟨Z2028,(R Z5276 u100 100),Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z5984,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3665,Z7143,(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,Z4899,Z1129,Z1129⟩,⟨Z2172,Z5499,Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z6248,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7503 u88 88),(R u65 Z452 65)⟩,⟨Z1382,(R Z4995 u76 76),Z1382,Z1382⟩,⟨Z2360,(R Z5666 u100 100),Z2360,Z2360⟩,⟨Z3099,Z6483,Z3099,Z3099⟩⟩,⟨⟨Z685,Z4440,Z7852,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z5799 u38 38) u102 102),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3241 63),(R Z6734 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R Z6957 u88 88),(R u65 Z126 65)⟩,⟨(R Z966 u81 81),Z4781,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2076,Z5303,Z2076,Z2076⟩,⟨(R u86 Z2788 86),Z6040,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,Z7304,(R u15 Z320 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4917 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2241,(R Z5526 u90 90),Z2241,Z2241⟩,⟨Z2965,Z6308,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R Z4076 u76 76),(R Z7538 u88 88),(R Z507 u76 76)⟩,⟨Z1414,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1414,Z1414⟩,⟨Z2393,Z5694,Z2393,Z2393⟩,⟨(R u63 Z3127 63),Z6579,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R Z4568 u100 100),Z714,Z714⟩,⟨(R Z1812 u100 100),(R (R Z5157 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3265 63),Z6777,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z165,Z3553,Z7062,Z165⟩,⟨(R u82 Z1000 82),Z4834,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2109 u33 33),(R (R Z5434 u38 38) u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2840 127),Z6091,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3799,Z7335,Z365⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4953 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2258 44),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3008,(R Z6373 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z562 u76 76),(R Z4152 u100 100),(R Z7564 u88 88),(R Z562 u76 76)⟩,⟨Z1480,(R Z5040 u76 76),Z1480,Z1480⟩,⟨Z2454,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2454,Z2454⟩,⟨Z3182,Z6624,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z5187,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨Z2669,Z5848,Z2669,Z2669⟩,⟨Z3317,(R Z6804 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z6817,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4672,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z5192,Z1885,Z1885⟩,⟨Z2678,Z5858,Z2678,Z2678⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3572,Z7071,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1011 82),Z4844,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2116,Z5441,Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6107,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z378,Z3816,Z7351,Z378⟩,⟨Z1289,(R Z4960 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2263 44),(R Z5577 u90 90),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3016 u90 90),(R Z6387 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u44 Z578 44),Z4176,Z7585,(R u44 Z578 44)⟩,⟨(R Z1497 u95 95),(R Z5046 u76 76),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2502 u108 108),(R Z5764 u100 100),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3195,Z6643,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3393,Z6860,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z788 79),(R Z4739 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R Z5248 u100 100),Z1978,Z1978⟩,⟨(R u49 Z2706 49),Z5955,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z7106,(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z4873 u38 38) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R (R Z5476 u38 38) u102 102),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z2891,Z6147,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7458,(R u1 Z415 1)⟩,⟨Z1349,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1349,Z1349⟩,⟨Z2343,(R (R Z5624 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6440,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4376 u90 90),Z7728,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5088 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5786 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3221,Z6704,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,Z6897,(R u1 Z90 1)⟩,⟨Z941,Z4761,Z941,Z941⟩,⟨Z2037,(R (R Z5281 u38 38) u102 102),Z2037,Z2037⟩,⟨Z2753,Z6003,Z2753,Z2753⟩⟩,⟨⟨Z284,Z3686,Z7154,Z284⟩,⟨Z1153,(R Z4904 u76 76),Z1153,Z1153⟩,⟨(R Z2187 u98 98),Z5506,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2932 49),Z6272,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,(R Z3976 u76 76),(R Z7510 u88 88),Z472⟩,⟨(R Z1393 u95 95),(R Z5000 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2370 u38 38),(R (R Z5672 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3112,Z6500,Z3112,Z3112⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5123,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3249 127),Z6745,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3525,Z6985,Z139⟩,⟨Z976,Z4810,Z976,Z976⟩,⟨(R Z2081 u100 100),Z5311,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2800 u102 102),Z6056,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R Z7311 u88 88),(R u79 Z340 79)⟩,⟨Z1235,(R Z4924 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2247 44),(R (R Z5545 u90 90) u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2984,Z6336,Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z4092 u76 76),(R Z7548 u88 88),Z512⟩,⟨(R u96 Z1438 96),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2399 u102 102),Z5702,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3151 127),Z6592,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,(R (R Z4593 u38 38) u102 102),Z720,Z720⟩,⟨(R u34 Z1819 34),(R (R Z5162 u38 38) u102 102),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2635 113),Z5828,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3272 63),Z6790,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z6822,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z4696,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5223 u90 90),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2686,Z5864,Z2686,Z2686⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3579,(R Z7083 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,Z4848,Z1023,Z1023⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨Z2860,(R Z6116 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z390,Z3827,Z7395,Z390⟩,⟨Z1295,(R (R Z4966 u76 76) u90 90),Z1295,Z1295⟩,⟨Z2295,Z5594,Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z6393 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4208,Z7617,(R u44 Z583 44)⟩,⟨Z1510,(R Z5051 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R Z5769 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,Z6660,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3399,Z6870,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,Z5255,Z2002,Z2002⟩,⟨(R u49 Z2718 49),Z5967,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z244,Z3641,Z7119,Z244⟩,⟨(R u86 Z1111 86),Z4881,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R (R Z5480 u38 38) u102 102),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z2902,Z6159,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7490 u88 88),(R u65 Z437 65)⟩,⟨Z1364,(R Z4987 u76 76),Z1364,Z1364⟩,⟨Z2348,Z5639,Z2348,Z2348⟩,⟨(R u44 Z3085 44),Z6447,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4396 u90 90),Z7795,(R u79 Z660 79)⟩,⟨(R u96 Z1645 96),Z5095,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3225,Z6715,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,Z6929,(R u1 Z102 1)⟩,⟨Z950,Z4766,Z950,Z950⟩,⟨Z2047,Z5292,Z2047,Z2047⟩,⟨(R Z2775 u22 22),Z6016,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3725,Z7162,(R Z295 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4909 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u44 Z2198 44),(R Z5514 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2947 113),Z6288,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z482,Z4036,(R Z7518 u88 88),Z482⟩,⟨Z1398,(R (R Z5014 u76 76) u100 100),Z1398,Z1398⟩,⟨Z2377,(R (R Z5678 u38 38) u102 102),Z2377,Z2377⟩,⟨(R Z3120 u108 108),Z6520,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z702,Z4500,Z702,Z702⟩,⟨Z1783,Z5135,Z1783,Z1783⟩,⟨(R u49 Z2596 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3254 127),(R Z6765 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z152,Z3542,Z7018,Z152⟩,⟨Z980,(R (R (R Z4817 u38 38) u90 90) u102 102),Z980,Z980⟩,⟨Z2089,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2089,Z2089⟩,⟨(R u63 Z2814 63),Z6068,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R Z7317 u88 88),(R u79 Z346 79)⟩,⟨Z1259,(R Z4930 u76 76),Z1259,Z1259⟩,⟨(R u44 Z2251 44),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2991,(R Z6349 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z524 15),(R Z4108 u76 76),(R Z7553 u88 88),(R u15 Z524 15)⟩,⟨Z1455,(R Z5030 u76 76),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5707,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6607,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4604 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1826 44),Z5174,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2652,Z5838,Z2652,Z2652⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6795 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z6832,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z5231 u90 90),Z1912,Z1912⟩,⟨Z2695,Z5870,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z200 1),Z3593,(R Z7088 u88 88),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R Z4862 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z5452,Z2135,Z2135⟩,⟨Z2872,Z6125,Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3831,(R Z7400 u88 88),(R Z400 u88 88)⟩,⟨Z1304,(R (R Z4971 u76 76) u90 90),Z1304,Z1304⟩,⟨Z2319,(R Z5612 u100 100),Z2319,Z2319⟩,⟨(R u63 Z3037 63),(R Z6400 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4240,Z7640,(R u15 Z621 15)⟩,⟨(R u96 Z1529 96),(R Z5055 u76 76),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2518 49),(R Z5774 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,Z6668,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,Z6879,(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z4750 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2009,(R Z5273 u100 100),Z2009,Z2009⟩,⟨(R u113 Z2732 113),(R Z5973 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3647,Z7126,(R Z269 u38 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4892,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u34 Z2156 34),Z5490,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2910 u88 88),Z6168,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7499 u88 88),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z4992 u76 76) u100 100),Z1371,Z1371⟩,⟨Z2354,Z5652,Z2354,Z2354⟩,⟨Z3089,Z6467,Z3089,Z3089⟩⟩,⟨⟨Z677,Z4424,Z7831,Z677⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5100,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z5796 u38 38) u102 102),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3237 63),Z6728,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R Z6952 u88 88),(R u65 Z116 65)⟩,⟨Z961,(R (R Z4775 u38 38) u102 102),Z961,Z961⟩,⟨Z2064,Z5297,Z2064,Z2064⟩,⟨(R (R Z2779 u22 22) u38 38),Z6031,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7171,(R u15 Z309 15)⟩,⟨Z1189,(R Z4914 u76 76),Z1189,Z1189⟩,⟨(R Z2237 u108 108),(R (R Z5522 u90 90) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6296 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z492,(R (R Z4065 u76 76) u90 90),(R Z7532 u88 88),Z492⟩,⟨Z1408,(R (R Z5018 u76 76) u100 100),Z1408,Z1408⟩,⟨Z2386,Z5689,Z2386,Z2386⟩,⟨Z3124,Z6571,Z3124,Z3124⟩⟩,⟨⟨Z708,(R Z4560 u100 100),Z708,Z708⟩,⟨(R Z1789 u33 33),(R Z5153 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2610 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3260 127),Z6773,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z161,Z3547,Z7036,Z161⟩,⟨Z990,(R (R Z4829 u38 38) u102 102),Z990,Z990⟩,⟨(R Z2105 u33 33),(R Z5428 u90 90),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z2826 63),Z6080,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,Z3774,Z7321,Z356⟩,⟨Z1274,(R Z4935 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2255 44),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3002,(R Z6368 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z4136 u90 90),(R Z7561 u88 88),(R u79 Z555 79)⟩,⟨Z1471,(R Z5036 u76 76),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6619,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4616 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1830 34),Z5181,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2666,Z5845,Z2666,Z2666⟩,⟨(R u127 Z3298 127),(R Z6800 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z6849,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4733 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R (R Z5238 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2699 u100 100),Z5882,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3601,(R Z7094 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),(R (R Z4868 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2140 44),(R Z5469 u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2883,Z6139,Z2883,Z2883⟩⟩,⟨⟨(R Z405 u88 88),Z3848,(R Z7410 u88 88),(R Z405 u88 88)⟩,⟨(R Z1313 u18 18),(R (R Z4976 u76 76) u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2329,(R (R Z5620 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3051 127),Z6419,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4316 u90 90),Z7714,(R u79 Z645 79)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R Z5064 u38 38) u102 102),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u113 Z2527 113),(R Z5781 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,Z6695,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3434,Z6883,(R u82 (R u65 Z67 65) 82)⟩,⟨Z924,Z4756,Z924,Z924⟩,⟨Z2029,(R (R Z5277 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z5987,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3666,Z7144,(R (R Z273 u22 22) u38 38)⟩,⟨Z1130,Z4900,Z1130,Z1130⟩,⟨Z2181,Z5500,Z2181,Z2181⟩,⟨(R u49 Z2921 49),Z6252,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3883,(R Z7504 u88 88),Z455⟩,⟨(R Z1388 u95 95),(R Z4996 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2361,(R Z5667 u100 100),Z2361,Z2361⟩,⟨Z3101,Z6484,Z3101,Z3101⟩⟩,⟨⟨Z688,Z4444,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5111 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3242 63),Z6737,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z6958 u88 88),(R u65 Z127 65)⟩,⟨(R Z967 u81 81),(R Z4799 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5304,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2790,Z6044,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z328 79),Z3756,Z7305,(R u79 Z328 79)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4918 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u44 Z2243 44),(R Z5528 u90 90),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2972,Z6315,Z2972,Z2972⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4081 u76 76) u100 100),(R Z7543 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1417 u32 32),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2395 u102 102),Z5696,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3128 63),Z6580,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4576 u100 100),Z715,Z715⟩,⟨(R Z1813 u100 100),(R (R Z5158 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3266 63),Z6778,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z167,Z3563,Z7065,Z167⟩,⟨Z1004,Z4836,Z1004,Z1004⟩,⟨Z2110,Z5436,Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6092,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,Z3800,Z7340,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4954 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2259 44),(R Z5562 u90 90),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3012,(R Z6375 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z567,(R (R Z4156 u38 38) u102 102),(R Z7565 u88 88),Z567⟩,⟨Z1491,(R Z5041 u76 76),Z1491,Z1491⟩,⟨(R u44 Z2465 44),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3185,Z6628,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u34 Z1834 34),Z5188,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2670,Z5849,Z2670,Z2670⟩,⟨Z3318,(R Z6805 u88 88),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32061 ok32061)
