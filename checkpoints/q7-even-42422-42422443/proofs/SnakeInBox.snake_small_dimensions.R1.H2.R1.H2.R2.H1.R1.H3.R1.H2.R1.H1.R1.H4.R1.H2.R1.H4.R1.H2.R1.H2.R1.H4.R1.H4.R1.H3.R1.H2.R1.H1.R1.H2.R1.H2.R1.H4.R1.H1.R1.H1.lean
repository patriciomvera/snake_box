import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 8117450174931155845132) (lf 57349)) (node (lf 100067236438150) (lf 131953073193006) (lf 120958896275516) (lf 100067236438150)) (node (lf 99740291179273090748661770) (lf 864786791067549742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 1004410480452206634) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3260743) (lf 7748515297854340235284) (lf 13624270987)) (node (lf 11289668611578869858322) (lf 131956025983066) (lf 1099005860212703312) (lf 11289668611578869858322)) (node (lf 12396716473473078771784) (lf 1080969471202000960) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111225898279995991999184976) (lf 1099000917242314812) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429659287) (lf 3228021) (lf 120957419880486) (lf 14429659287)) (node (lf 16711622809) (lf 9150566928849641881624) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 8855392031758801862734) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 1099000919389798492) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506840682637) (lf 927848738507571264) (lf 7305757431078695960632) (lf 121506840682637)) (node (lf 614467) (lf 819750793317302312) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 860268902083624972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 8707745983091911983112) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 129751768203276) (lf 1409359877)) (node (lf 32438747488267) (lf 123157785346106) (lf 8560199085085080240196) (lf 32438747488267)) (node (lf 51132458688581) (lf 8265006136212335362102) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1004410480989077554) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3162451) (lf 1044916484390387732) (lf 5301723147)) (node (lf 1466517) (lf 900803493189976088) (lf 1466517) (lf 1466517)) (node (lf 133605092909203) (lf 9298122889031309770816) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1098986074036666436) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 3441021) (lf 7453367404769078444074) (lf 101715094462601)) (node (lf 9224227824150619963546) (lf 7084369465202851627036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 9150548947436481200212) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284712) (lf 8707493781512778776584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572614215221262) (lf 105563317338136) (lf 9002893914660080746552) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 981886979388424232) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 9396019212) (lf 876611) (lf 876611)) (node (lf 2023663) (lf 129751499767816) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 765693305882492948) (lf 11208351879)) (node (lf 12684976269) (lf 119860189937736) (lf 9003002007648207601732) (lf 12684976269)) (node (lf 100344827939109294114947140) (lf 7379562422871689527354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177963) (lf 1004410481391730744) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 3195229) (lf 6789167522324991524902) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7084387477402337886232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 9298122893429356281928) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 14966931530) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107389979) (lf 13087719478) (lf 8707908131370195288106) (lf 6107389979)) (node (lf 12685107357) (lf 8265006121918684200988) (lf 12685107357) (lf 12685107357)) (node (lf 51132995575837) (lf 8855446081551400173658) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315707) (lf 93467615510536) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 109961632350236) (lf 9002956965054864048184) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1080973869248479272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 1004406080929234964) (lf 7449944167) (lf 7449944167)) (node (lf 8657838145) (lf 7453232280287582666764) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 109961364447366) (lf 3350935) (lf 828743700665794580) (lf 109961364447366)) (node (lf 855780147877691534) (lf 123159127523406) (lf 1062960569982255178) (lf 855780147877691534)) (node (lf 1071978770998050958) (lf 8265123232001670463546) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 882810542942093372) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3211625) (lf 103365233573926) (lf 10268876947)) (node (lf 31339772715033) (lf 963853888912982040) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 1117009263874179148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 14765514844) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 107214597963816) (lf 108863597101106) (lf 33537319477261)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 9298167940976811344028) (lf 1004384089891045384) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 14362001448) (lf 8707746011679214305340) (lf 417827)) (node (lf 110514274869385) (lf 981901273039798312) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1062930883168428052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 828739302619283468) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 8707754992490189996044) (lf 90119)) (node (lf 1035927981531652230) (lf 105565330604086) (lf 8560280145480326545468) (lf 1035927981531652230)) (node (lf 120410416439435) (lf 1008901980485681198) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093896) (lf 12819185706) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 8707745989688981749780) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 138553498501216) (lf 129756465823826) (lf 12282388627)) (node (lf 102158438020456222141603906) (lf 7896134310629814681664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 909834883244310596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642887) (lf 3252619) (lf 8707908129171172032550) (lf 14429642887)) (node (lf 33539064487979) (lf 837755296490520604) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 9150548944137946316878) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 1099008066416705644) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8117288054694580748428) (lf 954876383787122766) (lf 103366441533496) (lf 8117288054694580748428)) (node (lf 1663171) (lf 954858784151683112) (lf 1663171) (lf 1663171)) (node (lf 140752589668572) (lf 860288693293219852) (lf 140752589668572) (lf 140752589668572)) (node (lf 974959) (lf 8560181037701221892104) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8707908114877520871436) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 109964048269376) (lf 1044942872669454404) (lf 10994736881380117200906)) (node (lf 51132458688525) (lf 9150485880549023481910) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 97862910869554) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3293523) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 16443220153) (lf 1080947480969150488) (lf 16443220153) (lf 16443220153)) (node (lf 8929188018558074372242) (lf 9298167925027583557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 13289119814) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715631349897) (lf 3359103) (lf 8707746001783609655338) (lf 101715631349897)) (node (lf 68723839311931) (lf 7379535384781250838556) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 9150566961834990714964) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186360) (lf 7231790284410349322248) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564833) (lf 116558433779736) (lf 909828285167910968) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 900825483422728232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 1062926485121916940) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 8707908112678497615880) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 8560054943508725055508) (lf 13356032135)) (node (lf 1941693) (lf 138551887888456) (lf 111063962566726) (lf 1941693)) (node (lf 44535523139655) (lf 7896071256936496496698) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 105015709139000) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3408225) (lf 97867675353126) (lf 14161207443)) (node (lf 135802102669479) (lf 864774696439644184) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 9298140907827865796680) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028083) (lf 1062960569982378058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 1597516) (lf 101167015591986) (lf 14698127515)) (node (lf 16980123837) (lf 900805692481929244) (lf 16980123837) (lf 16980123837)) (node (lf 123709890978005) (lf 9298239996915272777818) (lf 123709890978005) (lf 123709890978005)) (node (lf 9298289549712696230074) (lf 6936777487219280986120) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346521) (lf 123155772080156) (lf 134152767569976) (lf 4362346521)) (node (lf 1646665) (lf 116553870311464) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1004411578487455764) (lf 7449927719) (lf 7449927719)) (node (lf 17249050817) (lf 8707610877302113878028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1812045835) (lf 3506497) (lf 8560117993903508357140) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 129755928952906) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 900825483691229248) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 945860937725395004) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3178861) (lf 882796791798988838) (lf 10537345173)) (node (lf 66524816023593) (lf 1134990677303197720) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164807) (lf 1080981565829988428) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 15570821224) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569869) (lf 113262784528424) (lf 990889780731052082) (lf 51131384569869)) (node (lf 1564847) (lf 8265096193911231774748) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 846751500964691976) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 103363220307976) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 56628540153895) (lf 16643981352) (lf 108864268189756) (lf 56628540153895)) (node (lf 110514207752328) (lf 1135023662652096552) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500754985) (lf 1004400584578973734) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178761) (lf 8707691942095406694412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 8707773006888699510796) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 131953610063926) (lf 9003056046445689634876) (lf 31338833174537)) (node (lf 981897982089117834) (lf 9298140893534214635566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255283307) (lf 1044940128319766570) (lf 8255283307) (lf 8255283307))) (node (node (lf 1207006482449645572) (lf 3490125) (lf 7748542319452104507412) (lf 1207006482449645572)) (node (lf 16308920467) (lf 6715317487938654404632) (lf 127558113624156) (lf 16308920467)) (node (lf 120410953392339) (lf 7896161332227578953792) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525096) (lf 13154115652) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 31337759301653) (lf 3449251) (lf 97867943788586) (lf 31337759301653)) (node (lf 67623924949035) (lf 1008892084880736284) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 9150566958536455831630) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417144) (lf 6936606350433440595976) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615890572) (lf 1117009268907638868) (lf 9002857885863061717048) (lf 8117414157133615890572)) (node (lf 97926681115943860034904130) (lf 100060658843688) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668512) (lf 882810539720867852) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105591) (lf 9127460872) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 747678907372978196) (lf 4764803079)) (node (lf 12550758539) (lf 117660629778496) (lf 8117513256112264724548) (lf 12550758539)) (node (lf 44535388872717) (lf 8043708257722201391158) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 12819251250) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892968591) (lf 3408215) (lf 129752305074196) (lf 13892968591)) (node (lf 1548437) (lf 8855220865286147522584) (lf 1548437) (lf 1548437)) (node (lf 51132995625029) (lf 963880277192048712) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 3473791) (lf 11409162282) (lf 828746454143238280)) (node (lf 1423205656064114716) (lf 8855274910680699322396) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725718605853) (lf 8855419057754612645974) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 131951596797976) (lf 9002920936257845018680) (lf 1564827)) (node (lf 127007486189767) (lf 1008911876090232872) (lf 127007486189767) (lf 127007486189767)) (node (lf 133056612319426) (lf 1004393986301149204) (lf 133056612319426) (lf 133056612319426)) (node (lf 8658067569) (lf 7231790286609372577804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 7453286327881157722132) (lf 40134926082057)) (node (lf 3154468903) (lf 14630469708) (lf 120959567364166) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 900822185156345914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 14966784056) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 3514795) (lf 828753596270444582) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298023787849274884120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319253) (lf 981897974504865868) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 778320) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698111115) (lf 14631329882) (lf 7748479285549995622450) (lf 14698111115)) (node (lf 1548445) (lf 9298059818845317169180) (lf 1548445) (lf 1548445)) (node (lf 121510733455517) (lf 9298276037806919712880) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 8560090965708674318344) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12953329821) (lf 11677319208) (lf 9003056044246666379320) (lf 12953329821)) (node (lf 57729796874311) (lf 131948912148520) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 945860935041040404) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 7305712370893166362636) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2885902347) (lf 3195205) (lf 103364025614356) (lf 2885902347)) (node (lf 7583834153) (lf 136353669906516) (lf 1062964968028782672) (lf 7583834153)) (node (lf 62128917192783) (lf 8855337980866691924032) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211053) (lf 14966816828) (lf 7584211053) (lf 7584211053))) (node (node (lf 954848893111279762) (lf 3342701) (lf 9002893904764476096550) (lf 954848893111279762)) (node (lf 12953526455) (lf 8855364980474223640600) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1117012562409111628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 15838576735) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736230924) (lf 136352529055784) (lf 120958225186866) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 8265105201110486532124) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778319) (lf 1004410478170505224) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 9002857859474782650376) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 56628540137479) (lf 105564793733166) (lf 8707773033276978577468) (lf 56628540137479)) (node (lf 127556839309448) (lf 1117012562409111592) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129453998121) (lf 12819152934) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293449) (lf 846753701128798220) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1062926485121794060) (lf 1204363)) (node (lf 7046897705) (lf 109963645616186) (lf 8560181070686570725444) (lf 7046897705)) (node (lf 44535388921925) (lf 9297996782744185028662) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 1099000916034355242) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3490127) (lf 8707773011286746021908) (lf 10537246859)) (node (lf 1515699) (lf 9297861658262689251352) (lf 134155988795496) (lf 1515699)) (node (lf 120410819158163) (lf 8043744292016778559552) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 1044942872669577284) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 101166478721066) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 7084333436405832597532) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 9150666037728258162766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 7748263089678137262088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221199) (lf 10200875032) (lf 107764488110136) (lf 221199)) (node (lf 97926681115943859833552900) (lf 1135007169977434152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 1004413776973873164) (lf 827427) (lf 827427)) (node (lf 2056439) (lf 115457848393736) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 9002758786880050085908) (lf 9597689991)) (node (lf 1053944579064422538) (lf 136352327729216) (lf 129755526299716) (lf 1053944579064422538)) (node (lf 59929625468997) (lf 8265123229802647207990) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 1062972119552196658) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1812111379) (lf 3391835) (lf 9003001981259928535060) (lf 1812111379)) (node (lf 1499191) (lf 7822239225953552613400) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 7822347338732888768584) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 945866978798223434) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959660571) (lf 13087473688) (lf 120957688315946) (lf 3959660571)) (node (lf 106115557187741) (lf 7600923335263932383260) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057741) (lf 9150593984532266614870) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 8707610875103090622472) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 95667980976156) (lf 1044936275599687736) (lf 1826967)) (node (lf 127007083520135) (lf 109956263641128) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 860285395295158292) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 8559955859918876213260) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 110511187370119) (lf 3178813) (lf 8560090972305744085012) (lf 110511187370119)) (node (lf 61026049777679) (lf 16912449612) (lf 9003002008747719229510) (lf 61026049777679)) (node (lf 131405532717199) (lf 1135009369000869946) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 1062954527768805432) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 3260771) (lf 9002839861568947552294) (lf 10182981044251920580612)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1135020364117164108) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 14093639762) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 16913031292) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 1564735) (lf 981870486714155036) (lf 1564735) (lf 1564735)) (node (lf 139103322218653) (lf 115461539487826) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 7231952413996934955016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15101075617) (lf 13422362664) (lf 882808886426894396) (lf 15101075617)) (node (lf 44535120437257) (lf 981897974504865832) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 14966489108) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 8117369110137863028748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10403029131) (lf 3342661) (lf 9002857866071852417044) (lf 10403029131)) (node (lf 167133284139048) (lf 131955757547606) (lf 16375513168) (lf 167133284139048)) (node (lf 62128917192777) (lf 954868679756578880) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 1062954528037240892) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838921751) (lf 3482023) (lf 1044926379995037734) (lf 5838921751)) (node (lf 136902151184567) (lf 8265105198911463276568) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 1117024657037197388) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 16376389748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 927848737299611694) (lf 8707908135768241799218) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 9298140883638609985564) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827023) (lf 14966390792) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 7748515291257270468616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 116559910174766) (lf 1062952873400860732) (lf 100617059360903)) (node (lf 50032947060747) (lf 1117024657037197352) (lf 50032947060747) (lf 50032947060747)) (node (lf 108807751456828358694338600) (lf 860288695306485802) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 8707709956493916209164) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 8560172032700990390284) (lf 90117)) (node (lf 126456052433063) (lf 136351119769646) (lf 127555966140476) (lf 126456052433063)) (node (lf 99740291233316286277107722) (lf 7822284274044454305838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 1004413778987139114) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476885643) (lf 3293511) (lf 107762072190996) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 138553095848026) (lf 1099008059235991632) (lf 11289920813158002606098)) (node (lf 1728595) (lf 1116998268757835840) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 891820491177246788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 3277173) (lf 127554489745446) (lf 12282159251)) (node (lf 136902151184537) (lf 8855446045267516456984) (lf 136902151184537) (lf 136902151184537)) (node (lf 138003542139091) (lf 8043744299713359953998) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122617) (lf 1062977068226936936) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 7453331383668640809016) (lf 121506572181645)) (node (lf 680003) (lf 837765192095219752) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1004384090159480844) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056863) (lf 9002893888271801679880) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 134149814779916) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 131953878499386) (lf 8707773037675025088580) (lf 10994520702000933650442)) (node (lf 59928551710789) (lf 9150449851752004452406) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 891817741525762098) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 3195219) (lf 1062930883168305172) (lf 3154239495)) (node (lf 2007219) (lf 83567984312344) (lf 2007219) (lf 2007219)) (node (lf 133605361344659) (lf 8265123235300205346880) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954912905) (lf 3473789) (lf 882798990822244394) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 9298122900026426048596) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 6272559592575707807752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319067) (lf 109961363914776) (lf 891813886658396216) (lf 1319067)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 14966423564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 134149546344456) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 7748398204264028389396) (lf 13355835527)) (node (lf 15906349227) (lf 123158724870216) (lf 8707908145663846449220) (lf 15906349227)) (node (lf 100344827939109294114947084) (lf 864793388137316410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484331) (lf 891817741928415288) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403094675) (lf 3244381) (lf 93469628776486) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 837753098675372056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 8265123239698251857992) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 990902975072010314) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537361555) (lf 13087752250) (lf 9003074050948594499626) (lf 10537361555)) (node (lf 16980091067) (lf 8855301932278463594524) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 9150593986731289870426) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 8117333079141820743688) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830105) (lf 10469605404) (lf 120958627840056) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1117002666804314152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 882810540257738772) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 747674509326467084) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13423018121) (lf 3375425) (lf 7748461254658811691028) (lf 13423018121)) (node (lf 1071961176664260774) (lf 131955220676686) (lf 115462277578826) (lf 1071961176664260774)) (node (lf 1071978770998018190) (lf 9298167921729048674362) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 1004410481660166204) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235091) (lf 3228009) (lf 8560136018197622521894) (lf 117108257235091)) (node (lf 66524279136297) (lf 1008889885857775640) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269653250196) (lf 1135023662652096588) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 14764728412) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 107214866432040) (lf 8117459203021131530290) (lf 33537050976269)) (node (lf 1581247) (lf 8043708243428550230044) (lf 1581247) (lf 1581247)) (node (lf 1135030266232520860) (lf 860280996443275272) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368103) (lf 14630469672) (lf 9002893916859104002108) (lf 1368103)) (node (lf 128106595147913) (lf 1008922871206674472) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1062972117538930708) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 101164465455116) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 909804095912099852) (lf 155655)) (node (lf 3825541159) (lf 109963377180726) (lf 8707854098070271393852) (lf 3825541159)) (node (lf 129206509461643) (lf 1080959575597350958) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355549880520) (lf 11409285162) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1155085) (lf 3244363) (lf 9002893894868871446548) (lf 1155085)) (node (lf 16308953267) (lf 136355548954736) (lf 134154512400466) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 8043708263219759530048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 1004413780731969604) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429905047) (lf 3375481) (lf 9003056034351061729318) (lf 14429905047)) (node (lf 67624059232307) (lf 864776894657396764) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139035) (lf 9298122896727891165262) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 5460866824533992112136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939732) (lf 1117005970372755534) (lf 8117414170323392626744) (lf 8117414157133615939732)) (node (lf 1728707) (lf 837769590141796392) (lf 1728707) (lf 1728707)) (node (lf 123709958095008) (lf 1004403881369075724) (lf 123709958095008) (lf 123709958095008)) (node (lf 974943) (lf 111059801817096) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3162411) (lf 6567788569145960087572) (lf 1105927)) (node (lf 12550791339) (lf 12885524544) (lf 1062957271447371844) (lf 12550791339)) (node (lf 59928551710733) (lf 954863182198439990) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 122607492530226) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3342675) (lf 9002956945263654748180) (lf 13892706443)) (node (lf 1515669) (lf 1116976278524985368) (lf 1515669) (lf 1515669)) (node (lf 8929206032956583854226) (lf 9150666030031676768320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 13288333382) (lf 16577880243) (lf 16577880243))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 108863060230186) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 837755297698627612) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 9150593983432754987092) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 666607517010395144) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1826977) (lf 117657945423896) (lf 111063023042616) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 105558217064488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 9003074032256896827400) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 8707628896098669903892) (lf 7305658333200028598407)) (node (lf 1941645) (lf 13825065036) (lf 13288210502) (lf 1941645)) (node (lf 61028331806791) (lf 8265006138411358617658) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211051) (lf 945860937456959544) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161240211) (lf 3440993) (lf 8560090982201348735014) (lf 14161240211)) (node (lf 135801968418983) (lf 8265006119719660945432) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785941) (lf 9298167929425630068808) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641320661) (lf 1062972121162809418) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627475) (lf 13826023502) (lf 8560118010396182773810) (lf 12550627475)) (node (lf 12953559197) (lf 7600959364060951412764) (lf 12953559197) (lf 12953559197)) (node (lf 139103322218715) (lf 9298276025712291807322) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 7231925392399170682888) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 131951865233436) (lf 8707854095871248138296) (lf 6509830169)) (node (lf 44535120453701) (lf 117653516156968) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 909832138022010900) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 9002758782482003574796) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885787659) (lf 3522881) (lf 9002839851673342902292) (lf 2885787659)) (node (lf 4362461225) (lf 119860995244116) (lf 134153975529546) (lf 4362461225)) (node (lf 62127843434573) (lf 7600959383852160712768) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 1004418178241675324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 3244397) (lf 107763280150566) (lf 117108525703317)) (node (lf 66524816023577) (lf 7896134288639582126104) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116066455) (lf 1135024762163740748) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 15570108511) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 116561319460904) (lf 1044932977064804402) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 9150539909450900865052) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 860290892048072712) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 8117414143935113560072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724199943) (lf 16912449576) (lf 8117459208518689669180) (lf 30239724199943)) (node (lf 1044945627757707400) (lf 981902372551442472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 1004410480183771174) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 9002839847275296391180) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 9395896332) (lf 1138823)) (node (lf 57728185999399) (lf 136351656640566) (lf 9003074060844199149628) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 9298167915131978907694) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 1062954526829281322) (lf 7315742795) (lf 7315742795))) (node (node (lf 1207006483456303114) (lf 3408207) (lf 111060607123476) (lf 1207006483456303114)) (node (lf 133602945163411) (lf 6862891440528599253016) (lf 129757136912476) (lf 133602945163411)) (node (lf 133605092925651) (lf 8855392024062220468288) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 14966882372) (lf 1990771) (lf 1990771))) (node (node (lf 18143619751945) (lf 3506553) (lf 8707664936990316838954) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 1116978477548240924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 7231754255613330292744) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 270363) (lf 981902379597906006) (lf 7453367412465659838520) (lf 270363)) (node (lf 97926090784102505085681668) (lf 1008906378532012072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 882782499154460684) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1044909887320621064) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 91269397528596) (lf 2617368583)) (node (lf 15772115115) (lf 119859653066816) (lf 9002956971651933814852) (lf 15772115115)) (node (lf 59929625501773) (lf 8855392018564662329398) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824881924623630630988) (lf 11946156082) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 927837190347636870) (lf 3424599) (lf 134150351650836) (lf 927837190347636870)) (node (lf 2007229) (lf 6863008534118911098904) (lf 2007229) (lf 2007229)) (node (lf 64327672045651) (lf 981894675969966152) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 1062972120894373958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828750302635278472) (lf 3506559) (lf 990885382684540970) (lf 828750302635278472)) (node (lf 1423205656265465884) (lf 9150422815860589019164) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555767885) (lf 9150566962934502342742) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 136349643374616) (lf 945857082321141816) (lf 1826971)) (node (lf 113812943986823) (lf 1080969471201902632) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 860280997248581652) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 7453151215494289850380) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740205143286557491204) (lf 3440955) (lf 801722102901522452) (lf 9740205143286557491204)) (node (lf 3154468879) (lf 15033172044) (lf 127556637229126) (lf 3154468879)) (node (lf 100949364644900102929432590) (lf 9298059835337991585850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960495) (lf 990893079265796152) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190542357) (lf 3539297) (lf 101166210285606) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 900803493458673688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 1008919572671742028) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 1826896) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698373275) (lf 15033983072) (lf 103366038880306) (lf 14698373275)) (node (lf 2072765) (lf 927827290380402716) (lf 2072765) (lf 2072765)) (node (lf 139103053766813) (lf 105015306608690) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 8707664918298619166728) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 15100813469) (lf 12214255656) (lf 9003074058645175894072) (lf 15100813469)) (node (lf 44535120453641) (lf 136347495530536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1004418175557320724) (lf 15638257863) (lf 15638257863)) (node (lf 17248952513) (lf 801717704855011340) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 5033517067) (lf 3227973) (lf 8117414150532183326740) (lf 5033517067)) (node (lf 1369155863667130408) (lf 138552693194836) (lf 14764703824) (lf 1369155863667130408)) (node (lf 53331750395977) (lf 9150485886046581620800) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 990895278490615868) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 3211631) (lf 108862791794726) (lf 1237015)) (node (lf 12416639129) (lf 7896161310237346398232) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 1135026961187029068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 15839518828) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 138551552344104) (lf 127555295051826) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 8855401011470265925660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 891817738707189768) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 7305793433487435923464) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811120685952419553314) (lf 109962840309806) (lf 12617121852) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 1080987063388209192) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 14966636582) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326217) (lf 103363488743436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597587) (lf 3522845) (lf 115458116829196) (lf 1597587)) (node (lf 7046766601) (lf 12482871354) (lf 9002902928456405270596) (lf 7046766601)) (node (lf 51132727140427) (lf 7379562420672666271798) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846266603) (lf 1004403883919212594) (lf 16846266603) (lf 16846266603))) (node (node (lf 10470137994) (lf 3178833) (lf 945837291111841812) (lf 10470137994)) (node (lf 1548467) (lf 783709901133512728) (lf 134156257230956) (lf 1548467)) (node (lf 133604958691475) (lf 8265105220901695832128) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679219) (lf 1062957277017636932) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345598984) (lf 3375485) (lf 8560118005998136262698) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 8264925057125391384604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 9298239990318203011150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 76974940848136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 516123) (lf 95667712540696) (lf 8117450199120411656248) (lf 516123)) (node (lf 116561655931074) (lf 864793387331960872) (lf 116561655931074) (lf 116561655931074)) (node (lf 876647) (lf 945860934504169484) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8707809033486695284744) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 6567806583544469602324) (lf 10134560903)) (node (lf 1548459) (lf 138551351017536) (lf 134153572876356) (lf 1548459)) (node (lf 51132458639373) (lf 9150593966940080570422) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1098983324385181746) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3440987) (lf 8707908119275567382548) (lf 3422724115)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 8265069196502723313736) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 1004418179181199434) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6107144219) (lf 13087506460) (lf 127554758180906) (lf 6107144219)) (node (lf 139101174472891) (lf 7822284264148849655836) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555702301) (lf 9298167937122211463254) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 6936741458422261956616) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 100066027552796) (lf 1062950674377605176) (lf 1564815)) (node (lf 127008023109831) (lf 954873077803057192) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 1004400583371014164) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 8707529812508821061644) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10201669766) (lf 3244349) (lf 8707664924895688933396) (lf 10201669766)) (node (lf 91277957943849737030778894) (lf 116562057658446) (lf 13556645962) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 9298113878533520130106) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 1062950674377728056) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 3309923) (lf 7231970444888118886438) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 8043681219631762702360) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 963886874261880908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982863572) (lf 14966997074) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 33537051025429) (lf 107212853018652) (lf 8707746006181656166450) (lf 33537051025429)) (node (lf 532543) (lf 1008892084881031196) (lf 532543) (lf 532543)) (node (lf 139103053717661) (lf 1564767) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 828737103596027912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453062808) (lf 622632) (lf 7748515319844572790844) (lf 1008911880453062808)) (node (lf 57729259970569) (lf 1008919572671741992) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 990896931314827284) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 6936804511016068513804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 3162439) (lf 7305793440084505690132) (lf 11476770955)) (node (lf 1466419) (lf 136353804124246) (lf 1062970465587003472) (lf 1466419)) (node (lf 101553901350691461298487368) (lf 963875879145537600) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8657969261) (lf 1062952873400983612) (lf 8657969261) (lf 8657969261))) (node (node (lf 10268893331) (lf 3506545) (lf 1062940778772955174) (lf 10268893331)) (node (lf 136901614297241) (lf 8855401009271242670104) (lf 136901614297241) (lf 136901614297241)) (node (lf 67626072694859) (lf 1135039055815114828) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 1062970465587003455) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 954870335063883822) (lf 9003056040948131495986) (lf 88521223348365)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1044940126038065160) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 107761266884616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875364007) (lf 117659421818926) (lf 1098981670956695612) (lf 127005875364007)) (node (lf 50033081278475) (lf 1135043453861691432) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 1004403883382341674) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 7453367388276404027404) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8707745985290935238668) (lf 155653)) (node (lf 126455515504774) (lf 138550143057966) (lf 129754989428796) (lf 126455515504774)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 945860936517435434) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13624369291) (lf 3342663) (lf 8117450179329202356244) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 131956428636256) (lf 120960372670546) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 1135012667535753280) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 1004411581708681284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642899) (lf 3309941) (lf 129753513033766) (lf 14429642899)) (node (lf 1116998273120780440) (lf 9150666008041444212760) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 1099005865245966440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730829) (lf 116561319460940) (lf 846777890384609336) (lf 121508719730829)) (node (lf 1614019) (lf 864786790262095912) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450596896) (lf 860280996711710732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007735) (lf 891787498379329544) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 8560280119092047478796) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 136351925076026) (lf 13153992772) (lf 10994736881380318601250)) (node (lf 42336231399437) (lf 9298023804341949300790) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3227987) (lf 1098959680724140052) (lf 5301723143)) (node (lf 1548473) (lf 954846689523728408) (lf 1548473) (lf 1548473)) (node (lf 8929206034056162730178) (lf 9150566950839874437184) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715631349909) (lf 3506557) (lf 107763548586026) (lf 101715631349909)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 8265123246295321624660) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 6567707497755597504520) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319063) (lf 10201169944) (lf 108863999754296) (lf 1319063)) (node (lf 47834057990151) (lf 1116994970222805032) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 1004423672578670604) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 8707854069482969071624) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 93468420816916) (lf 11208417415)) (node (lf 15906201741) (lf 131954818023496) (lf 9003056050843736145988) (lf 15906201741)) (node (lf 100344827939109294114897932) (lf 7600923351756606799930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980517101) (lf 909832140437930040) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 3318163) (lf 9002776811174164250662) (lf 12013707411)) (node (lf 101717107957927) (lf 9297996766251510611992) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509764628) (lf 8855419050058031251528) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936101522781798484) (lf 1004423676739420234) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361547) (lf 13087801408) (lf 6936804531906789441586) (lf 10537361547)) (node (lf 1581245) (lf 9150449837458353291292) (lf 1581245) (lf 1581245)) (node (lf 68725718491165) (lf 9298167939321234718810) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 8560054936911655288840) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 113260167282716) (lf 127555697705016) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 1135017065582231592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 882786897200971796) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 91268860657676) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3408193) (lf 101165002326036) (lf 1138699)) (node (lf 1071961176664260750) (lf 136353267253326) (lf 120959835799626) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 9298239979323086733370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004413780195098684) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 3309929) (lf 9002857875967457067046) (lf 10537312403)) (node (lf 66524279136281) (lf 1080947480969445400) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104422856248672278) (lf 981902372551442508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 14967079004) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 107215269134376) (lf 111062620389426) (lf 51129237020685)) (node (lf 1564859) (lf 7896161312436369653788) (lf 1564859) (lf 1564859)) (node (lf 1135028616763703452) (lf 860285394489851912) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245805) (lf 846751502105542664) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30239724216359) (lf 15033172008) (lf 891816085681651772) (lf 30239724216359)) (node (lf 128106595131529) (lf 1080980466318344232) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 1099000914557960212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 8117396131735627300876) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 111060070252556) (lf 155659)) (node (lf 2751782921) (lf 12214435894) (lf 9003002003250161090620) (lf 2751782921)) (node (lf 129207314768011) (lf 1116988373153185838) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 14966669354) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 3293515) (lf 108861583835156) (lf 42333143932939)) (node (lf 12550824083) (lf 138554572243056) (lf 8560280157574954451026) (lf 12550824083)) (node (lf 102158438020455122562727954) (lf 9150512907644345892928) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 1004418178778546244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 3408249) (lf 9003074048749571244070) (lf 1253401)) (node (lf 67624059232299) (lf 85767007567900) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 8265123242996786741326) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 6124949611188743929864) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939724) (lf 1080980466318344227) (lf 8560136028093227171896) (lf 8117414157133615939724)) (node (lf 1613893) (lf 864791188308672552) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 860290892316508172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 8707773004689676255240) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 6789149498030877360148) (lf 1006706695)) (node (lf 11745452171) (lf 113262583201856) (lf 1098986069003206724) (lf 11745452171)) (node (lf 51132727140421) (lf 1116992771199696950) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 1004418177570586674) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3391829) (lf 120956211920916) (lf 11745222791)) (node (lf 2007225) (lf 1134990677302902808) (lf 2007225) (lf 2007225)) (node (lf 8929206034056095482002) (lf 9298239982621621616704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 14966898758) (lf 16846315731) (lf 16846315731))) (node (node (lf 720660063086346376) (lf 3408255) (lf 8707755008982864412714) (lf 720660063086346376)) (node (lf 68723839311901) (lf 7822257242551085383708) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605901) (lf 9298167936022699835476) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 81372987424776) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 119856968712216) (lf 8117477220718175928376) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 954868679756480552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 6272559594774731063308) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3277113) (lf 7231925398996240449556) (lf 1122313)) (node (lf 129754989936780) (lf 14227767372) (lf 990900775847329862) (lf 129754989936780)) (node (lf 44535523106831) (lf 8855301948771138011194) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 12819300408) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161436819) (lf 3473761) (lf 6936804525309719674918) (lf 14161436819)) (node (lf 135801968320663) (lf 8855301930079440338968) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 954876376337989708) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114419) (lf 1099000918181838922) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698111123) (lf 14228676692) (lf 7231970451485188653106) (lf 14698111123)) (node (lf 16980123837) (lf 7896107269240841109532) (lf 16980123837) (lf 16980123837)) (node (lf 123709890977949) (lf 9298240000213807661152) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084845) (lf 801715505831755784) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6510092321) (lf 136349911810076) (lf 9003002001051137835064) (lf 6510092321)) (node (lf 57729259987013) (lf 119852807847976) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 909808494965243924) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 93467883945996) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033271307) (lf 3547567) (lf 7231970434992514236436) (lf 5033271307)) (node (lf 7583686697) (lf 123159530176596) (lf 14093533264) (lf 7583686697)) (node (lf 53331750412361) (lf 7896107289032050409536) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 12819333180) (lf 1974385) (lf 1974385))) (node (node (lf 14295441557) (lf 3260781) (lf 8560172046994641551398) (lf 14295441557)) (node (lf 66524279021593) (lf 8043708241229526974488) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108007568553951430) (lf 1008926169741606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 15571083368) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 123151745089571) (lf 1062947375842721842) (lf 85837127663781805736280076)) (node (lf 4362575929) (lf 9298113862040845713436) (lf 4362575929) (lf 4362575929)) (node (lf 778331) (lf 846751503112175624) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 8560136001704948105224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 56628540203047) (lf 100067235512366) (lf 111063291478076) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 1008923970718318632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 1004413778718703654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227913) (lf 7231970430594467725324) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 990868890010124300) (lf 1204359)) (node (lf 57727112241161) (lf 138550679928886) (lf 891820483728162884) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 7084387493895012302902) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 1062972119015325738) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474035109892) (lf 3440975) (lf 8117477200926966628372) (lf 9887797112474035109892)) (node (lf 1089973376620322962) (lf 7084252369413516525592) (lf 134155183489116) (lf 1089973376620322962)) (node (lf 118211795902611) (lf 9150539929242110165056) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986913395) (lf 990899676537126980) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338296188949) (lf 3539321) (lf 6936804527508742930474) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 1134992876326158364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 8855446074954330406990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 7453115184498247565320) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778273) (lf 1008923977362178134) (lf 882806687403638840) (lf 778273)) (node (lf 97926681079912863791333380) (lf 1080963973643681832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1062924286098538504) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 8560036929110215540756) (lf 2617434119)) (node (lf 15771984011) (lf 123158187999296) (lf 120959433146436) (lf 15771984011)) (node (lf 51132727140365) (lf 8043744286519220420662) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314408036) (lf 14966734898) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 3490135) (lf 8560280123490093989908) (lf 1204243)) (node (lf 2007189) (lf 7084369463003828371480) (lf 2007189) (lf 2007189)) (node (lf 51132995624981) (lf 1080973869248512072) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635262088) (lf 3539327) (lf 1044928579018293290) (lf 828750302635262088)) (node (lf 12953559227) (lf 7379562406379015110684) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 747672310303211528) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 138548666662936) (lf 12348686392) (lf 1237135)) (node (lf 127008023060679) (lf 1116998268757737512) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 765693306889125908) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 666609716033650700) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205152082650513412) (lf 3506491) (lf 7748434233061047418900) (lf 9740205152082650513412)) (node (lf 7449468971) (lf 16107044940) (lf 129755660517446) (lf 7449468971)) (node (lf 131405532717255) (lf 1080966172667117626) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 990896933730746424) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 3162467) (lf 8117396146029278461990) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 7600959361861928157208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1080977167783411788) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 122610311200848) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618171440365453450) (lf 16107724912) (lf 8707709977384637136946) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 954848888547278876) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218709) (lf 105015709261880) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 9002812823478508863496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953329817) (lf 12482723880) (lf 7305793462074738245692) (lf 12953329817)) (node (lf 57729259986953) (lf 138546787221544) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 12819005460) (lf 15638257831) (lf 15638257831)) (node (lf 17248821441) (lf 7748434228663000907788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 80396297311661228071944203) (lf 3260741) (lf 8560136008302017871892) (lf 80396297311661228071944203)) (node (lf 167133283991592) (lf 119861129461846) (lf 15570108496) (lf 167133283991592)) (node (lf 62127843418185) (lf 9298059838636526469184) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1004423675799896124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 3285391) (lf 111061815083046) (lf 3691192343)) (node (lf 16711622839) (lf 9150539907251877609496) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1080987063388209228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 16376127604) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 878301994572759086) (lf 129754318340146) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 9150548916650155622428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827035) (lf 12818907144) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 7453367386077380771848) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811084653856798556166) (lf 11677564974) (lf 990895278289190972) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 1117015860944044072) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487820872) (lf 1062972118746890278) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457291) (lf 8117414146134136815628) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 106662426919046) (lf 3359007) (lf 120955675049996) (lf 106662426919046)) (node (lf 57728185999369) (lf 116560715481146) (lf 909834882237677636) (lf 57728185999369)) (node (lf 59928820162635) (lf 864791189114060854) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 1004406082942500914) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3211601) (lf 9932767252) (lf 1171471)) (node (lf 12685041813) (lf 819738698689347608) (lf 9003056064037875679324) (lf 12685041813)) (node (lf 133605361377491) (lf 8855401031261475225664) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 1062957271447494724) (lf 8255332403) (lf 8255332403))) (node (node (lf 84122774184073) (lf 3391869) (lf 7231970447087142141994) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 9297942725255005323292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8117197971152999383048) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778267) (lf 100065759117336) (lf 8560172056890246201400) (lf 778267)) (node (lf 13423386818) (lf 900822184887795752) (lf 13423386818) (lf 13423386818)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 120955406614536) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 7231889370199221420052) (lf 11208302727)) (node (lf 1400973) (lf 13422395464) (lf 8560280149878373056580) (lf 1400973)) (node (lf 59928551661581) (lf 9298239977124063477814) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 860290895269298232) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570207763) (lf 3490139) (lf 9003056024455457079316) (lf 5570207763)) (node (lf 31339772698647) (lf 9150404799263056248856) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 9298086864632337252424) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 13557555274) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959644179) (lf 548904) (lf 129753781469226) (lf 3959644179)) (node (lf 1548475) (lf 7896071240443822080028) (lf 1548475) (lf 1548475)) (node (lf 68725987057693) (lf 9298239994716249522262) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 7231889363602151653384) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 102265050841116) (lf 1098979471933440056) (lf 1826959)) (node (lf 118211393151111) (lf 963880277192015912) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 860288693830090772) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 6789149493632830849036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 109961364447366) (lf 3277117) (lf 6936804515414115024916) (lf 109961364447366)) (node (lf 96218744414351) (lf 117661569302606) (lf 990902974870585418) (lf 96218744414351)) (node (lf 1071978770998051014) (lf 8043744288718243676218) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 1062972119954849848) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046451145187332) (lf 3342691) (lf 7305757421183091310630) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 9150485864056349065240) (lf 35737953558553) (lf 35737953558553)) (node (lf 990909030104334484) (lf 981901273039798348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1044950569250971730) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 107212853313564) (lf 7453376416366379712562) (lf 18143888187405)) (node (lf 516155) (lf 1116978477548535836) (lf 516155) (lf 516155)) (node (lf 1135030266232520916) (lf 860264503768612872) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 101164197019656) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 13825065000) (lf 107764756545596) (lf 319523)) (node (lf 57729796874249) (lf 1080977167783411752) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3211591) (lf 7453367392674450538516) (lf 13624254603)) (node (lf 32439284424723) (lf 138552827412566) (lf 1098999263142838352) (lf 32439284424723)) (node (lf 12396644407632502292552) (lf 981890277923455040) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7584194641) (lf 1062972120223285308) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268893319) (lf 3178869) (lf 1098969576328790054) (lf 10268893319)) (node (lf 12953526425) (lf 9150548914451132366872) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961242) (lf 7896161339924160348238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 1062970465587028060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914654638229) (lf 1135014320159031342) (lf 9003074055346641010738) (lf 103914654638229)) (node (lf 565315) (lf 9298239962830412316700) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 1062954524547579912) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9335178535360133824700) (lf 8117450172732132589576) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005338427527) (lf 119858445107246) (lf 115461338054716) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 7084387489496965791790) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 860290894329774122) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293453) (lf 882782498147827724) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 108861046964236) (lf 286725)) (node (lf 126456052375686) (lf 102266795671606) (lf 134153036005436) (lf 126456052375686)) (node (lf 129207314800843) (lf 9298023799943902789678) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582792) (lf 1004418177033715754) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624500363) (lf 3162443) (lf 8560172037099036901396) (lf 13624500363)) (node (lf 12550856883) (lf 136354475212896) (lf 127557442535506) (lf 12550856883)) (node (lf 50033618214931) (lf 7822347334334842257472) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 909834889686761540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 3342709) (lf 134151559610406) (lf 12282159239)) (node (lf 1531963) (lf 819740897712603164) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 8855401038958056620110) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621024313) (lf 1099008064269221996) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6936696433977169445004) (lf 138551552344140) (lf 7748479288848530505784) (lf 6936696433977169445004)) (node (lf 1630403) (lf 95662612267048) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 1004400582834143244) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007711) (lf 108860778528776) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 8707854071681992327180) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 138550948364346) (lf 990899676335702084) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 8043681236124437119030) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1004413779524010034) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3277139) (lf 115458653700116) (lf 5301985295)) (node (lf 12685090965) (lf 1008889885857480728) (lf 12685090965) (lf 12685090965)) (node (lf 8043744303020015894674) (lf 9298140903429819285568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 3539325) (lf 8560172049193664806954) (lf 101715094446217)) (node (lf 35738222026781) (lf 9297978754052024352796) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 8855419056655101018196) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933496) (lf 6936642379230459625480) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319055) (lf 113259898847256) (lf 8117459206319666413624) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 1135009369000722472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 9003001974662858768392) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8117333085738890510356) (lf 13355901063)) (node (lf 1548429) (lf 136352864600136) (lf 9003074065242245660740) (lf 1548429)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 1004413779926663224) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14161191059) (lf 3375457) (lf 801731998506172454) (lf 14161191059)) (node (lf 101717107859607) (lf 7379562404179991855128) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 9150566955237920948296) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 1062960575552520266) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550643867) (lf 13423370312) (lf 828760193340211250) (lf 12550643867)) (node (lf 12953559197) (lf 9298023790048298139676) (lf 12953559197) (lf 12953559197)) (node (lf 105181121531399715726983244) (lf 9150666044325327929434) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846119099) (lf 8707628889501600137224) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 117658213859356) (lf 129754720993336) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 113254932774952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004410478975811604) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 8560036924712169029644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006739467) (lf 3440961) (lf 8117396136133673811988) (lf 1006739467)) (node (lf 1071961176664227982) (lf 138552290541646) (lf 127556905664586) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 9298276008120105762874) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 103360469008444) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 3342697) (lf 7453367402570055188518) (lf 14295408787)) (node (lf 35737953443865) (lf 1116976278525280280) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104422856248573974) (lf 1008923970718318668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 15570108479) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569877) (lf 113254932480035) (lf 11946033202) (lf 51131384569877)) (node (lf 1564855) (lf 8043735265026314502172) (lf 1564855) (lf 1564855)) (node (lf 1135030266232471708) (lf 860288693024784392) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067245789) (lf 7748479262460251439112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 30239321546759) (lf 16107044904) (lf 7748524327043827548220) (lf 30239321546759)) (node (lf 127556839325892) (lf 1117009263874179112) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500755017) (lf 1004396186532397094) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326211) (lf 8560117989505461846028) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3424537) (lf 8117477196528920117260) (lf 548875)) (node (lf 7046766631) (lf 123157516910646) (lf 8707908141265799938108) (lf 7046766631)) (node (lf 1053962173398212802) (lf 8855392014166615818286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449976939) (lf 1004423674591936554) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3391821) (lf 8707754996888236507156) (lf 1206980094170578948)) (node (lf 16308986035) (lf 702645107438092312) (lf 9003002015344788996178) (lf 16308986035)) (node (lf 102158438020456222074355730) (lf 9298086860234290741312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 13154902084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13745439023113) (lf 3424633) (lf 801734197529428010) (lf 13745439023113)) (node (lf 32439015923739) (lf 954848888546983964) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 8855419053356566134862) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 6789032397843495747592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117414155484147122316) (lf 1080980471888609364) (lf 8707709980683172020280) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 900819985864507432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 1004406080392364044) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 945830694042075144) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 7231871355800711905300) (lf 2617319431)) (node (lf 15772016811) (lf 116561118134336) (lf 115461874925636) (lf 15772016811)) (node (lf 59928820162629) (lf 7896134305132256542774) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 11945893938) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706439) (lf 3359063) (lf 127553281785876) (lf 13892706439)) (node (lf 16443187349) (lf 7084333434206809341976) (lf 16443187349) (lf 16443187349)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1044943978019749958) (lf 16846315699) (lf 16846315699))) (node (node (lf 828750302635278484) (lf 3441023) (lf 111062083518506) (lf 828750302635278484)) (node (lf 1423205656265465914) (lf 8264979100320919928860) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 51133398229021) (lf 8265123247394833252438) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615723) (lf 8117233999950018412552) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 123155503644696) (lf 8707773031077955321912) (lf 1269903)) (node (lf 118211393167559) (lf 963875879145439272) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852209159) (lf 3359035) (lf 7305712375291212873748) (lf 40133852209159)) (node (lf 1433647) (lf 14362001484) (lf 115462009143366) (lf 1433647)) (node (lf 43435743043599) (lf 9150449853951027707962) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 12348809272) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150449835259330035736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 963883575726948428) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1564752) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627467) (lf 14362894422) (lf 7305757427780161077298) (lf 12550627467)) (node (lf 139101174472861) (lf 8265042150715703230492) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766869) (lf 9298276029010826690656) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084797) (lf 97865662087176) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10805813401) (lf 138548935098396) (lf 8707908139066776682552) (lf 10805813401)) (node (lf 40136939708425) (lf 123151745384488) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1004413777510744084) (lf 16040927463) (lf 16040927463)) (node (lf 17249018049) (lf 7231925394598193938444) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2885804043) (lf 3178821) (lf 846758099175309332) (lf 2885804043)) (node (lf 7583834159) (lf 131955623329876) (lf 990907372917112912) (lf 7583834159)) (node (lf 62127843434569) (lf 8043681241621995257920) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 12617244732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295474325) (lf 3309933) (lf 8707745999584586399782) (lf 14295474325)) (node (lf 11511056563710617518104) (lf 8265069170114444247064) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 999917328870719638) (lf 1080983764853276748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 15839256684) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 131954482479144) (lf 115460666966066) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 8043744272225569259548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778327) (lf 882810539452432392) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 8707709954294892953608) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 56628003266567) (lf 102266258800686) (lf 8117477222917199183932) (lf 56628003266567)) (node (lf 127556839325832) (lf 1008926169741606952) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642281) (lf 1004418176765280294) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260681) (lf 7453331359479384997900) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1044912086343876620) (lf 1597575)) (node (lf 3825541129) (lf 105565599039546) (lf 108864805060676) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 8855274924974350483510) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891))) (node (node (lf 1207006483456303108) (lf 3457359) (lf 8560199058696801173524) (lf 1207006483456303108)) (node (lf 12685090995) (lf 702645109854011416) (lf 129757942218856) (lf 12685090995)) (node (lf 133605361361107) (lf 9298113881832055013440) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255348851) (lf 1044942878508122180) (lf 8255348851) (lf 8255348851))) (node (node (lf 31337759285257) (lf 3187075) (lf 828755795293700138) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 6862972507520915324956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 9298167932724164952142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 630578719991365640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221207) (lf 85772107743256) (lf 7748515317645549535288) (lf 221207)) (node (lf 97926681115941660810297348) (lf 1116992771199516712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 909804096918732812) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1098953083654373384) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 8707610881700160389140) (lf 4765048839)) (node (lf 102816082649227) (lf 131954281152576) (lf 127556503011396) (lf 102816082649227)) (node (lf 59928820162573) (lf 8265105215404137693238) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 1044940128856637490) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 3359067) (lf 8707854076080038838292) (lf 1543675923)) (node (lf 1098981675520901268) (lf 819738700165857304) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 64327135158341) (lf 1117002666804346952) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 122609103142986) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946378251) (lf 116561319460899) (lf 115460130095146) (lf 1946378251)) (node (lf 12953559227) (lf 864776895462899740) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 8855446079352376918102) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 91268592222216) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 10469310492) (lf 990893079265935416) (lf 1564823)) (node (lf 118210990497927) (lf 1135012667535654952) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 1004396185324437524) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 81373255860236) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 97866467393556) (lf 79791760605869319544422404)) (node (lf 7449468967) (lf 16643981388) (lf 134153707094086) (lf 7449468967)) (node (lf 113813078204559) (lf 1116994970222952506) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 1044940129259290680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981046451145187346) (lf 3228003) (lf 8707691956389057855526) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 1117005965339246668) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114389) (lf 14094426194) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 16644595832) (lf 107764085456946) (lf 1286173)) (node (lf 16980091037) (lf 963856087936237596) (lf 16980091037) (lf 16980091037)) (node (lf 123709890928797) (lf 105015977697340) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366077) (lf 6936804508817045258248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15100813465) (lf 12885426216) (lf 7453367414664683094076) (lf 15100813465)) (node (lf 57729796874309) (lf 954876376337989672) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9932890132) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 97865930522636) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9597722763) (lf 3293509) (lf 8707709960891962720276) (lf 9597722763)) (node (lf 167133284139054) (lf 123159664394326) (lf 15838576720) (lf 167133284139054)) (node (lf 62128917192781) (lf 927847081589702720) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 1044940129527726140) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838675991) (lf 3457393) (lf 11140726822) (lf 5838675991)) (node (lf 106115288719513) (lf 8043744270026546003992) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1135030259721961548) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 16375513183) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 134152364916786) (lf 121506572230805)) (node (lf 1153027620231151776) (lf 8265123215508996046876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827031) (lf 9127583752) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 882780299124572168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120682653817520134) (lf 113261375242286) (lf 1044938474622943292) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1135030259721961512) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807456308923179341512744) (lf 1004400584847409194) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178765) (lf 8560136003903971360780) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 872488965) (lf 3440927) (lf 127552744914956) (lf 872488965)) (node (lf 1400875) (lf 117660227125306) (lf 111063828348996) (lf 1400875)) (node (lf 44535388921869) (lf 7822284278442500816950) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 882810542271004722) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 3244369) (lf 990873288056635412) (lf 3154239499)) (node (lf 16443220147) (lf 864774695634141208) (lf 9003074085033454960744) (lf 16443220147)) (node (lf 120410953375891) (lf 9150548936441364922432) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 1062972120760156228) (lf 7718199347) (lf 7718199347))) (node (node (lf 101715094462613) (lf 3416479) (lf 103365502009386) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 6863008536317934354460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 8855401042256591503444) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 8559919828922833928200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778263) (lf 102264782405656) (lf 8707746009480191049784) (lf 778263)) (node (lf 14228693186) (lf 102259682132008) (lf 14228693186) (lf 14228693186)) (node (lf 942187) (lf 12818939916) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 127552476479496) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 7453250299084138692628) (lf 13355786375)) (node (lf 1941675) (lf 113263120072776) (lf 8707854102468317904964) (lf 1941675)) (node (lf 59929625468941) (lf 9298276005921082507318) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 882810542673657912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570453523) (lf 3539291) (lf 9003074038853966594068) (lf 5570453523)) (node (lf 30239992635415) (lf 9297978751853001097240) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 8043735289215570313288) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681444) (lf 13556768842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107127827) (lf 1597480) (lf 134151828045866) (lf 6107127827)) (node (lf 12685107357) (lf 8043645193033766928412) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556749) (lf 9298276023513268551766) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315739) (lf 765686708812726280) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 115461069619256) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1008916274136809512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 860290892853379092) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 7231871351402665394188) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13422895238) (lf 3326269) (lf 7231952420594004721684) (lf 13422895238)) (node (lf 131403384971431) (lf 119860592590926) (lf 1044946171204337738) (lf 131403384971431)) (node (lf 999912930287337614) (lf 8265105217603160948794) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 1098983324787834936) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 3178857) (lf 846767994779959334) (lf 86321931657363)) (node (lf 66524816023607) (lf 927825091357147160) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364884) (lf 1008922871206674508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 1062972121699680338) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 107214061027368) (lf 7748524321546269409330) (lf 33537319477269)) (node (lf 516151) (lf 1134992876326453276) (lf 516151) (lf 516151)) (node (lf 1008927827197329564) (lf 860268901815189512) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 8560117987306438590472) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 352291) (lf 14227767336) (lf 8117450201319434911804) (lf 352291)) (node (lf 128106595147973) (lf 1135020364117164072) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1044940126843371540) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 7453313345080875483148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11476787339) (lf 3227975) (lf 882786896194338836) (lf 11476787339)) (node (lf 63225878470707) (lf 123159932829786) (lf 1062977062656868432) (lf 63225878470707)) (node (lf 12396716465226540220488) (lf 1008911876090331200) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584161873) (lf 1098983325056270396) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282175639) (lf 3195253) (lf 115459861659686) (lf 12282175639)) (node (lf 16711688377) (lf 8265123213309972791320) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 8043735292514105196622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393785) (lf 1062972122370768988) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506840682645) (lf 107214866579514) (lf 7231970454783723536440) (lf 121506840682645)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 1098983321566609416) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872510601273245884) (lf 8560172030501967134728) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 127005875298439) (lf 123156980039726) (lf 9002956967253887303740) (lf 127005875298439)) (node (lf 99739700883462732043010058) (lf 9297996778346138517550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 882810541734133802) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 107761535320076) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p34652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f7639e831c8b0b15ac2c253db8baa18229ecd03321c2058c7e253d78cb619642d853d586ce03fc16753d19196243e488890e956b15ac0e385370b012a7655a93d1153e0b7c54e53d185d60b945c64ab585da0b8c1748ab49e5f4f44797816702d23c2a797cf2f02c63c729e9c5d50c094f467938f1102ca3daa9e7c283107621ba947d0b9248212e49474abd86fa00a406c9371072d12a635884a895572af455553cd87160e1427053cb828a02640c353c9a1ca40e40b18fcaa78f1f143228776a3ff15dc37983b509e541e683c91ff0972478a9e2c1d7025d12a606684a8a7870e2431485b0a78316a400b8206a77f15cc0eb87c70b190c7e1b2831e9847068c0d6812a972f00f402d4acf8956129408284f2906721844194abd957a0b9c16e8b96957b2ed41708c2295572af455582db159d4ef606384aaa777005c02d53b981e24ede00a805aa76b00f410353b38aea15dc25253b18bba17643d553af84560c72141c1e105054eb60e7812aa7570e2c06384a898af1cf418f4b5d99062d741938c56a75318540ef9316a74f1f241ba53a5871612a29d1c6430b614e862e280310bf2015c9cfc8e50fe323143f852b58f4a1e8c95a539da1e2009c7e5539b8baa080a9ccc36303aa0d241ba432186ca0c829cbc3650e7a0c82133c36904cd4e561b181d106e14e4e2db85f88447077c0358222a723098c9c7c6670cc616c21c9c37d07254e360ef806b045116463e88590a7130f6c1e7925286f31f541bc500fa01e4e248008423204d4e268079389084240129c5c3db0b6e0e5a9c4c427201f404480784391ff54e1e96b87f6a70b1e643c7872899df33bc67d852319e94e0e08084f0a70310a4212923ea6ff009c9bc537d834606b4096537b83be01cc11453798b760e6243bc8c510ed4dde0d181ad02654dd64628808a6e70bb4361537190f2202e430880aa587177c961536f8baa4cea9b6c3630faa07641ba536b8faa4da60ec8376a6cf0d3c3e48376a6cb1ed41b7477f81321dfc020801ca6c70df421785bb07294d86035931aa63316e498c535f907620029aec3870af215dc1e353558faa4d5238fc7170e3e1eaa9adc073044d4d66116822f082920ee48b883aa6af09b413889f0a6ab15cc0ec8590a45b48b491585bd250548b62dc85bb245904d62d886c90c8d04c609881a502694d4e07684e2a6a3033425642c186be0b029a7c7eb10e14d360118394a6970e1c02180b1078d443e0ef81e1221d4d2600e810305260b4a9a3d225087a404a9a2c07d08214d0e0a4814508214d062388a4aa67f232440ac91f10294cf60808132a6771ce439b85b0a67301f4209533386c61f3c17c8378a017402c91593332439402e805842508464062805d261087a402a99bc36306f14cd609d84fea66710ac2118ffc88c315e40588460a66301f420a532f86ae1df2996c6250b614cae995922b08764062995c439087e3ff2994d01524f610f4913532790d2233e46888cea64b0d943a286590f5506462ba83650e8e1eaa0c7c18f0346064298bc5a3262e18ea991c4c30176036a990c5cd006e0eb23f5c9190fd54c7e32f868c8e57184c8d547278e561e44393480d823222bc495880ca63b1d5421f863aa637007c21b8090a6331d5c31d531791d2245c46a53158c2618da989c6150c6d4c463ab8638900f073c09747e190ea1f8440380daa61f0e5431d930d90e623ae48488eaa617094488c53098eae1b12983c7e112061b12982c6f702160b4a981c3d72389221e443891710dd4c06091811d037d4bfe2de802909860e6297ec6850d061eaa97dc4bb017a036a97cc6f7021613c240ec1c70342160440e892b118d4bde47a8806a5eb221c48b87f6a5e71c5438c87aaa5e3059421f8096a5df03dc36f811b0e224bb640888d112254bae32e868ca5d3197c13352e786be03d437082c325cb1c44422892b12154b8e39d8516a5c315cc2c852d987124b6296ec5d50d230b1c31ec045040d18e631e85950c711a2e34587930d214b6631480870825417696c9079055a417296cc2b3054a41aa061c7450639001e003800525b9030606180c1037d209e96c882688c319a423052df86d219a413352a986d209923bfc17302f602640df80c125511df63be878f0efd4aa604d801d02e605ec95452dd8d360a0a967c57908c1220e462888290574b3c415487b922e221a3edc7db10f54b6e00380010b8e07d296cc91711bd22361c2888ca5af245c415487d90fa222296ac0070006185411351218c2a184c89048a78fc2229a470c5c507551f763ee88e0907f1f8441f487d8fba21f2969c63b25a3221c967c91711d1223626c839e84c30da413047e58fca2232966c7b70e194b2e48b8826a59320f4416c90910594b1e08281090039040e083810300394b1607e80fb00390dde1b18376a587012410352c1909e24ac48d52bf8cfe19f48e752bda57a466c21291aca57b10a421d9192a57705140a48414a5734ae48d7843d23254ae62158425233d4ade21e91d6a56b05dc0bf81bea567069c0d7818c9feb3fd47fc843b24153fd621e84391fe94ac63cb878f028e0c7a957c67d0cfe483a955d2af255628f4237c47908de334a957ca55148a4ab6239846714c14aae23a847708d632ea954c045037d4a9e1378a02a5474a8c952d02108764a4a951c43d08724072950c1cd06dd) (ReplayFast.packedGroup 6 0x6bc9cb54858a7a1ecc2c1548384561e3c3c98321035e516aa40c22b28ff516c3cd8320a8fb04e4a3dc733062951e63e8858ea8ef1f4c34754758ec651ce4818864a8e3218427e546f81be0072a36c8b309cd51ae2c2940f023551a60da812aa8cf1cd41fa84fea86b0dbca1a811aa8cb040c16a5463814e114aa30c7470a35517e07c84e6a8bb03fc169545b84564aa2a2cc6310f62151409d873107ea1d8ca2084fea8af205c4078118a8ab1d8ca29c81b124d51460d381b50259513e07f82d4a89b00f4102541fa83e160aa25c5d50409512607b811aa88f074c970544582921462a21c5df078951064308924a87f034c0b5543d875e118ca19c7a109e515662ac9432a87703fc097543983ae4b82a1bc7d910dd50d64088868a867074c2c75431a722017aa17c65f255150b633492a8a857202c41154298baa4ed2a13c5d30c11509639884fca84706d40995421a836507e3b19403920623221bcc36306f14ebe4198822a743074499b5391807200ec0df538b8fc620829c0c5d30c094dfe0ea9336a6f3068446d53658cba118a9adc01300b54d662de9400a69b23d42d153498cba1a1a99ac3af09e5234639888d0a6571ecc994c53d28354c8e32f8262a63b215c4694acf87162b3a987c367269120762b5881ca5e30df498752e786d24e42950c3d5274116063dc85809557009497849358b724c72499c2e525cd24c69959328925f0d94a01458d8ae61632496c42b270124ae21e937e9253008c9c5491f86d24eba48eca9d155524661ad9364922f0df49bc491186fa4d32484c61726b523e63e9868c91c30e249ac48d18ada4cd2462c37f11c122f6014932285030784140422583be0892114c1df0451089e0ef8226880b0e0420245838ad6160a1d3c37f074d0eb61bf83ac85870d7c16141f783ba07da0f9c1dd03e507d60ee81f488030e04200425b86c2096a142c1e1050921b61ad92a086df0d6c1b7439586fa0e521c8c37d07210e661be839889170e0c24543a986fe0ea21d5c37f075512261c18488891f0e0c24744ff8ada13fa228c57108a11fd643687f490d721b4435485790da215a425c86d1095068646881a09033234440c489191a2224244cc8d11131218646888bc90232344408401190c2004242fc86110bd20e643088388fff21843ff47f390c21fca421c86110851f8e46287e28ffb23143fe48a9918a22a203ac8f900e923de47c88f6912f23e444b483591f220d2459c9111165240e48f891c9173247c45c48ad923e22b2447c91f111d214648f885091af24ac46b48b7925622da457c92b115d213e495884e908b24ac42248f591ea240a42ec8f510b9213647a884c91872424461489f9212227a445c9091115216e484885a906f242441b47f992121fe232bc9190cad227648c889c904b245c41247d9922e1f62450c91711411e36498878c91e724d43c648dd925a1e3246dc9330f192366497878c91af24a43c6465791e6195a2d1c8d90b45235646b85a2904b23542d1482391ba168a410c8db0b45068641181a0903f20840d047f5904a06823f3c81f034101d63fa807480231f9c00847e38fc600423efc7df00211f663ec8010a83b1354a0c431786ba0c5a189c35d06250c561ae831489fb15b427e44e58ade1392273c56f09cd114e2b8845288df11d423743ff87020ffa201c38108050ff61c083fc891b0e0c246541b8ad616022bec56b0af915fe2b5857ea7cb07349f253dd86ca4f72971c57525c516462b98590a74f0d8c9d3437983b20de29c1c5772705315e1b28c56a77b0e2c9de539985fa4e629bdc61726f54d0e1c49342a68b0e249a253518d624d42998c38926614bfe1be92fea6730e2499c532186fe4c82974c36925d1030e1b280c284c70da4131426986d209a2232c57908c90e7e1c4839e873b0e141ce45138aea144aa0cc385073d0e6e1c2839a882f0e2420b441187121042207c389081d117e2bc845e88bb15e422e44638af2118a168c36705a10b561b382d485af0d9c16b44a587161292191c36506450c761b2831c86370d9418d44ad871612b2253c38b094d0f161c383c489eb15dc27a44f38aee13ca278c57709e10b3e1b382ce85a70d9c16943c7870e0f1a1e1c38707850efe1c383be87830e1c1e044138712104a20ac389082912ae1c584aa89db15dc27644ef8aee13ba1b9c36306e50dd61b1837486e30d8c1b8451b8aea146a28bc5750a2d14562ba85148a3315d428c52bb87124aea2c5c5730b1516262b985888b1f15cc2c753ed870e4fb29f3c2fb27cd4ece1c593b2a6cf07449b352f98aee4be2982c3672609505e32f868ea82b02ec1419413a6be036aa08c119281f232c407c911101d099610082070bb20992a06c261015a016aa05c029072d502606d9407a6e20e5a404c8c51012036245ac8d11169211e4888846a80b197c344540384560c6aa00c6c327ff0e5c9fec87712094fee05d8abca7f307441bb53f783aa0dda9fad37512094fce02093eb04094fc60eb81328c7f18fc2d853ef807a01241f653ed8092177c1e353eb815a02a400e439786fa0e5a9f4c5a9002e08129f3c3670dda03fc16953e58ad61f042c0458d8aaa16329a0c4772681429e85384bb096e420a853d0a7098648ba254c38b09514f8e87584c320654f8608091fea7bf04e40b55231897648c240dc86d1035)) (q (ReplayFast.packedGroup 6 0xd8c086811705ca0b7448e9393170a2e6c39188df04fa0ad43ec82211b6535ae1b383ed171d023610e802303c20df416c81b706ca06a41b383631ad6015c3f487f311ce4e4c54e82df025603a45cd8b0b04fa02343ec4d6b843a008c0f0837d05b20d943cb83670f4a0d8c086811705ca0b7448e939317361c8c46f827d056a1f640358db29ac70874011887910e21fcc3ee805705ca4e4a6aec02306ce0d8c1ca8bab172221e416e87f300ad2e8e6b18ba31aba0d941b182191afa09246b5836d1caf0c245cd4d7d8f521e5c3448d7d0cee10f45e84ba386ca1ea43cb824b048e1a246be8d6b0cee0c2410c8ba29c233ba4aa68d6f043a563474183d5006217146bd836506ce0da410082032b2e004c2d28e1f047207846ff8e111cae17e495088df0042007c6e18d91056a092c750869b1d8d395e16c81b703520d9c1b18705153a3a8471bc2b50255384616c879706ce1e941b1810d022e24746e18ddf856a1c8a6b9c3cd07b635ca6bdd5bf1d2e16f42dd8f051e060ab46bd823f1c2135eeadf8e970b7a3c14ac68eaf2a9a35ec1e780230b2e395c6bd81b706ca06a41b3836305460acc15a8e371cee377c0958309022e02ec5608ab3050a0b6c42087f12b6156feaa681b706ca06a40d8836706d216cc2db85b51d363a846b7820104060ad4acb824b0026169415682b31b8604ac70f8d91030e08e471f8e61022e058c6ff8309152556f62d28646ab771b6cadcc5ab0c8d542e07b950b2b6f4bb408c55b58c3a4ce2ad9c50109494fee26193faab6300c402b55af80d6023aad6c8832b5a104aacbc36506ce0da41008203002a565aad6c447075556ae0358090ab530d941b495a78c52021c11c55a58cee17daad1c8b511b53b1e2e2837f1d8d568620e86369d8f1f6c41288c50c2e185422384131d8d567e30a8824ab3b185c200559b95ce566661682dd05ca320aacbc5a70529562eac58df0ab2b229c4405593855a1c8418255918ae2029c0d0558f80ae1fbc97b80d8a9db53b49568a42ab1756341b383692b160e72ac6c36706d2177c0248208ab174e6caa683eeab13180439055878c3a4cc2ac2c4af2831560e02e95818026026a1d3c5c5074d55fe2809330878b00fc1e2557d80da4c6aabdc6a50db555e62699418aaef0d941b39575819a1ac414a55738c3a191aab8c8eb0c6955be0018005045255b69648284aad71d2c32355698d3602ecab28283108220ec9ba88fd01b20bac361556585be0b74ab255678d3602ecab38283108220ec9ba88fd26e74dcc06c556785c20b8cab2c0d927ea1b0aab1c5b32ac319dc31b555f80d60252aaec309271b18549c643ad80620eb2aadc5d30789556634f80bf0915555e3cb87a50e4955561f2839caaa71a6c36155518d4a4ef2aa7c30101da04baaa6c36706d2552e01e8200aa930d7439988d6aa8f128427a46ab8d5e1aaaaa2c7330ec5532600e93eb2991550e367938eaa831b7c384553f834e4b3aa9ed41b27a21c4aa9dc1ad0a3554e6080812caa6f1ee438655358f221e8434455338dbe03dc273553183aa0dc2a97c1530e8e145aa96c7cd0e49534e09c8733062507660ec94d2aa571bd416b55298a420fd4234925c86970d2c1bb55278dca03e416155258a7a05b2a91c0f70dbe1392a65c1390656532aa2ac32b28a9532ea65947caa43232c466890f11ee1c443c48680aa3f1614a8ed00f1097212c469551b8206007414482d2aa330a3418f5517a58e13caa35c2e528d54a8e96384f0a01f0b9407a86e1058524b6807892d2546487aa78c90b02720cac39994f0aa2b059c0b48fb6aa27042c27a55118656507aa87c731283d54360e5811aaa171b7c386546b81ea51aaa84c143030d032606580c9037d541e24c856296f314e429d852116f1541624884ecaa07039c00e429da8ba03fc14e812eaa0314e429d853316d951ae3dc81cb28d553fe0e985570b1553f6543846914c953ee2a6858ea95f02bc32e94aea9f3051c19054f78e821d142d854f595162a1c2388a64a9e719a40588462a9e3213c18a54ef94ae53b62348473147d53ae5438a8b08ee295aa65d4cb02d953a605681f904cd038e071801ca9cf124427854e5805e07daa36c66928d9538e0da82d6a9c31cc43b15457a8ae05c2a6fd4cb02d5225e44b88cca9bb042c27948f3909623caa0fc7b3283d536e9f58266a9b30e2c1c48514a8db02c41334895a8da2252a6bc0f90dca4de2a6ac14d037d534e3ea858ea9a31e3c3c994cf8a3253360d792cea997206442a545582721ccca2a816ca8a7514c3b054c9845a4aa2a63c101266953160d78518a94f4dd44184337866e529aa16c0b12859530e04894c18ffe21e23f1c7e3106152fe3ee8870a8f3074ca3c54bd8e8a08cc19054bba7220072a5cd20720e2130c8ee54b7a722016aa5ad403283552ce1d9845ea963054c18f54af8766118aa56c8b9119152ae0d392e0a9531f14322931ea94f520c11583770346069ca3f54a58f36516aa51c8af118e16122acc7c70ab151ee09c947aa943050c0a2801ca93f0404279547b865651ea449c8b9112552760e780eb26fa061aa4dc7910f321deaa4cc63b292f1ffc47854958dde1eaaa49c3f50caa1142355c6ab0f5552460e8948f8fa60ddaa46c79304cd522e43488cf0b0952060a39480a9131d141905487839e04ca9cbc22b28b6) (q (ReplayFast.packedGroup 6 0xe541eb8ed2abab132ca0055d3a9820e52ae6c1870ac534a66ec8ee51a523b0421495a11db613e42ba8a509d4b3be43828e509d0b15dc2bc85c70b8a37b49f68ea4890f121c1d287d89c370a841558e1a9bd715dc2bc85c70b8a37ac9f68e84aacb4b2c0fb4d299d261e8cae687950e423b947768ef91a521c141558e50a97f15dc2bc8df327da3ab2694cd291df134ae2bb8575297d34a601385b70ae615d425e956510ea23d4ae984db1a5234ac29186c6aba712f42db85770aea031c25686930d85573e2b985750a56573aae8d4431db5573e29b8cecab9b0ad46ec55cb8eb6366aae4c7e10725571e2ba85792689571638495c3921e2362ae0c0370b9a0eaaa3ec69927ea4bea45fc1cb11771ee4a0d8857a7a21c4234ec69b101616f41be88bd01761b1436181c302761a7414282830a6213f419580f5117622fc42388570fea403c019947c8fcf22cc3f355bf807e4d72ad8c4cd288556b62bb85792b594c1e9838874ab5b00fc1f083c0ab4b1dc42b9857509ae1572ad0c4cf2801565e2d584ac9bf337e443c4c1184de3042ac9c2b10ef556362ba8579082f021c314841695e315cc2ba874b0ac52b96234847115c9029656f847715e1028605080a50fb1562e4878710aadf51cc3af556b8aee15d49c6556588760e62aa6c0d927eb4fd4362551381de062aa5fc0c70959361e2bb8575016a02f405d8d9d1b0e1ac425654018aee15d4a0054438d4a4ecaa00c0c7094d36fe34d80bb072e21bc43c88751076202c6df539f9b3a361c9c6c38b26a14c262ba857925a7187420752a1807e0f02783c74702a60c82782c32d06562b026e1c6130b76370a34ec69d0e660a12781c1d506064cda763c04928853ad63e587289d5f02ec34d80d91d434d7c1424e9ba97e17da74bc21b2b493a1e01b81f49d0719b4ab54e7f8c0e182432e871e9cf30a14964938c9cef174c1e14e6981b64bdc3fd4e619152210272fc16325f5396639d85129cab13e466e4e4b8eb22db2722c61d0825390e2d282049c7b18a420a4e3b886e19d431b4e3780ce0682711c437012d387e036842b0121385e2ae81490acd384e0a4851a9c23184c33a95a09bfb01b43098dfc9c0b35cc0b1890526ea4bea6ffc5c729c937f621584009bf3202c06c4df1810a021c1904ddf8dee544a6edc3bf078e00fc1f84dd180da184c21592d3080120a6118814f063509d60fa8275106e20a26dfc8f51b7b0a1445e8db386561b126d6c0bf0d3e12326d3d59111b5366e21186130c75364600682849b1b09441124d8591ea23b2411c2851086208a6c0c83b10b100ce0ee806f0066004260cc5ab0db5207e1b2836706c6305460c832d163d01d603a881e970b21dc97f4b819b0a0a846e8957705360a646c68b811c7e36f47258e3d1ae6241443b92ff085e39225c0cd8d0536361415182a11ba255dc5c08d911cc208f46af8dfe97032e046c08dbf047a357c6d94b818f2e18b43cf87771b36367c0468363047a2e046fe875704160db45db4b81817a1a642618029011a0da41b1820b04a22e04ab28b8497030d9c1b48b809b37366c734823d1abe38126c6c29905360a8c6d68e7f1cbe08f46af8e169b0b36146d382991cb20a6c73c823d1c26357e1b6808d04160da41b18d5e9b0b092c6c282991b11361614d823f1b0a02341b483631b1a082c128836d170937466e885bd0b7236441258e9a9ba337442dd82a31b5a092c7834dd185463a826e5c0190135370e1cc8d7fa61a18da6bec51b0ac535ee1958c149ae712ec34c93089adf185431a427384a209ca6b5c4b70d85359638286c29abf09445c24d5d8c2a24d2462c5c511892e8e02a939f0bed23161e888858cfe17da43ec0730c2e1124200427f861255ba110c87d080102366f8836706d24e6cac58df1011a3ba46bd954d2b1a0d9c1b482010406565c0158013002a16942d385bf044235bc6b38d651ae60aac1568d5f1afe00a405d84c3110a043455e422186ca0da41b382030b4a080400982390b7e00acacb808d1dd235ecac682211d0638fc70f8dff06fe0f5415582ad054a07846e18ea11cc202ec34d830904fa0a1474395ad108108860468ee91af6088413f8e4d06ce1e5c3d283632b25220e4418820910b22140f0837d06ca0da411c836706c61a6c46282a5060a1beca0084af098612f425b8dbf1bb6374425585011b9636cc184827c918b1ad41b283690472390c6fc8dbd056e130c12483971d8e21ba442c1e106fa0d941b4823905560ad41588e431bf2397c71e869b061209f47228413082a111c46288850fb6210c4378285072e02fc25e8e4b0a02395213fc1e100465634aa68d7306fa0d941b48367040616941008013047216fc01581b70352043413f8e431bf204ac15a82b11cbe38f434d830904fa39142098447118a22143f9821b00ad09feaa681b703520aac096427d8c2e4ebc9bd4221ab2e38c2046cee91af65534ac6879706ce1e941b4836305b2384410082032b2e00ac00985a50b7e02347118d650046087411092a1021a045c48e8ddf1b71088616c81b703520d9c1b18705153a38dc71d408d86ca0da411c8d7305b206dc0d4836706c607845d18023043a35746b5808d0442015c3f487f311ce4e4c3828a9d05be04ac5cd82b504fe36b475a8e1704963b1a110c21d004607841be82d906ca1e5c1b387a506d2) (ReplayFast.packedGroup 6 0xd84ac85493814e524aa40c3412901519e0a094668b0315ac2c055cf8f7224caad8c7d3266d56862a095ce9bff08546ff55478dde551aacfc32b29a553ee0e994faa90b071ca42555183ae4cf22c6c7c70b1924ae1be892a92530df4494490983be2422436c7c110d90636068818c89a31344aa853998f924e62ac9d13504a243e2a7ac5b72bb953760358615044d53562808414a94701b404743b78b5e4b1c00e83b709e5510e37b94dca713173c2e887aa869707441a542c18dc20b029a8c22b1e0d4ab603d8077255113e6933929109f24a1a90cc1490a2d48560e9858a9f131e843cd86b327ad3e1e02383c09eff3dfc1ec83d3242d3dfe7c383cb1ef53dce02181be9e074ab4529846d149511e6781847908e62952781ca8508ea294a780cf731e024e241ea8f029e033dcc7808f7707a23dfa7b9cf7327123e247814f739e023dca7c4d38907ba48527c2c2f504053c0e781922883eb171c0fa4f0387ba0f4c90c4f019e023e4c1e68f849e030f5c1e58f889dff1494a0d4ed5838a07244cb4ecd91862292762cec50872108c8f74ec5a3be109c8eb4eb78ad615bc69c4ea58c52021c2a984149d3f19842d84e8b8f364b3a742c6a70db53a060428509082939f63e187209ceb15d4a6a4e658f9e3c0a731c6d70e4d3976180812e9cab10742248cd49c8f3b94716c4c728313866766958d1c31386e34d82829b3b1ee40e594a32a4533be1e6940a831352fc1bf81ab036615d42bc85e319de56c46ce8da31db61dd401280d12af2062477281651c363884760958d08224c2470680651de6077c21f809516b22d4c24387f69c4313e42148b589c3715cc2bb857516ae2dbc2908b709c1f0a8c71a4d9d99de56c476d95791dca571c76084f9297e15d42bc8ed308923672677c5e319de30426fad3451d8133be15194bf1bea3a4c6ca8cef0b6e2af405a8e0f017a02ec7164e1585ee04ba707c5770aea380e35284ac9beb3a4c6ca94bf19de37d2700c2ad1cb937d62db8029072e21c43ee8df50cfe3b4a6facdeb0bea17dc17682ad1ca1377605e869f157a0b841414da5915e242a6cec41b19a12f6e2358bda9b2b56146ca8e9309863be26cacd95095e57426cad58509723a4a6c7c2d306ea24726c5c029072e21bc41d80bb0506403c55e4d8390e623ac3194d5d8306157a6a7c1df04a224226a5c4b1084239526a4cdcf2b1a36da410c8d5104223ac43b86330d7a0e42695cdd3271a36ea608cdd9031b3044125818d1822060c3ce87950ae615d42af856309ae5762694c7770ac533be1e68e9298231dd46d14b5d83be16ccacf418d8f3a1e540c68b5d2b2630420f9c5c704a20aec0f94c1196ba063460882b519de3c24780875b1d0133be67787550eb23802677ceff0eae0ac473a4c1196ba06343ba8eed0f4e1e743ca81ab03661a246088cef1b4a3bfc123823d0cee0ddc73a8e0f064232b4632836d0612386a608c7a7037a1e540d585751a9219dc6d58247047a0ddc9548c11194d33be2bb857519de19dc6d58d29048e08f4ae38e7d1c2a3b2c6a581df07020e2c9a895a11a5638e474f8693061216dc13e4cef8ae615d46a6852119dd352e76584f91dbd2d766ee818d1bc61dd46c18eed0f4e1e743ca85730aea15e49a28dcf084e091c3bd86890cee33ba0c6c7751bb20ad46a582b11dda1e743ca81ab03661e8c15082ab063e0dd4391824b1b1e06346d78d8b0e0a2d726a5cd4b049636926a5c2b505621e743ca87791a9e108477687a30aea0aac391824b1b2a363c6d78d8b2b421d643828d9d09f2352a6a7d30905623bb43ce87950ae61e8c2ba8ec51cca0ad415587791d9a1c8c72387590e0a353c2908d4a931b02fc34f88228eeb263498487751bb1354626494428eeb3bb4779898d0eea3574aea8df51db61a646a84df59d265634706837d2baa16cc0ef86151db60ad477c84b7125621bc4128deb8b8e1714a5f4d5d8eea56346a88e0d1d263b941be84bd1aba4c344954d51856a3be23bac88d1df22234a0c8eed1bd61e8c44687950e421e7426a87751dda1e9c34485730af253d476a87550cee35426f5c2ab1d4909d612882749a5315dc2bc85c70b8a37d24c6cd291bb22634013941d1d2526364c68deb1de538061588e7c9bd734a46ec941d1dda3a142da95d51c063a2c7468deb07021a641588e63047e38040ef827d06120a847104e039c0610c42128eb6aac302fc1424e039dda16d411f8e032ac2575425b8edaab4b1124ae05561a9860e62701c06d00d6380a751c32b05093a166948dd9131a35fc74295a51d993a061588e809d0b3a8c2128e849d475074ad28ea29d0b01b477685b72986575a6bfc2b51e1126366ec8d291dda26346bf84af09aa135c76695e11d4535feab082b51d9926363d387950c5a1a2477685b31a523764aea8d7f2bc63aec74283830d3219dca0c8e8b087a12dc1cc898d10de21cc41288eb0c2a18e4701875704763992af1ceed2ac316cc309842b2bc61ffc4789560abc710ac03685730aea02540ab855e9aff35fc3098ec09aff34a46ec84d5095e3bb42d995d52bc63aec74583830cee10f46bf892aabc734a46ec84d5095e3bb474995e1885619dc6e155df82ae1d2c2b055dd87b62442aedc5c7005e08540fa53a98d321d5c9d455d985621dda759c5b72bad37d675993ed1be9358e1ed8d62abaf)))) (q (q (ReplayFast.packedGroup 6 0x28dab5bc79b2d6e4f5ab77d2c50265215e3dc8856addb28ac5148467145953b606684aa9e0753b47818a3cad370a1cb4d831eadd71b8416f958aadd3068c2c756e78f761edc51b56e3adc627eab72c47714555b8e518826f14f14a9e54592a7147159de3d096771d3d5b8691292770846496ab6fcfc504a23f32b5ecf912d7a46d2b6ec4cf0d655b6e33f95ceaac31a6cab056d986a203940c356458f361e84b22425b814e096ab6bd1a5238a0f348cc54b58a7a52d2b08c33d050e20a2654c0832c21312e3dd836e96832d04625832b19515b56b6a8b5f16570ca459556d5ac560c9c62c56d3818e03c2b68c79b0f26153cb67c6d90ef12ca61948b28ad9b175c1e356cba3f219dc8fb56c9884a4222a87c6312a1d5b16b62851aad8f18c4a0f558b8f76562ab62c5190932159a120c79b04820c7cb0855fdabfa19fc33e9296ad874414128913cad83480c8ee83db1ed1584631182389eff3dfcb088f90ad7f3e4491283db24e95af608b909cad77175c1df4c4d995a2d0c1958c4cad732d1c2928ca6ad6f0d4c36893c6aa2f598ca8b56b58b8e43cab4cc6a72d315ace92d922524da352c93956b1849a0c7c11c56af8a8a14c4676534f8b764d3ab56c79b0f4216bc359849b003949663108412a483490494e83cd24b15aae3d487a72d5301e403b81bead4b5a944ee56a7899e5062b52c46913b55a8e4f2846d13b95a8602183c2ad3f12e4494569d88da27dab17c0f92c5d5a6e0d682d2ad335984270569787b63c6ab4ac01901e15a4e9609544ac5f149409d881caa4b14f4b179524a8af034c2a09456ad231b7c07b95b7ab6e1c4263ec53118f957961a4936a867f0cfc14795e4ace31544b3856398da21aca42bd6390dbe215a6edcddb07cd5a3e3c987a12b11225e23683a3112e1612a31c5cf0c0d225e44b946288a7029c2368452acb70bccb2d568d893a1aca335c5a70b5619aa40cc34726d505ae06981c9065a150c48c886710d2203c40c816aad1706942784d819b020cc2a58c28f29615a2616982d1020e0812b43c1a306ed5a160748130ad071b54392498d83c22632b1dc0d32c755a060a3833f050e0c7a9e8d3d10e1d05ae0b58118acff22e446e567d8b9e1812b3dd59f065604e4a6f56798b9e180ab3bc3af2ca13a7e3328e9eaceb0a3c18f55e1acc616c28f8d1f12bc24782846d083211a0f3c7965673a16219dc8575671892e4862b37d1c7233210f47f1566d8f361e8424986d30d6559ae24b86b2acd3125c289566781da04c2b32c28b05a1598e1c5838709d959861c586b10b6150ce0d29432acbf0bcca2e565d85160b4ab2dc28b28b950460e596390236232a55ac1cb01a6504455a56598e6a050427e5657893a157ab2ac27b0d651c4e24993828e1f1c4c3c0870eaca71b7c3885651892613b2b27c5b12c9b124c97c564b83ae1642b23c7b32c8d592635e8760ac8f14e42be562989e658a42765493a4ea48941e6924a9127519c4499492ac8b146c0d684f4ac87029c229c0f908a5301660286bd180550d607b9434a96b52d4aa2445387461b9422956418e0a49d2222c53f071e1112b1fc553288958f64fb846913fd58eeadb870cac731ee42c25123a26a0f6c891563782160b5ab1ac347292158ce17e937eabd3034c35e950a823703d4407890f0236086caf4563183962792b17d33f28353ff678b901707b63ff2489c03f08bd204607a87b728d6543433f8811122657a2479c35f0dca23cca9348958346145a229c89508a558b624284e4ac5714f4196886cac5304142555627a10642341e690aeac4b03d416056238a32144c0a693a4aa3f1ee4a8f562192062432a8fc1cb2a3d587e3de8584ac3b152c28c561b8dc20b9438856199f3e19dc7d0561788e251aa95cd2b91fd23f742118fdeac2b1d6c3ab91ccac27584c7c684251e41584e2118f8aac23492c1e79224ac1f054c0a584aaac1b042c16a4e878b9a3a1a972d2e52a4d064e0e2832d123105c67d09239079e49520b7c16f032605c2b05c51d03b105ae0cb816aa6974fb49a5826095a72b4c63482eb196d58165d982df17292f765ee960517e558261768accac0f2aa45d982dd172958162348bd0ac07012410248278b8e576c41385f6ac03298c542846914a957fe3f48054abfb49d433b9276ab170dbcac58866abf71e4c3d08728abf31ebcafbc6e101ea4de2afac03d00760b5aaf9c7b903961612af8d2c307d157be2118910a91708344995435839250d2993d4110b091f060e687c0901b2034273486da7ca4c9c43647c18f82522c43655ed8e0a4a6aa2bc1c328ad57ae3c987a10e4157a63708710812f232c370958a8127025c0018092a69f008c9a755e787c600fc73b534f80aa4d3c48855e5828e0c7aaf1c6e12b87570c3884fef9fde108c7f655e1884a3fe2ab1c59b2ac5577601f83c2a5b7171c1eb85f711be2394965887725b60e52aecc69b01760a1274dce9b0729575e06d800d0129574605d8e1aa8fb050c067498d870626329d9c4bb28f909f61c0827c959f4ecc567530f8b5e4c3a978c5bb25e10ede37783b69acb16d46b255cb8b76572a0f9c20f03e538162dc8e049c47007c7114e3b8b6638ea6e1c4231b853a5e2d98e96aa1f148ca875525838e549214ec2f305393bfe0e38efe99df16dc6774e5f804a397a6cdc5bb1b3538462d98e10ab23) (ReplayFast.packedGroup 6 0x19042d84e3d810e38f21e1c04907855f4e0eb858aafa317ec2d857cf834e118abe6cfff200e0f3480f43c38bbe0f0abe5c6f309e55f261c5849527d55f1e2d28608a9bf04e4a6f947aa16f42dc844842121315f1600980a92f87081c97457c1a5b25a8420946a98d5a1aa43d557bf8dde1eac35684f4ad4302a49544e779cee174cb50804925d15ef62ea8206a5831ccca3d92c10ec15eee44f8872af731a8c35087aa8ebb1cc4294875caf6f03949f557b58f964c7a728cd3b0652317a726ce511c9a06fabd9c6450d155ec637486e70b615ebe3e782ff27415eb68df91c9096e4662bd5c6f7293e528c1799546af530c0430542fb85f6513abd3c5550b115e963758720af471bacbd0c3af266a5e7e0da8462af3b180475a52f59c3e4bd46fe579b8cba1f443474e49875e0fba71fc5ff267536267248d89086238fabccc6c91cf95e5e37584f2af2b16f445e869b27e95e4ebc789e6af23176c3d5578f93ae09bc4e8578d9d8e099c33496baaf17037c1b493eb037e0514a375789803a4fac01e82669c07138c70184dc8087010c1e057878d4a1292bc2c5a72d415e0e02f8039007e118abc0c03f00bd5dfe312840eaefb17f499d577b8f1e1e64390577986a61df2bbbc79b0f1e1a32bbac1891dd95dce0eb97718f9a4b8206ec7cb0d1d035e06e800501ad5dbe2e983e30c0d23ee2d2861b0e3e18121eac0310cee16cc10d85c507aa2e8a44cc1a725d11efe23589dc88a311443df89eb13aa5c04aa24451976e2df45cd87b12a8906661fa864f0f6218c429687310d0223ec430889909fe0664228576d8432083c867576b86522c227fdc3871ff5546604395a72a32007255dc2e705b62aea622cb39188a0cac6474b7d96162edc1958b9a96830ca45be4b2f965e2d02bb4c20b0432438a6b9c5b91ae538160128e0497bb08c45ee567183065ce2b0ec73b2c395976378965cac4b0b94b1254b18e8e52c2b28c6ef2ca158fe378965aac1b1cfcb38433f8e820cfab01c73b2c7d1c4e3778712aa8f1bdcb0654a38bbe580a7d4c1052a8d20861be88209cff007ca514ddd89723772243c37f090d208e0f088229b8715e473f4c299f52370c6148c829b870b6c1748c2c98530b8c60e4c1b8052370a5c7cb8f18520b8c1748c1a985330a416d8c72aecf1a0ca314af585ce0ba457a506b886e10747ef4b8784e209bc5c3500ba36a10748d54ffb8bae16c2757d00b1d5e10bc21b841d1ff52b9e835976715ce320abb3c2e905da2b22bb2c6332ec74c341c85761883a464abafd235203a1094932575d84160864881575b887610b47f04ae785ce2b9abaccb0d173e0c9c5d550118c42103a757ceaf083e10c49114eafa00a10648084bc197822efc23b8bb89a2b0c247574cf5a406083c870446fa92633d42378d1508da3352babd2252eab10ec80953dda7ba4e3aba9c121037d5d46809925b084a489267ac46f1a2a33d2ba7c26b18153456237847308ce3452b9dc03d2e755d360d68516ae9714bc29d8d2497bb053cb7b4bdb8b7a00a426193ff0d8d2f1e5ee8bc708ee2f6a607c26b04e2303a9e3c353278d5d2614c82d6974304ec09c8ba0ae8f0ad40984c3b85b60ba461d5745a38a5d0e10790d2ae831764101573f84565bda610cc2105c22b2a9d7c617275e2422acec62304993c7e5c58327160d2e3e5d48bc305be2e3a550cba917860bac5504a9b95522a7c1378a9a9e1b3c7c1098f0c9f532f4c5d582df17213ce6ace8fa904263ce2acec21d042244225e3cbcf08e22f1a9c3c437083a40329b0d361270e5372a2bc43728ad2fd65d88b9305be2fd25f2c0732b392e265c48bad04de2f92835caa317a60bac5d55063a0be41ac25b9062ae7b02f425c8abc92cb50641f8496192e2258416f8964ae77176410251c180464d628cbd197098612e48e05197a34212ec8cb573989965b4ab9bc8f52e6b1a643624aaf84da2abab99c79b0f261ddc36893d6ae6346e486882151eb55cbe8ca8f5b07b646e2b8ed0d3238a08547ae51238be617c467c4f45a2463cf47a283d71e7d448e89183dd2e395cb62d985bb246d5cae91c929b096e4a22b94c02909864d62a76c6b129d9526630a806b29320242b93c79b0f261ddc3688e9eae4b149466e57238db2157a7f4cfe9083e46baa85c0d32a155c8639a84feae3f1b7cac550a9a15212dc84256398f361e84b1c4ab785be0bac55b571d87b2449a8f7d2070e0a480a8ebd1ef085a106c8eb51efa3de10648ef571b870e0e141f65719870e0e141f44b2fae320ca41968b2eae33318c1938b7aae2f0334270571584565c4e0a38341064151062969440a7bb0d4c115828f27b95c4606386b2ad8b223c464531d8da24e3a633d485263a51ea5bfc14d2d892cce5bf8329065a2cca5bfcb7f064e319ab87c4970acd5c3621291a8abc31c4caf05467ae0228ea654c1ad036a022496247a98f521e9c3118239195201fc0df54418f6a0ca4a3394412a895c2e4a5846912915c26352851a83ef00dc0fb570781de063aa1fc543287d4ca63d79328ae035c044df832b142d5c163189544ad275a4ca3d5703a2fe463c211918298fb31f4642570186520cb44de56ff8f361e4c2aa96ceadfb07240e189beadf746d4b20d64124f15be630c8646adef0cf419056f58a462cfab79c79b0f26092c1238776ade3240c3ae56e5adca)) (q (ReplayFast.packedGroup 6 0x2bb46888d131a1e3344175832d0c6233fea3a836e986318fc68184f1034a4b843e884ed0ada0ebc540489b8ada5ba46938cdd075e11d444d463f8f221e8497081a70c7e4b3cbf2463f9a061e4497081a509de0e1c37986ef0f4215b42d8861d2fca0ebc3468a8089134d5468183a71dee15b499685590f8e4b840d281d714ea4be468284f1070e1e8437786eb0de612241d78a810c7e1a32244c5710ada322c67f8b6315da30c468880d305ba1222681cd0314e92fae698827117d529d62b7856d14e94cb63e397a69a0715c49968ef7074e587468193e1075e59da5eccd0f04e22f629f0cd0527c2162c2c89771098e18141f353e18ae215b40d281a709e61e842318a5e9a0b4d542b8856d27c206940d381d703a613ccbcb87a108c633fc6458d1115da2d8c0698d04a7c35dc497087910f261f1c279979f2dd1340e2d397f725c21e4468184a5076a58a2681d7f725c21e4cbb885910b4a4d542b8856d0b1a191c68191ff076a4f840da810b08c630c46688c8b1a262bb468782dd060a18c472d4d038b4e16942b8856d0ade340c25683b10032105422e57f78ae215b42b781a5034e47fc68197ef87621994231532dac3a15b499687d115015f3e1d38eeaa65b5874be7856d25c22a040d497e50cba4b3c23185690d520e2c2b6856f14ea13a41dd932d0f555f9e2b28588afcb15c4b3bc56d14bd2a06520967715015f3e0d392e12c8b1f44b2256e98ae215b42408cfeac8b15b4b228a410ada59de23a8a50ac8b15b4540561d8ad656de2b68a7e88fb12bc23e55b588ba117c3d09595836a13d2a66c45d08be1e6ca62c1af0a35518622e845f0f36531276ec5130a2a1e6ca664ec382a6518275cc7c71d7112062b8856d09013ae62a596e92c39373620e8e9c9b2f10b425b84310832130c7618d971b9a59c475c4ea3ac8a117274cc73f0e8616c2724c65d259d2ebe2b7848905da0bac5d74d0585d612263c58195033e1e0cadb43a980621224aca83a899af15bc2b58a76997f29f435e8a7a9183330c453cced08ea3502451c085082922763d0845509e9226e65f8cc90d7a331a440c5d10dde16c22a3ccd90d7a335a240cd110d7a344a23ecedd073612dc74c447b8eae33621d3cef708fa0e9c2408e9108f63b8c21985471db111ee240888108fa19d477b85710ad65ffc76c8ebf283a375c25d84891146228444e88fd08f635cc21b8e6f1b42061443fc07d0135120677b847d074e3a442408433113512062408ef708fa0e9c748887f113738b4771487f9dee11f41d38e910cea15c42b5887f1182227423d888187920e7243fd80b2fdd120677b847d074e5a9c74843a78cea16d41eb842f2fee5ffc44d889d0fb621c41d392ff07224d8c48884b7004e368475f838900fa3aac6eb8d771db2031c01f801c874f0f441d3447db006601c778847d28323bdc240941d098e12bcbe785b51bae3b641ce8699091202f41f088ab114235dc405884311fa00846b28e4f054a0a647378e3325f63a8cb9a4481895e0e1477b8481073a0f847718da11d560e9c440887f114e222c2448ed91a0a091470598051d7e561c03e8499092219fcbf24d059a0a106cada8ebe9a0b15c42b697e719a132c6057801c918715c42b7856b1a1234143e6858889030e142f18ef71dc636841ce83ef0902133c658841b1d7e561c03e8e4509320ecc00e4481895e137c76c86990912228447e82ab1aca393a23ed803300e3bc42f18ef70ae215ac4619419073a12bc1f784811dc610d472484cf08fa3b64bfc889a890350642578ef7098e3b6424488a3113a1202461c3851dee0e74a0c83e1095e230cb3b8ee3098e5f3e75598091db159de2b8856d0ade15ac28e843509be5f9c6688ce519da59dcbe7858aafcf15c42b7856b092e12446738ccf0b163a7cbe748c3a83212bc77b941d099e3b8c21a97e7301e230c2448ed8b01f186c30e85129c930e1477b85710ade147421a8cb10736602c66d8e491999602e2608dd6996315c42b6856f0ad6137c658980b19ce333c67285890762125ca68980d8c3a16c2c05c5710ada0ebc2488cd0996315b42b78cb0913f227c43f5809874e56542445807b0063a44778980708626022c03d807004e60261258da0b00f3bdc2da85710ad60e54438889d0cfe11ea240c5710ad619fc24058058ae215b403986170809600e1e483d7073a3a42c00c7c70b115ffe2b8856b083a0ff423d8889913a2222bd2c7cb2f495ff601f83e100c132ce00a80f0996332c42488cb2aff7153490a57f991421222bfbc5710ad610bc33a847aafd715c42b697eaafeb132c9de57ef8ada15acbf744898ada15bc34c84889d9b3a441eb8eea8a8f15b42b786990966151c76684888a8f15b42b587550966151abf9c07d00395fc603d801cafdf1d542a357e58ade15ac04d92152fca34dabf6c07700fa4b3a1fec5710ada184c1fe43a78ae215bc1d357eb80da0ffabf4c0c700395f9e2b8856d0ade15ac6768cd119ca0e742c583af034a13ba741c7d10b11230e2b8856d0ad6228c452889d118611ec7418546afcb52bc00e413d85ca17e2038d2d700e208a409e87d8afc71a7c14157e18f920dca111c30904a2088aa72c01f00a9358e2e3802f10de358c96594e4afbf1ef42c157dd8eae16e431a53af83be4ebabedc03d00bd5f662a581d8afaf0d9c37687aaafab) (q (ReplayFast.packedGroup 6 0x339a0c8c56f0ad626542b68d2f064a06447284b758ade15ac4ca856d1a5e1ad43c3819d032a1e0c36a86cd1a763a7c44583250656317c0c8c1911e0d2d3622d816b0d6a1e1c2b6819d032a1e0c2b7943926aa1624a238afd14ea50e422d856f0a962dd44d5845b02d61e1c0ce81950f0615bc5a689c696eb15bc53e4b4d8d6a222c192832d0656260c62486cd1e0e3a7c0c8c2332f62064257ecd3315fa327c5ba854b17be34fa1e2c39b07892b6639d854b0f5606a42c743c5a9f605ac35a8787033a06543c1856f25c24d542c481d70a960f146368b4d15b233045efc32d11150f1668883c51d992bb622d8a7494bb50641f3445b88b65874120d4ab0481151e2188da888b7090422d88a514ba296c22e84070de6151c0b54a818712343a533cee3085a0e7c7484a5d88b60904452848914b71e642748556914b06ec0da85690f5622941c383bb1d31229627a850d08b9226e474931288b709040da87a108b613ca23ec47d1d2a10bc77e488b8a86514ca1f447d885a10cc74e43ff8cca0eec23143a788ea33c2120c16b0ae215b42b7856b074e226c3d0865d0cd211f434986a70d4a122427883af08aa06b40d292e11986350423a8ebf1db238cc05f848f114a222cc0283ff2fd6382c03282411b41226e1d3816b0ad24b3c23183bd075e0eec44d862d0ada4bac540489b8712603477847bf871260321ded7b90d4a1efa1d3c3a708c60eec9678407071205ac2b485470b620ef43dfc6a1036e13c22a3c3890d4a16c21d3c16b074e1a9423ec7a12cc63a7a1d4cd971d92106474e43a78f422bb4244416b9dee11f41d383a90f7e4b840d281a702d6151c65d92cf08be1e843328661070e13c424e85b08a8f05ac1d387bf25c206a40d381a508fa16242a483a90ad2253465883bd0f423a7c24e84f0877b3a643d592cf0dde226a0b5c3a708fa1efc2c485490ae2296c1d387bf25c2069423e85890a960ea477b857102d65e5c533416b82d63bdc23e83a70f7e16242a583a90ae20e1c2a38a67074e1efc97081a908fa16242a483a90ad21bac31f97a50a06297497e83bc8a8f4b840d485890a9615c42b485470dd618fc281849d27ae1eaa0b5c3a70f7e4b840eb81a9034a11f42c485490a96511c1d493551dee15c42b48a670dd65e5c390952d05b218fc28187ab2df229741de816a94bb0f7c1cd416b8ae22b7c66c8c7702d62d4a1decef708fa0e9c3df858914ba4b840eb83bc94bb1404689941d1a4d1efe23e83a707521e446bb8a5d0fa24d542b887bf190e34041388bd68f7f15c477b83a70f9a1f1c52e87d11a324d543df8c8f04e22f7a3dfc5711dee0e9c3e687c714ba151c3e88d1926aa1af464682710f7d346668d86bd1a31365e20e842f1d11299e53386bd14c935de2a494e71a0b06942c54a5d8752297465fc7930f225e8252ec47d07521e44b318cb1074e1f443e68a5c9963169c1dd8d0e94bb180cbe743a9874e15bc1d48a5d0f9a29ea52ec5710ade29741d3847d0b1215242b78a69074e4b840d3847d26aa3bdc2b795851a261184967865d2dc50ef66cb8dcd1d110ea61d3847d1dee15c42b783bd19621af41d4858925c2152c0d38d0b19764b3a1d4cef719620e9c2b787c7075132eeac28d12996315c42b78a5d074e11f42b78cb10a924cb42c4921529a21f44ab98a4f0ade29f453c89c70c62151477e4cb18ade29a21dec3a708fa3bdc2b787930b12152c2a48a6907531bec65f43a788fa0ef468283a707163a2a1d3cef708fa0e9c1d48d131a0a533477b847d074e0ea46898d05077a0e1c1d983b119750ea61d38d05077a11f42b7856b075232c41c383af07660ec468e8e9909b613842ab851d0a9e15440688d3b16e235dc20495029aef15bc2b581951d864b3c62f87a11d3e5954b3d4cb1875234142b5856f091229da1d4c38b1a0a0ef4745847c874f34141de847d0ade15ac1c29585074e0ea41d783b31a3a126424b801d1d3e102405592ce87530e142b7856b1bae347424c8497098e3a7ca308463081232c21d3d585077a0f241d38ef70ae215bc9f08eeb07be35dc76c83a91d554f861f28eea9d1715bc2b58a77075e375e24e8d0e9a4f375c25d8ed89a273a4425b84bd1db214047714d0d860204c2682c5710ad6298265dce990a3605460a8814d0039103624896512a0a13bc3cc86f3035a4b1c2d8840d0a350ef62b8856b077a32ec682839d1a21341668283a71a1934162b58571077a32ecaee8d04877b15ac1de8a429a1f3a7c22e8463080e06d4be585b0877b0ef423e8cd70922343c1cd8d119d220f2c7554d0faf9e335c1dd83bd09d211f41c585691ab6343c30386090f963a643d54d0f8cba518a1e2c5d3078a340a1dec3bd19ad34362e98eea9a0b0e74681ce9107b235da618c1ad036a3a2c28d43bd88fa12241de87a115db1e6c22a953b09e10ef62448aed08fa06d49678409020a0ef45b1c38700392bb624483bb070e11f427887990dde155c967889b880e16c22abc1af08ae146a23ec56d0ad611f453f448989de13b40da87a108c512062b6856b0ae2343432e96791dd511f653a84891a060e9c77b8557095e341431f8481075e0eec23e86030b221f440e997e68c7f5dc4375968a8aaf12249aa8d031dee1e1c2b8856d032a1e0c31f84f1270613b40d2858b2ee24b8428e87d11136155c6188c8b16c6) (ReplayFast.packedGroup 6 0x1ad43c381950f0615bcbe9921515c22d5c175832d077b19f4ab78c4a874f067c0c887c70fa21e3c0b583a70a9253442c584070346191c28b84cd08f90e9e0c887c70f9a0ef2160c2af03221f342b78a7a855f067c0c887c70f9a09043c8816b1aee1b6a0cfc24103221e440b5856d055e1bec0cf82c10fa2120453a8cbf074e11643058ecc8903064416087c7055e1bec1dec2410db605aa1d3c7d505b21e441de8cbf15b60bac63742c1833e0b642b6856f0ad634bc16083a718724c14a7692f8858315ac2b68191055e067c1608cc30ade34bc37d879102d6120457f949f27060eec26695e12f8e3b32240c56b0ada0bb45f743a78ad615b40c882af033e0b0466182df091e328a160c56d0ad615bc65f8d2e833f06442b6856f0ad60e9c697819f197e330a0cfc3a7032215b42b58481033e35143e2867d1a81067e1578489122a21ac4858845074e06443c7856d032a067c2b5848f19460b04625448f832215b42b587d3114d12061578489074e06440b586b50f0e15b40cf87830ad6229c3e287d31a8a1204651448982d61ad43c587830e1912063c7890b121a2114481875f05830c94196832916ee3184958968104f60b0461c43a7874e29d222cc4cd09a6341427843a7832232fcb2242af848206441d387d508b20aba1d3c191074e1e4c2b6856b1a861f2cbd188c088b30b641d387910ada1f3465283bd16020b9c5f843bd8202075cbe9812f2fea4e0a157c191055e0e9e2b6856f0ad634bc3e68d32855f0abc0c8816b0ada15ac6a1871b1c9d0abe0c8856d0f9a1f446a38cbf074e331a120c19108b21f543e387d10f9a0abc0b586a70f221ad43c3856d032a1e0c2b782411a6a326469983bd2fa61474240845b05b20b7ca2e8c34890315b42b78325065a0ca45b792b118b9116e3b0947318950ef62b7856d1a6234cc64c8d3502d61ad43c581950f06123c1de85e30e1624544358919065a0ca45b7833f18b90ef633f8eea8483064422c87c70fa21f34157816b0d4a169c3c9879104820ebc27892f92706180c0d2858b0a3a0ef422d839b1d99116e0b586b50f161e1c2b68783198e33146648c2715b60b943868eeb121a19d4b7844598ad656dc157c16b0d4a06443c9878f08aa0abc1de8a6708b206443c7816b0d4a0abc28b81ad0f2215bc2b584f119cd11660c8878f02d61a9415783c58a2e068c2c543bd8da605aa157c16b0da606440b5876d0f0e06543c1856f0ad60abc1de8567078a34ec68e86b50f961f4c69c8c9b067e394462f892710d6312c17582df15f258fc61b445588ba155c96743c58ade15ac69b8d3b0b56339c3238b70877b0abc0c8856f0fa21f541de94f32dc50ef60c8816b0eda1f443e685870faa0abc35285af0f2e1e4c3c785690aae4b3c2848409037e4b142d586470a9a05ac35a87870ada06740ca819f0f0615bc1de8afd1de219f457d8c9d19d22dcc69e832d05d6515a1dec56f1a46348468f8c9119b62d945798631065a0bac73d82a91cb50abe0c8816b0d4a16bc3c9878f0f2209042ab92cf08124a8a120d59508c506460b5819104820abc1e284590d4a1a8422a95b5075e0ef461884f0877b05ac2b685690ad6349466184d30d960ef476685e3090111560b584590d4a0abc2b483bd08aa122222cc2af15da116c2b4845888b70e2c1c483871d45116674f8cb11a1e3a642d88407259e06ec52d87aa878b15ac1e282412b6d0f16157816b078a3b74a3086a509d2116445292ce88b319847fd43c5855e05ac2b483c50376116422b97b915010f1620382af02d60ffc1e286a308b50f162b4816b055e0f141ff840708b70e242d843c58d4a145c0d681b1113a5ee2157ccd70483162412082af0a9229d2157c56f0322090453441918ade116c5a683c50ab2271c22d8191169a05ac35a82af0f3622ac2c781d90346075c4c194d90a2e1a9474f49838f1615b40ca819f0f0615bc247963b15ed22ae1578b4d078a116c0b5856d0ade152c3b8877313265c9a247c56d0ade32641758af6855f0f145a6845b02d615b42b7848f03b25f643b8877319ca4db49cc82af15ee034c4ca448f878a2d3422d816b0ada15a42b7848f1932260c2a58eb915b2101c2c786a10b62069c2ed8462891f2d342c483c5169a116c0b5856d0ade152c3b892eb17d50f162b783c508b629f21e2cb4d08b615bc57694fb138e05ac25781910df61b6c35086a50d461a4c742856d0ad215bc1e287ab011a35646a980bf091e22ac4218283050a0aec1958d550552355a1e2cb4d15da05ac25781910df61b6c35286a308b615bc97093550346075c28d8455078a29742f189ab01a62eba1e2c4af07892dc63188ef0969b116c66b499582d6378421795791b890dbe0a98747063d0c0e1818bec83232d342b7845b0ad606445b88b7515f23adc0b586d5060234ec2a1836f132a0cb464d8bed83aa0dd24cac45b169a3adc2b5856f16ea2be40c88b7102d61b5469d854306de12bc2b38e7286df15bc2b5816b0daa34ec35a87870f060c9414f876127ce249c61b886b06de0d1464d436f832a1e0c2b7856b06de0b6c5f64191969a15ac22d856f1d6e26540b586d50d9a5ebc74f8c9b03220d447374b7588b62d3475b816b0ade15ac5ba8b71132a1ad43c381950f061b5436697af1a763a7c64d819118be249c435891905ce2fb262fc7610a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x18b404681b70f3e06ec3cb81a903620ac43bb8e6d0066367c11e81831c120aac1848e4d0576207a019c0110986375425b8ed7056239b43ab95771c6216ec21e80331d7a56a4704848110565572019c011098637541588e6d004e10f43ab806d1b3623bc3fe8090802316ec1be836506d200cc70495a71d7a184c211823d1b3e009c495806d10de21e443a887b101623d42018dfd088e00446ea88a10c2602340ee8d5b06b204fc71895771dae1a6405e848b2e6a13ec24388250d86036436f95330ea21724ad1413f9076077434d80bb104a1f640f88e1a802302340ee8d5b06b20a84718869b104a17342e385cb0b923aa477495e71aea00bc00880bf027e1b0c36287af0e9a1d54a3888da806700cc5a68ed716c207b2019c6150b76356c04683591baa2d94495803303de38c25b2cdd50c2a16ec1c68d5b011a0d645c08e3100662d8497f403381761a6c014837d03ba21bc43c887510762094405803311ea386c14285c9117a036436186c502720c440e195f896c310bc7674b4d818e2d3421e84230872367c75e8ee10a02132cabf8b578b5612aa5a6c5bb169a02320f6c5bb011a07b45a6cb570732094496a92d711d22d325abc87311d62d3630a9319056239b20f6c1ef1c6202fc241869b0c2a1ad42dd838d06fa02340ee836906c63754270802925fe21bc43c88751076209440588f52fc6171c2e588bd01b235cc361973503da0aec0e186fb2b1630120f7c6150b760e341be808d03ba0a84abb8b811baa3b5c013806b125602f434c886f0fb24b5c41281ef29b92d2e2d38608963f401c1e58ffe960b15dca4a4b038d560a52580c7d1288d2bfe27194d509c105360a684990a2913ae27583c693170cf49a84981930225a4174898a95df184c20e863a8feb0d7c07a87f495cb11dca8740a5814a2c0c571846b15dd029657280a495fb06a40db812c915b06b418f44c5a836131445688c889ff160ca5684fe95f70d141b94af98f9e2bde17f837295e71ee4b174aed842208543884aeb8fa60dca570c7412ce92b7e1a697e095b71ec4b824ad985e20dc256ac6d50e4d2a06376872894fb465c8314a75a3ae3b148fc4a69886a10cc8024a67817e5f8a52fcfbf1f8610647e04a5b94b610c421e927e94b7490c21b9228938b1e84b9d82d4932b187420a499393263f747f084191fbd264e4c99195083e464a4c9c4312e19260e4c18bab180209b46404983970e5d3c5e84927885e4a92453c3d70862229a486c5bb0b6e16f494f48c3a4ea10c480f48c18f16191a455c5b70b7a4a62453d5d3012522968cc91bf0972419244ed347086e10bc7ff486b85d25822422cb0505ce32aa3eace3d04991efe3df938724b610ac80947bfa4ee408420f92688f1716943024787a3d247cc22491ec8f0716a43024761a5f24b0a3afd4432946551a38dc3690fa2197c3d5470b8dda0b4a365c5d307be182235dd4a1030d1ae69eb868883d707ac3ec46b7811a0d941b38b0903ca2c7a31fc02502c60252301c32b1885161e2e385f68aaf42c491c84b92511151e0e489ae891f0bcca2744898caa590a240c6150c7511f65aa8ce30a7a337a22dc59f0b3a116c2fa86b70d725d9222dc59f11ca238c43b88eb07221aec319445983be01ac3ec4455a98624421e2c0bd09761a6424643bd8292074c2a6818a8753069499b42c18d9616c20cfc3690cce1eaa0ced3d70d1d065614f93048323174c1df416b88b205ac0c88195033a14242c5858903461f3424786a5099a1b6a0cec19108b206542a49418832b06440b59579033906460c885710ada065452f419d8ae206442b6845926aa322c2c487d117b1065622c97fb08aa06440b587870ae206740ca87830ade067c2d38481091206940eb82c116c247fc5a542c188b214249aa819102d61ad43c38571033a06543c182c1092247fc65c8cbd18d62f7c56a42c188b214249aa819102d61ad43c38571033a06543c1856f1912342c575832d17be33f42a4858911861f4417583bd1a0d067e22c97fb0a124d540c8816b0f0e15c40ce81950f0615bc0cf86a30d4a0b046448b61075215241e242c182d61a8422c8d7705810ea66858cfd0d6a150c5ef832d15d65dcc684963f08b60b7c61742c182d61a8435286a30b561164284935503221ad43c38571033a06543c1863f09e24e0c0d681a50b22146c28b854d267256ec160854716a5067e2b78783032a06742b8878702d6064422c8489071612040d185091d3216c41d485490922067c23e8cce8a131f1c2a58588875315bc3c18195033a15c43c3816b03221164244848103ae06a49aa86b50ad21b6c3e685890a0214242a383a90c321eac3758cfd1912342c5ef8aea8a8f31dc66c8adf17be3332284c45903a606442b889c4891312040e981d703464d5435a8489091e152436d863f19fa32246858aeb17be2d82247c5170f1e1622244c54b25c51206970858b2ee21db424042c18582151c74e44598ae215ac0c88a6088ab06446818ecd2bce3442160c437085e364a157c1cf02590906151831e833f3a643df8518832306441608cbf055e15ac0cf84791485067e0c887910582598c0cf8cb104821e4c3c7816b074e12442d8840708a90e9e3e587c50db50b0666b82af833e06443ea87c70fa21f34120816b0ade0abc16083a719d231ec67584590903152436d445982d6) (ReplayFast.packedGroup 6 0x1c142db82a3019a4a2c25c8abd05ca2c9a088c03f0fc20c3405b821906da03441f1811105462e1c27586ff02c64f647eb870385762c8a37fc03f0fc20c3405b821901720f8c08882a3170e13ac1c3801d016a0db41e482a3005216dc37d8b2305ca2af406a84af09722014401885b0fba0ccc2fb874b0b8e1b6c35290fe822b16dc453411180521c142db96412046058c45340b9861a00a405b8705043216dc3f083c9007e0e1c0328019022a0e54437887910e24b5c3ff87dd0c7e17dc2cd85c701725fcc03d81110dfe0a8c89f91071212093ca5146ff970e43248618309045102e681180b91f8904561b680b70e0a086418687e107c2045444e827304a6021c04080850dfe10b4218901d2042408c7e68771054655cc18d8fd715d6395a37fc0b704320f8cb20913105460c6c8b38b87061243dc1308251170509ce20c84252025094e92d84312019045600c85b7079200fc1c397f300f604542e385f711ce20cc41c825304e644ba129c4191a9e44c208ac1110832108c1259276822349ac87a80b985462e1a05bc30d0fc20f841f183c9007e0e1c5ec927505460a6c1509299240642bc38185bd0dfe0db401484c3072e21bc43c92d710f6202c3ff80b705ca04540888b27003a02e412988c308325fcc933425380ca0f8c01f83870c7e407cbf9825324cd02e60ad80b901b52c9e066828909c2307c5758c3284a73b9c775806500f6094c89d40b780520e5c437887b25ae3b9c7758abd164e003405a80b70172057c0b1801d203e01f403d926722761064129c617080208a4113865504a52f661f19173061a0f8c1e48bd917be2fac2de869b215e00a426180bb27f60e5c17293ce97d74a64159920297bf0ac49014bd987c60c941b68bd904162e1c8814bd9807e016ca9889d6971b1e443d0868e96470c94591430d87c20f8c91b83e1171a4662129c30d044e094c9bc4baf861236441144b8d8fc20f8401f82190e0a48ec15182b322ae47741b68b8721d60aec2758b23971a5f841b98371272a1e3c3e981a316460c7c60b832b187913ae1c382cf05a206d408187a10bb61a8427585b108164b3a5c3c3870bbe4b0ca518b73045a08bc0818b75acba16c22cac02700d602443fb87ff25ae21e4113859507292dcea5192c3285a4c149f647e187c20f8c01f83872bfa2dcc3f0867f16ea082c11f910329464b0ca1693ed0ec24c1406686b117034e3ca6447e1abfa0f243369275244a59042f582b505460acc84e916723e602ec125901302c61f84939877117021094ab9925a970300a41ca88790ffe557c11f91308fc300a421d84bf0fc20e525bac3e307c257f433f923713b6092c4614b73a36a19fc8e2429d85e2075414e953096e31974b664b6fa52e4a643ab920296cb1bac2784095827602525b0c1c70a4a160a0ccc46b03312d3607f863c964f501c06b4a918dee58da454c2330e8a0c8a415c22f25cd207e15682a326091d863b093ec8f3f0ac412646b7882a13f472143d5803e0f522e5c6250a0e105227ece3d285a104227dc5072efd121e103939b00824aa21acc43722cd0c0e90684c323bd0bee37682fa83e318ec415937a83d704e4195816c83771f3c1814095838e1494bef94ad09f900ce4f582711475004604a8e3100220a846ea4011806639b40088ee1012a38c4abb8ed70f3e1e5c0d481b101a2059c25a818b05463bd43bc84df1c9500460f580951c62004474781b703761e5c0d481b106ce1e941b1941d09f507ae00895791d1d02560088e8f012a507404681a9036206dc0dd80950556393415d87a50f2e0ad43928ef5006639b43cf836706c63b843bc8759187e30941748b98812b00cc736808d03ba1e7c1b28797035206c41b383691baa02ec0f88ee10316059c1ac8e092b4e08fc11e8ebd1dde1dec6cf838100da1d6c0128095164e2c740f587f686b302341b283690b9507c66ea80bb00223a3c0198e6d011a0d6411e95792832382477a84af098e0c2434d8ed7050a210441e88a9105a36b40f884f71dde561c6a78ebc86b337540198e6d035206c46cf818702c60d640198e6d011a0d941b48487047e38242e5c30904a22c5a243cef51cda02343cf879706ce0da477787770eae2c5459381e516390d666ea80331cda367c0b181a90362061c04681b706ca06ec1b38363055a393409782bb15222c841738f1e812b01b40b48429012900ce0db81bb0f2e06a40d883670f4a0d8c15982b1054a121a008c0111dde09242e58e3106b23754019808b00223bbc11f8e0906ca06a40d883691cda061c0b183090d6e2c5a2e5c359036e06ec3cb81a903620d9c3d28363054613ee14c84879c9a04bc392891c86b30044777823f1c120ac473681b7037606a40d882ab1abe3932019c0111dde092c6cf401180223bd401982a31c6100ce0088ef5006638241ac882f107e0acc7368309011a06dc0dd81a903620ad41568dd51c9a02ec15d828086b300cc70480111dea07c41598e6c83e3185404681ef861236320f6c2bb1c9900ce0088ef5035206c401981ef03da08f415a818683df009c11e8d9e83db004477a82b5006639b41b483652b4e3af46ea80bb047a108c3098d9f00da058c04a87f70ff61ffc43d92f711e2100c06d8d9b2b9613dc257874b0aca3b82019c01105663bd2008c011096e3b5cabb8e310986375425e8ee10d6a)) (q (ReplayFast.packedGroup 6 0x237c47292d7259621dc0fa83e1079244c43f09013113a230a33fd277220a116c33f8387007e007438185b7022a0f242e385f711ca21dc47190212fe601ec52d96c325b5296e20c926891c710c4461c02707291c0e38183e124711f8601f83872fe11c0e3f0845b022a19dc2d983c90e06171c2fb88e311d60f8401f8387003a48940438e11243d1f8608a845b0cee1c0c2d983c90b8e17dc46f92d7259607d41f0912483eb094430a81f50012089a381c3e121d51bfe21b8fbe88b70f841f186ff0fc21c0c03e807b0d1657f422d927f2452564c92f84231815116e345807d00f6440c94b913b04a2116c60547e1807e2d8a381d5fd04461a2c52a46ff870e4fac130803f070e08b400e422394b640a452d8223202d116e21788c28447296c2179002822b04541f083e30792088c22d87e10e06490c884820b0dfe0aac15682a5053242ec94f920f22f200a46df470387c204541f1845b0fc2088c1e492370e062dc462e8c0d25020ab48dc4c0d885e19f41c8886f10f221cc41d880b0ffe23ac60682ab055a0a6485e921122f600a405d80db0c6e18e4195859f050931761059102981b19f48e8918d056a41a49898c0d223608f47f34b71854a0acc885820b23a11c0e1f183e1022a088c22d92370fc20f245b880b70e06082c87c842f0cfa0e4443a887311ea23ac36193110d36438c14d90ca8e0746e495f8703072221d443988f511d61b0c988869b231a0a6c8a54b7185560a9414c8b710cfa10bc1c8887311d64c4467a4b71a3ee42848b5875700521a6c9ff86c48fc31f842dd85b916e11f869219109121a082c15686fe88b704541f0820f08b616cc2db90ee88b704541078c5f08b608641f183e104460f2462e8b710fc200a41cb887910e61ffc4758c6d18de43f4872842f181a4c4c7e5823d218931be08a8219041e0f241f183e10446116c62f8c5d18da2dc43f08029072e21cc47588710fba0ab405b87032ac617d2636d0d7055a443262fc67f0cee43ea62ec20f19ea43ac87b91050eae10bc5bad7630c71116e1078219022a0f841f183c9054a0acc15880b72eda43448168b7521b2435c95f870308b65ca2606c1630125230e20e92208447230c606822327c6440c155821921a530364618c0d21da4f8c155976c981b083c91b48c391862dc65b8820b041e4674156924496e343b487882ad2ed9230e1119103220e086415690d28fc31f8410c88c321b20aac81c48c3856a0ab481642238416083c52f411587c20f8c1e488c3044608fc124824b022a082c107923714bf297c5b89299055a47125b8c4c3215d297e15591c4822b045488147e1a06a0ad4885411584320454bb68fbd0fc243042db8027072a5304617411585560ab49f1939d27923f2c08a90f0844708fc124824b0445230e1f083e3047e092412588c30447088c4c1c20f21ed230e01f823f181e092c1f188c314be317c4c18b710d1e1f2c60682ab041e092c12483e118ba31ae1078fc4981b08641f083e3016e5db43f08c8304d630324c1c24b007e0f8411f8c0f1186083c62f90eb041e3f14218898298bb43ac9ec80270229297e01f823f181e230c107824b07c23174320861d14be31844c14a5f94be10c420f90e698bb3174630c03f18bf016c613c2fd184d317601f805b0e2630f2607c38704c650b4130882b0f425b3425093ea844748a480b90f923ee44d410591b905560ab414c90a1250245ac0b18223294e22f2461c24b047e0f841f183c9246e440c80f913b118609442ca4c03981e300c1368c92987f1f2c0ce4c3d93f209ac5174c01914e300261cc7cb2d1e1a3a61bc5670ac630d628084e09867541c2b34c3196fe158a617c0272b5530162de93fa905716ac4154b23870e0ed4b27430da6ae0c345004713870e0ed438985b0914f09ac4fa47e19646083c86884311f790c361358a36816f1f8418680b7114e3012613c3452a61229e1f191b5238a229c4f3868b183e092c7f14c1f8862276a453c387041e434c2ef8b87169a4b0ca5188a72c7e0a2411793eb271e4aa260bc3472729301601f805a97e346d421791c697db4b4c0444bdfa616434a250c387076a04142504bd9847e098a5bac5bd0b6e4742593c69b0509128627884a10b612c8e8dc84311fcd229e1c385df16ea4b0a419d1b508623f8a381c6ff085e46e410790d08dff473c10790d684e71064211927684a709cc1294587885a5d52275c34515d507ce4eb82df13a502e693a858721ed02de05b870501720a0c1b682190fc200fc0f982b505462e1c27590570e0640ca0f9c0b70e0a02e41418219061a16dc3f083e3079242ccb2082a122ee1bfc94d8b87220e171c2fb88df259607cc11f913e8dff16dc21786ff072a009c81188a70bee238c47593131065229e2cd859d04fe20ce11e913e8dff21c443987dd11d6558c2fb4283822242cc158920682230ad41599070817302dc05c870502220a8c14d920682230c3401480d10e0a08642db87e107c60f240889177056e590405d828326c6092494d4283879221bc438883b0fba17dc2ce85c70506441c15c92c2822300a410c85b707920acc8a991f3170e43842e385f711be2394965887703e64d8c88f823f240902e606880b704320c343f083e107c60f2401f8387064a0db405c8111003a1bfc15b824b170e13ac02d868b2a62581237fc0b501a2) (q (ReplayFast.packedGroup 6 0x156c36c877c869b0e1c1c48ca286730ce464d4347868e0bf49ca42f98592081a09dc94505f204ea18cc7a104c50be617c935512a50be628e80170b520e1c1c583191276071c1ae89550fa60cdc4a184db09ea13e4a0285e30afa256456f834d05b2523c0d392e9040e377c17c894f10ae255a2bec4f5066e250c633821f285e0d140d3948e89f3071c31686452a22256227accbb2e150d7618c893b038e32ec4a5851d0c9e1ef42388583119e13e44ab87cf1976252c2b8838707160cdc4a1835d09b6236c36e834519260ddc4a081a50dca13d44a744f98f7a147418c893b038e32ec4a584710b06233c3278571070e0e2c19b894306ba136c46d86e10dbe25046ef894e89b70e241c5872d0e661cd44ac89510f920d34b43851a889f068c1ba43199976252c2b8851d05ee25041af97af12ae1ee4370963512aa193c2388349118e235c18c833712850d263dc857c86330e241c5872d0e6a384c4a842f783a20d1c56c413b928a136c3e9834b069224ec178831912ae136c1a482f7127224fc17683870716377c4a780f726aa254c3dc8cbb12960e24ad881a329b22544292813b234e46b4729844f10390d264a084f90632255c26d9367198224ec4a8834926aa254c3dc87d3291e4fdc0d3893925d2078ca8e8efe89f3250418c895709b64d544a987d312b20d14a48948f27ee24ec0e081a712724ca497488cb03c6211c807431985fe136c18c80170b5256c40d397c286331f4c32f83690b5e16b417c86ed2666324c0d181a5034e06aca6c870b285e1eac1a483190e91136e27c894109b61bb417c87cf0e4a324c1a68cc9199913e64aa84db09f2399449c44f9927e07644a980f505c239943e787bd069624e449d8ab51992253226dc78312ae255426d85ef127d136e4ab89551976252c26d84f903b2254a27cc94d12ae1edc2d78385071611c464f857d251a48f446584b7121e4a7438786db05b22b7a26dc9550f6e335c65d894b0c9e15c41c28387071607644a984db2e361ad402684f9129e377c65889412c2e24e227cc38907161b7c27c8ee72b8a331c4a84c9f8a6e147c49d8c9f12a1335e4a38017070a16a41c3805f0c0e3c021a7c1d1069e4e9a667c42324b933362d785870db533261c2838b0dae136a663c72d0a2533163c7837696830cac5a04cc187120e2c72c4c578fa64c7a19dc7c906765a1c62b4cbd8456093265dc669070e0e24058846499734a1491a84b7252932c61c3838b194b04042774ca38cba117264fc14929b1326e95893f89933073c074818a99270be41b946b98b4e17ec35c4c91828603940c5484b83964ca44259624991b0d141788aea99134b0ca3642f783aa1f4c17b9336990f150c5ad4c618cfa319a607c76f0ed21eaa5f0c32b2d252f5ebdd847e9793291413689f2914f229c5154035807e00d402f4b678fa658ca57bd4270d1d238691292790986427246fc3292a8914ce290853b0a662d9a389c53d038e507a377c7cd0e5104562818748816f14e42998be8806b02dc01a83e30f961a3c3d08721055a57ea05bc0b70dde00fc60780b7006a04543778713133200fc1f18387045a4b1400e88e101c2237a470c369007e238413380cb0f4e57ec09481be91bf069c72e4713807e043402d46ef990e00d42c3c7cf068a2bda273c6190c361eaa0fac5872eae10d47ff40b981ea0b94a864035816e045463089e7007e016c6448c61016e04540fa83e107c60e841c3964b13d219144f289eb13b614e401a96a5075e0ec432e89e12faa1a3ca3b86df0f22275c9f288cb1166517cb2d89d2806b276c32289eb2c9627941e483a10dde278436f964721ee49d491288cb0b8e16dc45980b928be139c46f80352ac91bbe1d783b50c821914b2583870e265f543779383093a4b4c2ae8c8d17922f5ca948be0991b5d44939853517a9322eb1589b69913092c0fa4c6198c202dc64481f5007e08fc6074c898cda321e05b81152f25320e14c8a909903266413889a0816f3204961803f070e2e5c17980b70596546a14ec6d12b7502de64092c307c600fc1c382f3053a4f9c05b951b171a17da640c03f0bbe4b0ca5181f5070e02a402d963f18ed0a76179829d03aa1e4499b4c7b84e228ba63bd38f0b62187c9544c6f86a2063a636c78f0d65317e14480ce98bb476421d8ff0989b1f0c3944b418f6614f4b494b31989a2d04598832d18c92d061938b40970351b492c8b80981b09c452a4c0b834e1e4c9544b87884646a25c0d2d904c52dc6ad3833d2a311b2636485b096c757b494b4a5b81c204ba2fbc5f713d123960e7978b025d17de5458271147107d62fb83e30d1600fc1c380b718c2016c0fa92a713d204542ef92c3170e2d34b2e8289170107d663083e30d1600fc02d85f7070e1c9c36682b505462e1c08a81f52f2603ec9c782671187069c09745f7807e016c2fb82f3258517de461823d007e303c2fb48c3807e016c0908129024e17dc1f083e3070e1c0c152822d04561aec00e8c6111860454472946d25b123963458eaf2eb219fc5e848e184ce4b7c3d093832d99230e1b485df04ba4d740648e750ec21f8647084608e070a94126467fa55e5b2a2fbc3e30d1600fca51811500b60bf4bc9445ba03612dc81141f58cfe1c0c0fa842f08b619dc1f1868b022a2f420fad0f708b619fc33b87030b6e04541e485c70bee) (ReplayFast.packedGroup 6 0x1ba42f0493f802e1d043a297d092733fc48fa816520dd24de0e381c51469237e186979291a32f8c5878bad2c562fa2455ca6f113731ec4ef4897945630344ed4887990226c243ec46b134d210e2de839688a7195422948218f9656223c1c7cf15f51a7e3cd87788b5f1ecca0d4197890a13940cb94248b5b4af47f245a98f321de22b8c8df28064f921bdc57106f515f604d824c89b711a426d445ba14a12dc83f43f783964c9a1fad40f0b010f3632a889687170ba4b1543898fa64e821c3c1e5201d0e1619593de86f719546d3434dade2232205fc69f017d09ce0e7818704a706b4097425187ea234209ec1b30f5504ee22d8ffe81e316f434d8a671086241c6b5401b8dda0b4200bc385002e251c00d82ad0566466409e91dc80370e2c1c28017245e0e2490f894724761a6407891dd003608fc89280bf22ae0a6409e91988037005c1c28389243e0e1c90b801b247209441a689511ba103c61c280172476006c12482a505620a6c1a28251233215f48419157128a0094ab4401780360e2401380f1002e47b412482b3054a0ac414d926924d646ac2be93cd212645942dc956712d5005e0788947002e0e2409d926b055a46ac4a9805a82770e24078801b004e022c49f85bd0276094c1cc413b8b7a03c449f838b0712498c34c83250036022c43c8875101623d472f9093055646ac6b297350d86499c3ab86fb24d21e0c1508253047e04ea09ec953277504ee5758645128a261c196832912ba0e9c4bf40bf817e0446184828525924dea078c01b084a2522030c3cb0892238c4438dfc80370e141c38389071604f4125823d0036498c927922f251249b40309136803704f4088824704960e141c383890036487c92491ed24d249ac92d85bb096e1d5c34c83cb085e4c1c1c8401b827a044411e824b070a0e1c00d923b24ae49e494d913f00c316ec13984490cfa4c4c9688be48037005c4a3813d0222091c12583850716094400d813b120a240443b88eb01e209cc1c883c900c2261407684e081e3094491c9225069a2bba00dc01b070a0e2c25784b3096e429c91a91dd0556060c0788953233104ee1c2813d0496094434c813b048e08f42d483872e6a1b0c37d86090f060f24336834d04e60e44437887310f623ac98a925524ee21f489e434da4721d5c8ee42518b7a16e491c413b822204f4123824b02760e141c4838b246e499c943929716de22ac94c8d9b096e5cdc4764111827a08f409d838907161ad415a82a30222499c9438beb227642bc8b980bd06124dec34f956c82230a8c15682b5048e08f412583850b520e2c088878315d625141a694a90f8a1b6434682510f422294b4485ad04d60b6c4ba434d855a04443c18aeb128a0d34151838707120dec4b989690f0e0ca4196896312b60e9e0a3831a86f70ab4088878315d625141a682a3074e1e443c7831d079a09ac1bd43cda64650bc9e081b505a50dee1c3838906f50e9e5758945069a0e1c1c4931f0d1a1e6c18e826b06f725e44be897706521e1a128c5af074e26444b5931f04a24fa45ef897a82230ad436a86d70e3233344a2811112d60dec98f826b12f5044615683850716229408883cd097225348fe43cd870a2562088c2ad129a04421bdc96b04e2263a09ec13b203e04f415682b31fc63fcc4a68fe3071240341c390070f062bac809834d0892260209ec389201a0e1c803813b203e0f3409e86fb06f61e0c809834d089225a21e6c387070a2c7c809437b870a3ffc1c5845b071240341c390070df61e0c1289013069a3f8c224898905561382128c2d905d213ac4a2413d870a3ffc81185bd0716116c80d83cd07124034361972926b223f44828fb7000a228443b82b1054212341c88ff31fae0fdc757827f047e3f3209dc385070e0e2c2f1825102765f34803901b06f63f8c09e872720461c1410c8970827b17142db82b505463edc7eb84b9017a33bc55e886f10e220ec3ee8ddd027a299a1e6c6990d3e408c1518fd686f7251c2d482ad05560dec2be93cd276a31ac4b5413b84a2092c11e8247113604ec15682ab0afa4f344b5857d279a24dc2db838707120e2c10790f5220a43cc87f91072066184c21186770b8a0f3434c88212e5104ee2f1868b128225bc33b96c3127204ec4af494184325d0a44dc247047a092c1c493c127d2093c09d837b128224e444d911906da447a49cc939238d226e2db86771212108c96b889a86f7178c4a38017070a0e1c17983e700c109462f1837b070a0e1c1c4838b242e487c9178fff0b8a092c11e8247247244948ee972d0cee09449f4824f02764ebc1b6869923320ab491d4251870a4494875820f04a225bc991895e92c347a41e6920286b7524c1e583d724a50bbe1af835b05dd254e192895292b325348ee495784a65d4490f841f1ffd25565f8919888775d7c21d921f08523ffa4a9c36d2a6225121d2c0bf072621bc43d88a10fb210041d2955892a31124912443b884210ec806494f8f6654924a3c94f2e32251a4a7c385070e3dfa4a6c32506da25144a5c7cf06e522b614382d1059e1e6445649438b7657ba4a0d1ab06da47b249fc38507120e2c90f84b724c524ee60b809a92730db4902470f8f321e3c39246e58f865a0a2d6c2d909d625820fbc5cd03ed15f61c2838b09f3429c91d90b309724a2a27ac7990eed136e290889286bb)))) (q (q (ReplayFast.packedGroup 6 0xa9414c87211b2e1ddc6d0823d2832571c31584c7073a158c35980cf279616c400e83b907dd36860d583551dca15cc0d985752b99365e14c82a5055a0aac1aa8ee50f3a06f40dc87950ae606ac0d987a30aea15e4969824b283208fc1bb8187098e022418285630d66033c16b8bf103fe00726b5c2ab06aa3b943ce81bd037215cc0d581b30f4615d42bc82ad054a0a646b58d97025a3684969824b283208fc0c384c70112158c35980cf16722fc26d0c7a703721e540d587a306ee1a3418293d305ad367e6e38dcf0846378a6cbc2a503560aac6b582990f2a0ddc0dc857703561e8c2bc812d060a0b5c9f68d9387d24f6a6b5c2a503660ab415581ab05fe35ac0c38d9306aa3b943d3879d037a15cc2ba823f2552237c9e385629b270ab415282ff055635ac1aa8ee50aea06ac0d981870ae61e543ce8d289ad71e9c0de823d2552092c3ca8d6a9b230d54772879d0f2a15cc2ba8d289b1b0f240c88d5f9abe3ab26bbd56b1bed2bc61aa8af11dc935d61aa8ee509a63a4a6b8d5791ae135262de8757087a366c2408d489ae70d54abc8ee49ad71a3446f4d619ad600a40118d609ad7371c0108d709acb15dc2bc85d3078d358e1b68e7094d706f40dc81ab036629aa6afcd79079e3a4a6add38d1d4d35662ea86069aaf08f49544d558b4a51320c8c5770af206426a9c0292b91352e09380629a8f15dc2ba8e27271a3aea679c5770aea38e49c68ede96a31b142cf931895272a4c5a84b35a5fe00a46fc4a6b9c9a35e408b8dd88a4f389c71584491c49106e535853515050d561aa835306a2351a1aac3550a3a06ac0d9841b2a26351a20dc79d0f2a5b3a1aac527083614740d581b306aa2cd2528ca590a4629423bdc01300bd106e20d85730aea33cc6768cf70a52337a1aac51d0f3a1e542ba857906aa03bc3bd940125a650647498edb1a963b02679cd530a6a147c6794d5399c6148c66e4d47883615cc2ba8b5919ee33b42988b5a96b3350c5af852316b1350e292853d19e5149e20d85750a4e35066a085372e4935065ac851f16a925be1f7839c883725bc20d8ec092df4c244b74d3f805e00c4a5f4b3586aa062a20dc41b1da525be2ba8579268a3bcc21f8da28a4f15cc2ba896f16d22d6c2938b7692df15cc2ba95a112de337a594cd390e492a4e5948b3485533c14549832915290656154819492bf324c6854197924a218449088b3032d21b6194886c889f0bc4227969b05a61e3c4af4d3d8026020c02d81292ea5090615982409a7703b46864d398d9a16c2662c7c50c8a33143464d3786c61f4c3544d35a946510a699c69b0b721d5c30a86c511fa34c696b883b175d349e05580af01c5122e05e84b90915245e2de84bd08721d5498389169a4b1bac39248838b9a220a691c49109dd34865b7812c808f011c7b94d1f8bfe16c268ec1cf1846061a68dc0af00393466179943a9a2708cc2d8400ba94611841e140018002002c06c488391060eaa246c0bd09192cf67d0923907b249da59cc5d50ba6012c00e4b19927e340c0aa425b8caa096a244cb1916422ce42448b3c970b1ec431894e08d8716f43619729120a11d45c24d118f421e4c3914d0f8a92163c0d294e6987f0d5c0c747198baa1c6497997b90c4e16c22ebc5d72f21005e00b8c3e96e3005c5b848e5802e239263bc01718ed1b2600b86c88d73005c35c4d0b802e536a684c017263920ae00b882a9a0f005cbf442c1802e0b02682c0172fe5340e00b8e98881b005c2064881802e22020a8c01702a11aee00b86ba833b005c0ce4d01802e5e2267ec017294133c600b8e3e99d3005cbd84ce7802e5eda672c01728c9335e00b977c999b005cbe84ccb802e5f52664c0172ddd331e00b97329953005c6544cc5802e5ada661c0171d3d330600b8f889977005caa14cb1802e532264fc0172a35326e00b946e81c7005c0714c93802e4e3a640c01729ed31ee00b94ba98d7005c9f94c2f802e4f5a606c01725cd2fc600b93a28eff005c3bf4beb802e4dba09ac01702692fa600b933a8207005c0814b6f802e4b125a7c017258d007600b801c8b63005c2d84b1fa5b213f480896a095571ab428184ac926b23d497b937291e32aac3aa87fb0ffe23d447886c50b3e24d256cc42b087a439a4aec7cb12b9238e1be88e3004e50da411c0bb0d36208a4c8c6010dd63ad24c7c1b501d204ba4c4c79b0d1d04f60d8813c8ae31ed42b84977838e25da4a7c1c7129d2046172881092e71ee44b942518a5a0942030c5bb00c10d0e1a19396930f10c461749858422358a4c0d3572f1d25fe3e78c928a8f07342a3471b8ae61c6a4bec6e72f3105ae0b58e2892f705ac768469d802e4faa2b6c56d0d3925e61af95f682370b8408d49778f6652d24bac5a72d3125ce172941091e715bc479427d83be09f24b8c6f1261d25be2a0974a92d7070c994496982865b62424d42d2695095e0b58e6682831b8407a83610ada05040d095f71092095c16149638b22158a4afc1a506e916163d9858490370404bcb45af903616ba4aec60126910ea616882cf0f220ea2469c31b0346331418e45af838e14f446985ae92b712bca0c88a4889f1e643c88335089e0c7a4acc01727b9254e334925892a300a42de9566929b594c6d295329293060c43f4275806217341068274928f166c6c1494599962d3c2988cc29283) (q (ReplayFast.packedGroup 6 0x6442f180f900ae013405e869925f65cd4b9e893509165ca40e1875125dd0186246806103ce15a43a8815d057d15a615d85bd09ae00a4261839710ea23d4362859f25e10afe1aa8ee50ae615d43a58757013e0d442b141e783ba0aec2de84d70052130c1cb887511ea21e4405886f107603e476985690d36301405d8e1b117a0afc14286c503860d7c0f3815928f6238c71b885482bb0aec2de84d70052130c1cb8879101621bc45088750322178c07c8057009a02f434c92fb2e7a122cb94893502ba4bba030c48d00c11b0e2cf86c480c30aec2de84d70052130c1cb887511ea21e4405886f10761ad42bc80570322579c76984251d5a01843f99429057257446a3958d0beb35dc703448d857616f426b802909860e5c43c87ff2b55064607c82bb00523bb42db81911d6621e443a8873101623d4475870707e65634984848d04261b0c35a84c3084a17d2361c2bb0b6e3b4c3d186c31c023c223d1ce19055a37ea246c70726120fcc76982bb00523bb40c88eb310e623ac2db9775091a3c2470c86c38cea4c4a246ceed1b2a5dd4a5f87072612563415d802903223acc43988eb0b6e03e424685f58bea17bc77993131c1917d638393091da60aec0148eed03223acc43887dd0b6e37ac26b85f50d8619d434d8cf28e0f3b0476982bb00523bb40c88eb310f2202c43787db1bd603e426b8057041e52fc6f98d9508920eac000810d172d17e615d8ed3086210bc98495c71b5503e607c84d7057600a40c8839325fe12e42ccc3551dca3be46a88eda81f303e40c8c2bb1da610c40c840f981a206f40dc8795035606cc3d180f90b321bec77c82ad05460acc0978d8f1c99166643887dd09ae0aec2cc8eed1bd64e4a2cccbd309ae2ee430085791da615cc5e340f989ae3b4c2b985790bf22ee407c85990c022f1a2ccc6b501a21e9c0de879503563bcc11f824925520ddc0fb85fd11bd07de3ce8605278e0d547728573035606cc2ba824b0492573207cc5f9057616f443988eb09ae03e42cd85bf0b3a18dcb94866d0df6181207cc2bb0b7a21cc4758ed301f2167c33e863681f318b415d85bd0d6a21e4405887511ea135c2fc842510e21f742cc8ead098621bc96587db0ad25ca436286fb0f5e1d3438386130c1e185440e87f31d0e07dc990836101f21b8446d88b509c920763d387950d1a4f4a3f9cded2b1a379a383c87311d621bc76982bb06fa15cc2bc8637104a259c238896c8bf3135c43887dd0b323ab415d85bd1da623147764599857616f476980572b7e00fc6b285bf110a3bb226bc2bb1da6015c2bb857907920f2c9508eac891b0aec25b85b719de21e443a880b11ea109615d84c3005203441c683551dca15cc2ba848325f65cd427095de87f700f4a2542bb85763b4a177d4fd14ad0aee177824b1d26015c17795ad1d5a15e42ba92d31d8211246d182bb1d2615cc2bc8cd300ae55543d3879526821a3c66a42ef9d26015caaa8eed1bd61e9c3ca86872b5a0bbc1aa85750af2391c77c8ead1db63bcc769837f0d3219d472a8ec12b1a571c2078e0d1b4618345ae88e91c750ee62d3860686eb173441242ef9ae63a4a15ec1cb0dbe22ea15dc5750af210dc20f8ef325a63b020c8cda30aea15e420c8df4831b4e041f441378aee15d4695409f9cd655ac70e40578772027c09b805707721e543d187250322063453541918f460ee43ca80570e4a35e409b81b90f2a06ac3d19337123a085c1698a9f0536358a0c6c1b90f2a06ac3d182a10562363a09bc3b9037206ac099409f837a06e40d581b31c99015e1dc81bd037206ac0d98e4d026e0d547728d51077206e40d587a3056a0a8c09582d31c6a35e46ec8edb14d6008402b83c9031a3a4c25c809f05762ae20c6c1372831015e1dc80571dda29ac1aa8ee51aa23b6c6ec81ab037204ac09b81910736357c74984b915ad04de6bc83b9037a06e40d581b31c9a0d547728d51026e3b6a0c4c2e9166504de02b8eed06aa3b942698d8d09ae35841dc84af026e00bc1088dd914d602f4ac7413787720d5477284d709a6358402b8eed1b1a35d4257809f870615d42bc8dd914d652fc05e8abd006203642cc85970b2616ec4008ef30fb622843ec92d3075612341fd8ec080af0ee42f18c11084a35d41dc85e3182210941aa8ee500ae55e47204057835606e41dc85e3031a04ac6088425026e26141aa8ee51aa2015ca0c8e8c80af062410a85e31822045c69f802100ae1fbc97b83551dca15cc2ba80bd01aa027c0ab85b30ac21dc4779413787920e6c749409f817a0e0c08b8189042a34fc01081dd1bd60d5477287950ae606ac2ba80570fd21fbc3f992cb0fb24bdc42688e71bfe576c04f80d505de17e415e82df02ae04dc3838561103a1dcc1ba8aca930b0ee42f18c11084a0d546b88ee4884b06241aa8ee51aa235e40de81b9035606cc7268edb130a5a7a1dcc3b91d2635ac77685b71b22092c15582a50772368c2bc857525a635846088e711af23b041ed842500da0e5443c87ff0c7d364615282ad1b2e06ac15581b3030e36426cbc2a5055a1e743ca877706aa3b942b985750aba158c1dc82ab0aee15d46cb938d054613826cbc157095e15d42bc9345077235ac6088eed1c6a35e47498ef31d8202ec1ed84231aa50ee60dc81ab055604b46b583551dca1e9c3ce87950ae606cc3d18575055a) (ReplayFast.packedGroup 6 0x69ca464d53a3de462226dca1709b628ca4a7c139129d354696c8eae989b34dc3cc8c4c92ff0bc44bf8aeb27a535263e28cd70eed339e0d781a719ce061a17cc5dd05f1351e3e28cc70d1134fe73194189a7b462469e8f688597078c04681f70596139c2d84d3d822e41c269bc6d51a5f1f0c3bb4d2b840e33f408181849a5300546804bd78b7610bc5eb891088db11b45164cf3835e33be0d3818a99ab06040bc8184913f227c23f4cd38fa64fda640c3f1078531ee8f28f65079e4762616c5b71d35304609481210a4d303e094812103092e8e01785c717452d76640832096b333a475a4b19851a0072581ccfd03092bc6062801c922700e4489480796de201a56bc1510a2d2b2e681851295731e443d0868c953f00949ba87fd2bad29ae3ad8759250527ce4ff826b14692616a9795a685830b0404f496d810a020415f49678dc220724a8c299054a5ac249ac60b1cca237a499d5ab08b21fda47dd24b23e643dc1bf82b3048e0ac4124823b053607742e692792026427493b913122ce01ac01285b90c2a02ec34d938a91cf27cc514826b13b1024e0128e690125239600a80130bf62c62471c2fb0c12174424741f18c2a07c2462d26d22ce44c48f980bf24b522d61b2893f032122160a5801c8f47047409185270f46026c0b981e8909b0b741758c2c903b079417192e48fe7069ca3447ab86ce03fc0c247a79e0e53b23a1c0e10d39113e4409516866b101c3a194c508c908de1438335089d053e11b814f28fd1e8e2938c9b013504de2a181368f3b011402081848f2b06bc9a192bb0cc2118a3bfc4c92f0d122e34c848a88ab008c21884548eeb4f54aa384a88e3f16f4a054719898622f49b888428e0f05cc0c246ab8d561c1c85584bd21011c1e25884b321151aae85490b88d531b4c63b45f981624d9205cc7b92c364bb405c45f58106061202bc0571a6d011e02b80468baf015ca5b459980ae1c622bcc0570bad15de02b8d3c89cf015c273457580ae303a2b9c05711c915b602b8b02833f015c0cf456980ae5efa293c0572d51135e02b86a8891b015cbdc442580ae50c2200c05711f50d5602b97d6857f015c98042bb80ae4e220fbc0570d55032602b80c883db015c63d41e980ae4e420f3c057276106fe02b877e837b015c38f41b980ae4bca0d9c05725f906ae02b93248183015c060419180ae1eaa0c2c057037d04de3d7964881f309ac518409f99d21c92006c00d000a0242030cb7916b1015e2bc805700c2027c3ba95e71d5a018404f81370576009c76983cb26c621cc47580f9030a36ec14d82a31b8235246f2418581f20a8471a40f9830a0aec04f8027026e3b4c1e5936310de20ec030877500ae06f40dc81ab0366299c15c942901f20aac0f68df2830b01846ec83551dca575476d4137826e3bca0aec59b080104de2bc857525a6015c030809f0eea579c76981371d8211247564137813e3b4c15d84310af2292a04fc09f1b4612bc03083551dca15cc2ba8d5d1bb1027e04f8da281f301846ec409f80c20aec04f85bb0b7a03e41258de281f3092c6bf409f813e0184608409f813e015c1fd87a7037a355a04fc57900ae579c030813701f2027c6e4413780c236c404fc2b5013d03e603085cd049608f412380f902ba027c6f28de31b6e3704699813682bb01841aa8ee51aa20ad46e940f9848e08f4ae3806101f20a8c15a8dbb1b9e36dc05f8dc081f3091c11e824b2b8e018415d838d06fa027c6cf8de31b6e37949d48dc0813f0d5477281830f3a1e542b985750496091c69440618576027c25c84d701f217e405e8d532b8e01840b18da280c301841598e7080c30aec014809f017a12e426b80f90bf20e4c43c880b01b2043443795c707e601841be80571c3236bc22c802b00b503e60308ef905763b4c07c842f08621064765824b1b3103e676082bb013e12e401484d7072621bc41d87db032215e402b95e71da63ab4ad28df328520ae45338e0e813f1664030ced30576027c030842f083217e407c8d46813f0aec2de84d70052130c1cb887511ea21e440586b50849018603082bb0b7a135c01484c3072e21bc43d87db0d6a15e402b81912bce03447698575013e03e46798e2525a6351c0f395a50bea37a430f85d50b621a4cb9486fb03ed03e615d85bd09ae00a4261839710ea23d443c880b10de20ec0c885e301f2015c02685730aee15d434d8c050176254470d88bd050a5ca4362835f1b66070c3d7856d25de25dc697409f90f61f6c2bc80570322579c26b8ed30aee15d413d938d19e63a9c9698d4703ce56942fa8def0c3e50a42ea828b0b61018615d85bd09ae00a4261839710de21ec2bc80570322579c2bb857500c2057404f81df0c2a06140f395c7273d079e76985770aea351c5f285270892356a0c2c2bb0b7a135c01484c3072e21d447a886f107606442f180f906fa1a6c60280bb1c365ca436288250f5e07a4499409f80c20aec2de84d70052130c1cb887511ea21e4405886f10760d5404f869b180a02ec45e82850d8a070ca65409f82ba0aec2de84d70052130c1cb887511ea21bc43d87db0af2015c0c895e71da617d4ac68d470c26027c362859d1d5a112420080090755027e0ae80610576135c26183551dca1d5c04f8af102ae06146c38d5282bb0aec2de84d70052130c1cb887511ea21e4405886f1142))) (q (ReplayFast.packedGroup 6 0x261a68bc21923ed318e7ce821b2521304e7b5821b241114162b385630a0a1382449cd451a2e304c4498c629b674c3431a484da376465421c91b68e573abc4268db30e56471a5ffcaa317fe10d47ee4e6d89ae13c2735cd2d16f614fc5b44e69884646b2733d0d3041a3d7272ed1cb233610bc8db4ba785ce0aa45d34dbb841602326b3c08d041a359a58ec68d0cb2310a574cb1d165d2b8e3ab91bc958736ec5ea4a9795c62b0c5748c67152d392e617868c965317ec5944e1f9c3e525c98a4db3a3323f8c8e391ab0b76009c31b94971c3d310e2fd87cb18852ca63e58ab90d1a19645944c498f961c92283c50725a531162fd86850c82310e6748b288ad301842b447238f961c8a5fec64116b11bce5a282e3164112268c6821b1ead0f3662286f309120cac3d981c717fa0f34624449582021254a4f4b1dadaa310a58bcb1d162d2e96866820f231912563d2849496fb2df472e42df97362e2c16f8ba497ff2a8c8cd4aa7954e2b425d3c2e71c962b12556cdb315592c76135832d064e2ffa58bc26b162e0ca458e481d8dc21ebc40e4b7d96fa0cb41938ba69cbb2c54bb58b0a9a5b15042a28d2c98ff0a3418d4c09851e0c7253aca75125a302463f4e5b838a1ed267fc7330f6b1ed467f4bb1a3da481421191dc83eb07d480e9273086248d253acbcf17ee2c4453a8bb0981309ac6044a75865a29d272cc03506b5395e2b3843a9cab340c359450b8a16158a564cac92b4d314e1938c529beb30bc6fa4e53aeee38320a6c51d00c205347234e51810608e2621cc43166e0cac6424da7a51e369c91886aa9c8f15eca808e469c9f1b4c6654aab9556138a723ce4708f9392e1938a989c8f14d429b8b5e869b1ecc1a685829c871474b3480609c67340c6178190960b2c140c846b98f961ae24bbc32b12ed378635280ce9a83197cba0472199d21c843b2819098731d5c7cb41478292051a55ac601171a5e72406c60118711cee39d81908e93039400e4147836204f40a387488f0303dc0e58ab501a61e044064d35898612ec8ed4ced8f323782650c0e10039323e8f98f6907a647a263cc6a7185d301e2dd97630c6d2fbe0f1820303cf02340f343bf9f0e528ca9583be95bb34d45484ac79c662b1c1748adc9797433c10a8f588a2b054428a4bb7835a02240814bab82a2228a5c9c0191c892a9e5db82e118491bce63a8c8f184a32842298c068a671ecca1042dd954e2ec416e8b928a5714cc6768cdf0a562d6a299c5331a8115a65f7852f16210f4624686da86b7524c1ad921707a248da24ac5692f9616c2082c1050929147e379851e95475d6c8db84311fc923465ea8bab17a62a8c5e587af28690e2e67188d118f22d54670838b19bd39065e98aa3172251ac5e74e3f96262c1c16f8b0a9c735cbc71c83dd07b2467271dd74905a92f5e1ec8bd69c733d641eb8f5e88ff107423f4e3782062dbc1824ba3842a2e8a71ac41f08fd22262d386da88ff112423f888917c9227ead28449113d38ce17682e718e5088630b807308920884ad24e3196de0074060812e9c57412c8899129180a450a714c031005e4372713c4131d5d38961b385b11b2207dcb444e1da0d63fa270ccb91179e2a8c05c8bd29c27384c7f74c838dae0e6a085c6f70216320c16a4e119c22484a709c42b256d38468f09077180a4552707c4e10a024d4a5fdc0ed07352e665cc8bb705be2fea555caab09c12a661548a989c1b1f143bb4e0b87b24d3a564cae127852adea9a8eb4928b01844a2484dab36213455b8ac8909b2134acc4e0985da0b944e94e0783ee3332700cd9105a537fe6c8945c918706d44614dfdad3a27fa6fdd4e325d137de6c882d6966b130c59a4df58c5616c224ac49509dd0ede1db84a11f5137ceb8785629bdf1d143a08d1e9bdb4f6ca954deb802206426f4c2d11239379e3db87109a9b1ee43d78d4c9bcb138427c89a89bc7123426b84e09b4b1e843c9872486cb174cbe541ab86ca06440d58da49bc318ac4404ddf81ce0072191c741064537768cc91b507b23d726ebc7991bad1c8667487209bb314f4b7a4dd78c5636423a4c4e70e91375667488209b9b00446e64dd389ae4e924c4c78f13112c6e0308b1b181215146094dd1842e082c79b4dcf8f3a08026e6cd91032136be1b48263255201046d74dc98082081a694c0131a51371e071812c9b8b0b5414b82d68f832ea43e08bbe9b6f36dc4cc4dc18cbe0da43e58ce9032136ee5868c67173d36de16e89d29b670b745cc4db1806a0f9a6d7c1e7040d36ae4f586bd13d12906a208a409b5312fc3554da78d56130c9474da58e8216c2582cb050de616c2291c4c32045147e1da85e08837106c28f852314e5368e0e589a09b43340cb464c1d81924e92426c84d1839367eb6490989b333ec47dd84231f6530761728c1c9b2f365c6cc84bf098246826ccd19b098647326cbd05d20be12f48334d958986130491a4d918dea1bc42d84d8f9a06054428c4d8da68258026c3c625032135fe30f85b09af3128c00e4d77819e1a726baca111362547c5424c7badb6547a1e5cc7b1aea3d8c1e58f609aeb0f4c1ec91d49ae7086c616412b834e06d43a1812a9ae32fa469b456d8ada0ada6b5cf5722fe0f3c8c04d65839e061a6b1d3f501b5358600881849abf0a84b6e4d5d99d21c8a6add01f2d2e3ffa6abc37106e6) (q (ReplayFast.packedGroup 6 0x332c6f18e568a570c146c8852a8e5736c403145f99c86294a295c30526b62e5c71b8e3a8947391c6968b6888db020c031935b08da555402d8039295e00f497484eb08322ad45c68ce5123a190420991b51fc6107c8d5446d89d6018c55a80830c824d6c11f8b9700b65034a57803f08260f9c23686850d0617f4712891c88db264c20cc8a713b50cfe1768a3884ff4c140fd96608473227491c9021086249da041ccc50105032e065842f170d032e8d784192375020e345846d0bfa2ae4bbb80cb05420ac411c805902460474070965f003a5f145ee8e85049a01fc04187a919ba0afa11cc68b08da032c15582b115d60a843008ab900b6004c01d80392bea247411c827f277205cc0bd8e4c84ff03bc04d42398d1611b430080cb05560ac457582a11572016cafa94af07ca093433692d90e55032e345846d0bfa5ddc11c964b00b209fc065823d048e0cfc14c81290242128c742801d19223a1404d44a38ace026467e801d0aba033c28084a31be90cfe065824704fe2ae434585f907f608e4247846d184e0f8ca4f80592c960f942fe86012eee1c6c2b382471b96026c6828bdd1b1e129c19f8dfd12b6155cb59842f1851032e13f8ab90d1617e41fd8239091e11b4613964b07ca1804065824d064a0a941a882b30ace14ac6fe8d971852249c498452b8a0a37f2065c27f15721a2c2fc83fb0472123c2368c2707c6527c02c964b07ca17f4bbb823b0a5604a415686bb0ace37f427c884d1b1e129c5678019019616ac4a8484d8c522eac5b8452bac961a2c2fe860111864d9438d856725b23abc6c78c290a56470a38dc1cf2796201a13fcab90d1617e41fd8239091e11b41f1949f00b2592c1f285fd07925ddc38d823d04fe0ab43698df500fa336a1c9c0291bf20e4a19fd1dd16fa466410590ea84ff091c11e833f053213849a9827f1bea126c6f984118132007213fc4e126a612bc086866d1a0a01f4707957f186e02d4208860d02ae111c01bc27f006e16ec55e884d085e301a426d05320de410469990a4806f0df47088e2b03be213481b905b217e423c34d85bd006e220a426cabd01ae165c2de88011a6245f213fc27f109a229406b904d211634cc81e48a5900220143ed88eb2fba43c4ae0921a909b447486d906d23aa45348f181df01ae0dfc2e6869b0b7250aa13fd1e12112491c894915b0d3609fc68a471b895e2ae434585f907f608e4247846d184e0164b2583e50bfa18041e497770cda1c6c15682b30da609342d893c30c1a08d4757801d100e30a46188a75029a472c603919a8e372ae434585f907f608e4247846d00b2592c1f285fd26a61384426824d0e3604a435d8c33003a08d46f985b0909b1a2c23683e509c208e49a9964b0bfa5ddc11d8351109a37cc6fa484d986e4d4a11cc68b0bf211b43008ab92eee016c009823905320a94afa83050fa64fe447c948f0cb2068c04d96b08a0b48d491d84c1210508e6345846d15720f8c02d80132a2e52bc01d85f907f60f942fe8601009a0b5411c823d048e2bac48e8505109a1b6c35288a51bf9213615b84a915d1141634585e32eee0cfc3698c2f1bea1a343e8891d01364d142a883911c322f7c6004391909a397219fc4e1056e55d4783938c84731a2c2fc83fb00b600ec55c82d508da0f8c0099517295e00ac1f285fd0c020f24bbb804d04721f44a238e8326aa1644346891d03461964617833f0aca104cb848390867f59bc3698975056e0c9445388d084731a2c2fc83fb00b600ec55c82d508da0f8c009802b07ca17f430083c90a0a0e4415986db0d4a093457585ab123a08e4b3788a5067e0e2a1c8cc1b049a0c941a288fb123a41948cc91c71fc6472488c85bb0721306e11d871b15d62ba627c8dfc8a0b1a2c2fc83fb00b600ec55c82d508da0f942fe86010cda12bc28282b30da6093457593c3123a41948cc91c7183646aa282c05b007200ec27184e10e3609341a8834503b624742828e4c8e3708ec15b9575046659822fcc68b08da0f941f185fd0c022ae4bbb871b0cbe34a462b85f91962016c00c80fb293e3a1ca14882b26464ba42d8823d047608ac04e81af034e230c1489509019e0b64156849b0946105c7578a0d15d22bca743c2f3193d3a16b55852719bb1e5c3464cdb900e026a5aac7d326fd15de03f857695e70d7c66f8cdb16aa33745798ce09cf71d0c4614dfd987a277a61dc4e109c61544256446d8d16018c73d805f0056018c3458e6107f6238c6138e732bce55540868b4b185e1a343e88c3b08da37f414c8127055a2764b518e849bfb46d4b5188e688db018c1fd88e32bce55540318c2700be00ac61d810d1bfa0a6409382ad11ce11b4742d277244a23ec8b3909d245a49e4470869b017600a43ab954c9bfb46d423688e6987730ec87b88fb04160db44eb4c3b971e30ecb51446d88da09ac6fe4c3b987611b62368a349cf71f2c1808b1c987730ec17494ee9ce71974bc14e618cbe37b6694805e95872b0c5e74de18d4e378262ec2f50e15146e6d68e6114cd146608182d2886b146c28c84c70acd10b662e8435085a3fb22c1c4412d8a160a6d4cded0c112ba657494b89b0b361431a44b5896a36a4919484d909a10b4219919e9ce3137ca0c4bad9b220b52552cbe7175a0bac5524e078f961a0c70349878d061a142ea8e24872310c426183912982) (ReplayFast.packedGroup 6 0x16cbfe958100b600e401e801726aa01341a587931a52118c1788c06976700fc02d8039007a005c46f823d04c12ac63d08dd6955f00a4a044a9b95362abc558826b159920464088baa9737147c5f446abab0205cc0bd85d6896b369c35584c109692a063e68a80955f09c455745ada57a16b45cd84211fbd2ad655a8bb297a336646cf842b087a41f257fc4e109c62bfc280959696372c6c8918bd10bda2f4a68ac5631c0514362e5850c99fb29d420a4ce195fe13842d58407095918963108625037a1e2a600d35b1802104a655cda52cf91cee3e4873a986b30d42714c01806a53cc46f4a758c42361a286c50d09b9297652e8a5285270a4c16b48f1898223c252ed34114a925f64f2847713cd1c864be8c930e411e0e062971688e337cc270433b90d6528a01fc33b00b600f49ad84712ffa29741a2824d007e1e0c14c8b84807f11c43df803e87530bc41d44a5d80b600f49ad8471007e005c46f8b810f7d260e809925b085249ca238c33b04920e74bfe955514ba005c026935b00b62e5c53a8039130632ac7318c0117560de41d484709957005c19d97fd073a555452e824926b6016c01c898314ea2e5c0268c0105fe0bc49aa8c0788e22eaa4c1c45f180e118a238c81108e2260c93a4c07aae65b444ca433b8676018a5cdd2bd1fb92e0e5cd826f17052ad62f98ab519552ece55a8bb2977323445dc86468e571f0c3bc433b806a1cac19d8c07007e3abc3c1c34506e60dc41268793034e118c96c472b980e0cec00b8adf0f0623043954c07980e08e401f4c89a3ea40540b1909e957f0b9c16d8abe97731b543e1809e86770cec1528299007e4d6c5cb87031d5e2e165c08bf286772ee417f803f002e0cea5b8cb8514dd0cee02d803926b600d41b1833a88e311c4b004811978e20445b8433b87ce59f430288c108c61744722857508750ce61b7833b0672158a5dccc07002e00fc01a8eaf11be53cc96c870295f73224a794ac7a03a058c8564aada74a13e2554c553031d0ea667283a90f220a6c1b94975955a2a9a435c22f12e911b61a98c4c814b1bb464f403f814a5554236803f002e57f45cb8bb513cd21164228aa9158e2eca422c86b108923462d28606814b11b4052879315f6005c01f846d014a2ee42e788d0977300d400b83e717712346b3e8da50566567469c40a5802e11b4468872b006a0de40268b9700b61e0c302803b0072174416a80a497730d6c5dc4ac984762b2266fc2b1054231a41264cdda9e64b6266dd5eb002e30aa601d237215e130c94c4b8998062e22236c46d002e0bfc44b4cb7a8524b0c1f3446d88da018a634cc692b4d2fce71e836f2b4d11b6236803f002e2fca65ac20f27b12fceaaa95fd14a92e5684e901302c647ca5b8cb9517e651ac554446d854a0a6415588d105e20ab49b5803f049a00d41e48017009a2e5c02d846d16e234a4b3e83e696e32eac5068b71134911b601a804d08da390410790df21fa43a48638fc3196a40c2489c6b3198511b601c846d29e6244c2318e3d2b4e52c46614a9f82c62a7a65ac1630e3131a61b78416962f169c30244b189624a2a1e6cb1707992ee65dc8c6904e232d2620d5bd0c0d30261968c40807f00fc00b8c090f06225a53ac23f14e9324646f8c9318574d6c9db8d0111bd306e1388a34981300fc17f8c07802e300611f8b6d94ea237a390c7c30e412cee066957504620072596cb2d16da0ca459d4bf98352061a5dad75d2e8900fe468803f068a0dc40d383730f261e441bc935b002e2e5c6728035009a029623180a497572de44f448119332279440889d2970f2a341368a04970b09b44fc4b79951609b4501447184da27dc23889fe96d3330c23148fb9926099a01fc8d105e24d6c00b804d0492016c156829926aa00e401f80a508c6244c3c9879b11f65be2052cb6929d602942368a0d16e302e45294b699c8228344d28a5712e6294a47dccc32c722654280877888db23ec2364b1b977232dc2f78cb4958f0bac5fc4aa1958e2a82567d4e919612ad62f885ed176929d65cb940c92eb07ec2d849519b223392081c103059d23ee52a85ef14ad234600b8896916b528c2ef88488deb1bc437a8ccb2a69229e1a28304914b06940c3489d8f9622d222ac3d908a9065e29481968e3300a438c488b8a76350a441c52d170921362619794904f36ec6b347418e8230223d4c7b71a9919860e3932a866b198419a414f8152053a39ac3e12f01079e0f181e682831cd40a046198ade535a2fcc1c311150dee1b0837a83bf1edca90407183be01c22b4c32b29bd100630c84008a570854413446dad4a2f3a041c18108d9005e041824b002d11b60bc85d68443332c61785e0802f020c32080630442180400b8ce90d9a2082110c46d01061904322806307924d6c11f8b9700b60a6415582ad295e00fc209852b0fa658d49aa82f10ad21ea45c68989033a0f9c52e86b31c5a17e489c9251220249cc11092648f531f4c1b1804d0bc61a0c2fe83e51996378c02b84f91bca337c67080b9185515a604182490c8211b4295948f03464d54b1a87d306c64d6c031805b295e104c01f823f172e503415682ab053219141e487a9171a26240ce872b0d6610d4716866d109a15a489c9251203a49cc71a9264909b33d44268b7916365b7c0b489c8909b440410792908f53191434185fd07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cca645cf0f041a3ef2616c24915d52fd64f289b713d625dc4ea4bdd849600ba5ebc23f005d2e160438b84979f275c4f28c8b13d52ede37088be96bb275c4db832d13d511ce23989e4968b4c341ca4b29979e2f545868977173d2c4e0da8bb6960f2c4c1728b068b6f07dc24682b68a5716dc2954b1d9fea3fb48f0843f23bd13a658e84e9087239a258ed19f239610848d74b19893248624a3c395128e30b257ac1c7132d242e4858708954b16ec6c1936291532f7458c831c8a4f13ac550402f805e1a2a274d19b084e464a16fc52701350b565f493c6805f0b7c01787d1163900be16f87d106f21644b25802f034a1a3448e965d185d00be01782df0fa24bac346931f0b1250641bc85492022106480591c6805f0b7c3e8931f005e0b7c1bc85912c96069455c891d09d20b52017c2df0fa24c7c01784e9a946364a1b2c3650b62220473644d1954a2bd44d482ed19290cfe26882e7067d13464d082e913650b7e16f8b2909d204c4076941909a11ae632f8ace89a30b7c9ed84e902620a842688ab928b91346af882df85be18041ce82df0d7213a4268813118e24ba45aa937701c2310c07680e90b564e9469882b505420ac44548d7116fa37f490391dd096e47f254ccbd701350b7e274813101da506416f802f09d22d5455c944f171e509c7bf42df805e34c469684e9026203a406893770bfa2d145aa8ab9289e38fc5fa8b99126e14f433088c9102a0e1416f833d15c2344c5ae402f9a623d74869802f153134c66e88e669a5b5d1c2744cd78c020e7264bc755240931e610582171e652ca635c87cb2f6a2ae4346939b2d1231e43924a99a332471c8da89551c1513a659484e909d62a649ed8dd118392a6627485e31eba471c9ed90d3041a2a62553c0e5037d13a627584e9154e30725ebc07d046a18aa553c4e91ba213ac48e85fd1572325cb44829b040a52bc10b8f691f220db4234c469145513a62f191c709d22a662758cc513ca27a44cc89d713d658ac3d99631136e0d448c4875b0eae54f2274cf5d041a434c55385fd002213a48e38f5d17ae4fb4a0c83e889d30424277865f19ae1e442748a9899af04242798c9725852a9e2fe8f5d041a434c66b91c709d62ae48da8bd727da2a9c64b8cdb883211a4135963c954f46d410690d32f7a080c020865f285e4b6411e8e1d154d335e08484ef09265f242d8822f285d325e32f94e9192d32be2dd8db3072d2a6654c9443021208bc24344f3a88613ca64bcc9f003232c2648c65f1a1532163698b6589261382599cf5b041a4342562cf59041a433a55fd6a513c92a9e8d291b5235611742248a4a953316c444084d709d9032e065919f2ec24652154c2a915322b441938ac48f9f2ccc3e7479d802a1e724bacaa7157e25d2375c1b91a711a960d481b7026513463e5813102024cf43758b651a4a06a43528e3309a131ce3cc86e71be925f64be89da98e3069ca1141f383e627a262dc2191f3d313e23180af2895087615d85b084275c74109821d1e6d08467b4821121c130ae3348c2a988f5afc6238f9f07ae3dea623c3dd07b248da109c21304223e7a10ec21d0422440a615c0b104d130764cc89e905d6275a10ac2151e1a08741088fc6890f17542434bcb979646720c8c1910af21be23cec01302aa1e72168cd9105a1189eb44939a8003000402946238d3247021c9c0bb072506e6311862703711776a2185dc842b3f9c78782151f791b1e69b87990dc91b060d7826889e718f427945978d8e165c3604bd7a36a17f43368447295e2f5c102919907be53ca2eed2c30c7a5e5a277d2f9258613b427785dd0c7904263af82012946080c08497ca97ff174c3034aa397fe2a8c8ca4c0799861172600cdef06391f3e3e78c4f065632ba14ed611110a0c6a0b9c29d02e52f4e0b38fb8976731cc2f78c7096e33164642832716bd2cb65b88b2d192e0cac623494d86522e72498c32d1cb505ce64986db0c8605ca493c931124e25325b8cb2d065a0c9c62d4b4599ae0d4c7064469946a11a45164a6995120ca4510494d94d248fc21b9000914b12a425a4811a4de44cc92e80bf22d11aae355900102ce3ec23e7cb3316891aae0b481632109129e2f7894c82e71dac3b28dcc81831f5c2734083835a229201fc063002f00440418017007e161c3668c90807f00fc3e7935b002e2c5c64882ad1275020e01f808300b62dc401f808300b64edc3e783e301820694bcb801707ca2f4c40884f9274a129c35685ab2b0207440c08c012889020e01f805b0d561f3c1f180c1007e016c01d97970bae4edc00b83e5010656040a484a709f25ebc45540c1807e030402d817316e305ecac04173807e030402d93b70f9e005c58b83e502e62dc49d284f9102320444554b71807e016c3e7801726b60f8ca8b87a1185620460e89580818300fc9ad8bb310220304355801c9023005c408935525c21e4c615481182e62ecc3e78017162e1e2c9ad83e307ca01349db805b007a59f42318c2b1a02113c1d48c1d102213e45b84173807e05cc02d86ab007e016c3e783e517a7138c0c0958082e700fc02d85d7010605ccac04083807e1f3c1f2805b09c6020cac04bb3835e175a5b6c01101811f3e01f805b16da2ecc3e7834b2b012db601f8bb317a6092c11e8ab716d92f4e5d982ad19b52ece01f935b176624ec6d88bb3007e) (ReplayFast.packedGroup 6 0x4f4cb3e8b1b84c6237a586c4b100222c3258ac9cd13922edc4dd43bb99724d541dd4b05936e27744f589e713b651644f143bb99720d141dd47a9939a1ea4253c4a7136d2bb60b2816920e9293e606849b138f1a74130499583a21aea386c70d14d9129e4e38997094e272a45bc9c7132e36744e4488f98263cbc10d8bd48e1b2a242948a7e877732e417e8cb905fe0eec1f8855f049655cc93a97511635157e4ca8a4508ee290a1ffc3c329450eee1568cb926ce0fc417883bb0556092c1ff8bc917250ffe271854f15f6297458f8b952ea22d221ddccb905e2190c3e48377034e06949b383f106c60b64155888f14ba2f0457d855f0e1a0eec0bf88a307fe595c5f8455f96d2118c22f85a70f421a7c2af850105322fa2386c3a10e1a203a447d2751f22238410d8bba841f083c5a24781894a13e2386c70d08ee29344d28a4f0f02270a386ca6f139629e43c089b08b072c545824443975627942bf87b91196231c464890f116e223c388870d0b6a1b1448288770886270c5e68b9f17425c82221c5830886009c42144a39756128c407c9ff04da2a12251c3490f72232c251880f121e29e46ba89b115da51226a6c771277d350e0eb8dc69a5b1d0ca284d1b840e010463b4d139daa312a663c82b0c8d32e61f88c9a92b350cc970434392b20d0a64dc9d9148a09c45144c9582ee32ca63cc09918f1321e3b2876b0da20612553c1e3011a2a9a63cc1cf19363482489c769122615d2639c8b518f12cc6598970100650f0ea1683c3181a5e141304a5d94ba36346394c79981a169c4244be997e22fa43594c758ab630fa604c261035e06d46bb4319835e069c0c3429386320a4a3dac5470f692ffe13088de818b098c60682610f421e6c34e80c52e212a4e34e92a88527303413081b505261a72395cf0710521052183ca930e563024183832b15252ce65ff8f7e96474b0c59193ec835b0c6c0d68b3898e72984235960091b7194446d4b9b8b7a2e6a629c0ab1a35265623c8a3c87ff1a7c3bc873b07fe0eec055899508b9311634f87790e760ec422e8463015626525c9cc4713b11a7e3c9869e8b531e442d44b45968a26da356d52b0609079e25293a51726588a0c2c1e717e105fe45184f082ef05fc0bb8184822b1da43568114984b15d4b1c8ffa831b06341f84c23ac72324a5fec2bb0c092fae5fe92008ef32fa43bc4bd5a16a058c8124b9b80d6115258ac79b17352c3626b93aa8a832c342a1854117a92c3658a853f161912c62588cb88e57314c63a44b38e562fac73e44b1896212f425944b1896248ea5fed207097a47725eecf0729da0c7418d86ad2c1d0c0e1819072894717bc0ef447d894611f25a2c9eb0d9f0cac4ea45798d9e1d942bc8bf0964b0c0401f44018802191a451c7990f421e94582461d8c3a228a3d3c2f3007d12ce259922e8de71e9caba46378af216c22fac9950abe10ea0fbcb450c6d06262fa8d1c805f00bc5fe8188805f06243e581f70bf600bc3418641199633a437987248deb0e3c20c46f38d4a1232254c4a9056d06260fb96850311141e3798e3e842b3a04724418983121914017418983ee141c37a8b55042a06240f94215842a141c71c46f58dea513a10ac1890a0e31120c4c50703ee2d545ee82152e3a31e4592823f0c8209245e581891312308a592cb552a6a3ce4a27843d18511bce37982e905b62c9260eca3b0a7a26fa60ace47158b321c67b49938f721c223f9cbe90eed1abe3e28cc70d19141e0fb8b5517ba141c6128cc50d5e00bc11f824926461fcc3048ccb0e8206244c947f38bfa174c7bf8b8e8a0f2f74017823f2646092432281f716aa141c07682b508322b146fe8dab1839141e60a86850d062d543f985b71996174c15d8b690a0e1062357c3510d5d06260c4821098475bdc18e82a118453096a2786f10ba2332c55c4bcb9b22513a4c9c6410d0a1a0c5aa964b0bfa38940f98bce8a0f2a8c2838992967320a418d81af16711abe0748d1c83131f3c0c482e30de635ec61245f581320c8e5b793ac80ff01fc2fa41f7864600bc3208b5906461abc0fb87d106f22e340ce966512392c861708b208d5f0c8c357802f1c722f2c622c3f113b130768de8feb086246825e5c24b1796085421897308d5f0c8cb8e89da8b131ebcaf44323805e311419181f7005e0de434187d10d5e17f42e985888d5f1abc48e45899efe2a82191c5890c022f746ee83228b1307dc01786830fa2162457b8bdd1efe0c8a60ac8271b12276a2c4c02f17ba17f40fb83790d061f442c885891996069c0d492e9091a135cbd68419158a37f44c989d10a9238f45ef44a9895229f219fc33f183929a61ed8d7283ef29a40fb8bfd97fa00ba560d61523a61d648e54ab395660b9c1708c1495672b0416d8ab298d327ac4eb832913a930b63748c7297af36dc4eb4a6983ee31140174213849a569c1478c6883ef07dc53484eb04263072534ca69079200bc341868515ee3dfa534c1f709d62a8448e802f0bfa1a0c34286af8c82332c7128d911b9a1abc6fd45238a463eda0fbcddd03ed14ae5348a3483ef2f740fb8323947a2b144ec41f78cda0f240fb8bd71eba434c8cc91c517be14aa0fbc02f0d061a142fe8bd726462f743208645199630b420c8aa31b12264c28e8e8103ee0c8c5628c8b93ca275c4f5886d13a92b165628c8b0862)) (q (ReplayFast.packedGroup 6 0xe961bf83a482830b940a047e18f4233b23d4c4d91abd18661af86188ef35da45d24769804629a2326c81123e905160c395091a3a05140c8464b8c961934412473b980e117c1488c528de71e4c54943b387663022378c37318160dc2358c37306e21e4ca9f466b9e5e086c5768bd31fed18765838a8e819b033435883a08b9f445c8d49185236602fc8a344ad92723222253c18b0286052425642c7a30a3f848d491b719ee46ca15fc7e1185502260e58af4802f092c04480170182074415580a912d2061c63781490c3a08fc14c8e2d26aa4d9cadc82c510f9005e0448017039e5a14074805904961aea00bc089057e03bca0c823f0542005c25382c701120d3c46f44b38b4e1bc4b4443a991be0e8634e82f999264aa2163c089182e56e4ade82bf0112039446f869d18ed0afe04482b704964e5415f8c7515525064a7688df115619ac48e8a7c857f02249ca82be841f016435d41bf83c602340df419180b200720bfc791114502260bf86470c365be4ab9823f04962304adc85cf0322309c00b808905b20aac1788299058e083c52e897d05f2331ca6783af07421ea44478061144d083eade88c111a6080c8f990f7041e49d2044c17f2df255cc2e7819106e2069c58f823f02fe55cc12585cf06e2068c0d380892b7a56e463b86470c360c8461380171182064437984350ac61cec15b83ef0966528c1d4473ba83255cc15084cf11891bce0bf85cf184e2304340c01707e105fe2e7817f15bd15062a0847c8cd70a2414581b68b9f0644060823f11be50b452e858d0b535bec2fb458da7a62c5c60644a7818a4f4c5b983ea84cb4fbc13244a38d7a17da0dbcc93159d06469b58191036e030415fc2b72df20ce41448acf11bd06de15f819101820ce4125823f05425be4ab98b1305a61e442c781a7036d0ce616388de857f0afc00b941d032223041f680c1047e0a843238b731056237a15fd3550182064415f824b047e55cc19c42bf8322230406094390f2e128c02c81d701da03842538151057e1a7446f44a78aca162a251c3f12cce50620c8c7c726d21f1ca1c81908943031446f44438f6e1a021f9c2e905c628220c8c1910b1a5bfc0d3827f847e06de95488de83230cfc32180c10f8e08fca0c81912da65eb44554191856e0644451810b0de6273c27784ed0b6218140db83af094219aa085c75f021609fc97c437784fe042a19ccca92789064625488aa82ff0304af280c1055602a40bf833904960a640c89418867316a43e48363188a29720c8c4af0d3e1f241bb81a503461de42d383630b521cec32184df23fe12b405a829d13062eea0bfc0a91c5a03041b187c90ed22ff428e82f105fa190c15580a905b2092c11f829906ee00fc19c81c1034a069c0bf8a4f17de064452e83ef12260e8436e897d29d6203c5cf87b9117e32d42534191a832153c257803f047e190c0c887a1184a0fba0c8c51d0ed21d2c2ba86dd007e18b425183f303220fba1f9c3c90c5a1a4c2e783f30885293e61192a8944f5abc5d049cf876a13b243eca5d11891c86a339701144e0c9c4e7466598fa2cda2afccd916a614c4668452f8a5e157c5a345d990fa26921d8c3b10cca11722e7c01124b644c48f9916709ae02fc93644b3aaea39c20dbc583036e55dc0bf42f998620b1452e42c996fa2c12060c0c105ea237c163864319d20b241a9869f09662f62164c0a901820bd446f82c706d2190c3908ce90aea173c14c8e2d17d10b1e32395bd2b72346c415429d8032033c24c84148183030415580a9047e0a64a0c8a4f11bd030605493d31a8a078c04680c105e6092c1ce829d007a4ed4aa5812905f216942ec95bd15f616342ba8a5d2f82260c44b429da5860fba0ffc741053a07fc2d842c598a6330c96740c181824f4c58b88df047e3032149ca8b08d62992060cd4501520aac149830511be191c30f95bd2df20d9c13192a9058a0b2416381af034e31ac06080cf098e162a297c52f0a8a329a546cff323da10a4900429381520c1401f8d4511be0e74321823f052650b459183ee8abf14b459f40c18182191a23cc4790abd24e65a48938825b075c096403380662a326b3cd27259d3516a0c80a89a5b2df4900470d9a4e118a262c5350989106e20d870c841332c41044cf782d23882663d5b92ae6301c52e40a982fa02a4592967d27a600fc17e823f16352ce63e3943882fb02a401f8c2702f925864b091dc82fb02a401f82f3167256f49da8cc711bd05d60be817503d1298e23a846714c532e6613803e9827098c1338245063130266298462938f08b44e34bbba13a404c5ca809296732eec59c835a97ab314c682845e979b50e401f4bbb97762f349cc8c9a979b018c0544bbb87ce2ce601a80a88af31dac2bc40a981522ce45dd4bc18f3a0812548cb8713d50efe54883be96730f2459c4bbb988e02a21e0d78d015a02c41e04bb7a0fe42841ed8f2a9103545c25644c9899255ea250c263138e21243d084a087772204a4f40a981520eea5d0ccf70a5e35125cfc9b104da266a58acb15132d293e5278c0887770eec0088400972734b413340a981520eec17f86050c16174c1f44b4982ce05a47da479588c61e546774b1fa59e2972232c1af08c902a664d83bb047e02a417a93d30526237a054c23f0776190c58f87171a3e0fa496188df04c231cc05483b6963f) (q (ReplayFast.packedGroup 6 0x49615b9661024905160e780e90289067601f8059131222a20bfc28900ae00fc11f808104ca334cb25864101820674150811d01da3804a0c85672a9605fc6a98beb0ef22f9a0cec28900ae00fc11f808104ca334cb258641018206746c88d19091e069ca5193650e42354c17791851a2e27a2132ce7b285d067601f8cd32a961c846a9877913d105fe5da8b7c824b13e42708dfc8103092c11f8057007e01641448cd32c961e9c094812705321aec05f80810bfa5554bde8ccb2646047c0fa8418823f11c42b340bf863620a4442408180ae00fc02c824b024e04a435d829902421e9c11f828919a6592c32080810cbe4c8ca17942d2f822a4c96181af019e30cc65b8989086a1c849008787151a157a040c057007e0164125812702521aec14c87a70512334cb25954b171a26246d894190e6a08842d386b30802126c24b801d017e020425040bf88321c845464057817e0a2402b85910352069c0d287d1288e3a0cb25936b0c82030411f942f023e17f43418ccb0b6e3894a0e8516823f06744c487412cba2fbc48e971d16fa05fa05fc2890c82015c9b580c12c960c146c885910352069c0d281a31d061f44a23823f049638ec14c942f29460c6c1f783e926ca06cca0c84c709f602fc4628419083e1c848f6410b824a047c07482de80af0a2432080c1047e015c575810b054209941438f07063a0e9c41485630f32146448e82c98592470a143c2890c8208fc02b810b04ca030416b828684cb0a8407686a518e237fca0c942f005e4e6c13242d795d60cfa143c10b0512015c575828701da5a142b38810850f042c144805715d6190411f80c1070e1a0c0d580ef01ca5064549802f130e145a0bfcd53091227a2085c28900ae2bac12580c102620adc08585fd0d0a1a0c66585b7051606c40d48827123a061c5e7410b80ae0adc098828915d6092c11f80c102160a1c3a08f07051a24746658c2f07420b5c0bf89892e250b5e084851e82ff158c15b938d09be50642548aa30715042e02b82b702620a2457586410496030416b817f02162474aba84ef09e213b4b8e8083075e2df455f918485af015c098828915d61904125823f01820b5c0418387123a364471d88b507dd0e1e5759189238a3d7410d8c6885af0a24060805715d604c419f81ab8e42462202bc289049608fc155829900ae0b5c0d5953885af0a2411f82ab00ae5144a17824b26fa359414c831b15fa0bcc669862d070e0b5c342868309ae0ed4a0c8ae8876b50bc6f183df26ca2fd43908cdb23e50b5e2d38203063618b416b4387851208fc155805704964df46b282990636334c3168ccb0bfa0fbc45a82d78ae22fd20d5c64102fe068c0d281a723fe4cd46658da117da0eda02bc28900ae50641558641018218b400882d7060a36444b285fd0d0a1a0c0d98ccb0356135c39f84f90836148216bc05700220a24a0c82ab049652443e9856707e217f43418ccb03ea135c04bc4f91499015e14c82ab0512030416b805716ca5944b26966d0d9651dc1824057847e0b5c3a085a705320aac16c82890c82092c060862d070e1a14341805706ce36446468dcd1bc6135c396873f07be137c28e8401063250bc9b283b519b62afa02bc5e305b2121c182932306c6523ca4880571bc607040d384df07be4d9428e809717e90e1e3a082d9171a26241f783f10d6622d46398483092e131cb838387191a15fa1c3c2d9060a523ca3b81c10cba0e1c55f82c918c50ed626d8c8a85af0a2466585fd05ae0ed41f742d78512332c2fe8c2f05320aac16c824b047e03045c6898907de51dc18e88b5060a0b5c041857f979e15c63908cf48a571c84289cf690436480a1c3cbf5070e19ac28940bf817e3fca28bc487060a00ba04bcb15070e0bbc04b8a7713fe283c40e8a88812f145c3dc80972835144e45b89cc870f0e1c53b8a8713fe272451089af1512298436f80f702721ccc3d7837a870f15fc4658847070e145c28981e513de25dc50245138a26403ca9389aa8a2f281c4bb8a148a2729eca938a12870f27344dd8997070e26e2209c51715ae144c04294af0825136e26d8a350a56294c3da889289b7136c2b8826b1409136e4f88a2d09b628aa2b8c86d04d627ba18bc139062d0b261648a7f0ae2294a164c2c914a115c62968a888a4328745368a2f0ae229ca26ad2030b8e4382250d36525a510062b18df31ca90b2629c8521150506fe06f81be8513005c060c4a11116030432187c3095a0b02060c88f0bfe56e432396f91afe186c20080c11146128444784010182555c2ff95b91afe55ccb7c891307be331c16482b706720a2445f42c987be11741f285ff099e135415080ed01de039c3268acb0b9e30040ed8a9300c20b245e08b2f0421244e4478401018217fcadc8d7f2df2128448984e1056e033446f491381ce22fe54988de88030d8c200894a914754b43e686ed1b5e237a447c4ad0e4d1286250888b8c823752250c4a1095b161c06044a1895a128411f9419056e252c45588df019a13e2250c4ad12961c9c6d285ff047e0a84391848709411c8e37696892d421462256c6410c0233a439142c7858e12b4283487d95763082160cce90e5217fc16040bf9fae3f3480d80bf201920468c491c31c8e2cba3b7c6430ede357217ac88b144d029617a80a4815f02bca5941158c360452407c5511631) (ReplayFast.packedGroup 6 0x1d9c36a8bfc8c3717141ab82ab0c36190c363860a8c870ad41ab85c50556186c1db834f01ca18cc9e986379a16237a319ccf11a6d186e15585c5024a181c30586e90dc909fe1a78357265e4acc34f827e86bb0d7430d941886bb0d5c125835d2831186e2ad835718ea1364238877c843b1db43b3848d0439173e1178dae8b9b10bc55245c58c8a0d5c35745adac521e022c7d3310499160e322857f8bf635c20ced0b7033a4214213907c8af34144211904c8aeb3d4c7a487571ea915c6666977a8abf12bc9d284b0890b00a42de93b2820b0ebc0828c5287eb0fd42424547993651b42958f030a5f43dc1068f908a571f449aa92e11132239a290d46d1ced147e67486ee8a2f1a6c05d8d62890b0ebc65f94ab08c5066e36f8731090a548c45888b3117223640cd942487eb0ebc3c989588233072c1fa81188a2343a437f90ee89f733c469742298c2a08a226ec4dd2d6506e600881b889e348ac90e8427244d13b621c8cce89bf16e441e883f107623ac2d188fd0c660f562f286be86ef3d748d291c507aa471a024cec700925ef4a2583ff09de08bc1bb44db8a921244687858f0f322252266c75b0c7512861b483630942239a263c01500bd12a632280a8816700e40594417882e5ad492944658e56119418d44a18dea37f2107c1af041d126e2978664822b138c08a84e0892f28fc50c8a291492290451e4471824a0e72162c2c5252d0efea5183be887f1e4463644358aaa1df2214c4292a2a2b1a214d0711fe60594900441f873a02a220dc1632009105e2e285cd2205104e25e909e878f182c4689767188233a42ba43b78f261e6c3bb438781f6296a0c2d613030904f6042838702790ed63b8876e81e33d9c0788f60876745347a483cf229d0e9e8c39191096e45fa1c5c04900390e1e288841486df24341b792450b72490a1b7c5b30b6a491a1b3cc472ab63dfa19dc33b1ea20f5c7a5433b87ba0f648ac4339806a5b5a134cec704d230acb5d42fd9c2647c217ac5bd260d0b5e9ea8d551c010b2621f842924d10b1e55a8bb2858b44ec94c8d3322e50a262dc88f0850f151c6d142658a8e28d2110c9db13ce18c44f5420f836a033c62941ab838626ba023c601008d032655c949e816b3764b5c4061811222ea023d535104100de14385fd0556138401b8047186a4f0c0438417093652bc00e404785560a940238037047a083c09282872eee2ae417e964b0bfa0b5427182991862100416281ab0b6100de092804715720bcc08682ab09c2138c15282990cda12bc1e4870300c230d403e957f01924d14a8b84fd01362bfc30683e9088e552c0ab80b5006d01860928703050e011cbbb85fd05aa0aac27084e3053237d424d8221039e02640304221824a5ddc6fa8ab92c96100208fd0192146058c8fc40478556011c61a82a5024a00fc1f487d5019330d427084e300fa4d1404d92eb075e115c67081810f2e0322023c2870bfa0b5430082ab09c2138c14c8125007e5ddc1f4811f047a37d424d822104ca58d404c818102f20c1400e8367008d088655c82ab26aa1f4418292eb044109962fe81252eee37d455c8400823f00fc1f48ab9054a0aac1268289023e58d418c8e4904c90a2655c93550fa24bac132411f85aa0aac27084e3023e30cc61782c511f20992143c1250d15083ea4e81cf041d099618282ab04420cec2d88e3b046a38da110c5ab190a2c8c1e381071c7506ae0d5870283cf15449a241ab9aa208bc20c419f9f5610e47d3419d8872108c84a41859f023dd42158f1282ff139c31b4173a85e37241314145802a0eca092c249002d030676a8a9480c3007402c8d20802f005c0a29418802f067400b80610182190c3b2876b024a06140b9817f1a9a19141b48bfd2fc21dc464386d11a1251b447d8c0d0b065f040f38a5d035e1d0c122962319320b1a0cec061002e190c3b2876b024a0614322836917fa15e41f341858d9233a40cf4173807e01840928369002e1dac3b2864517fa06140b9803f002e01843b2876b0c8a04941b48bfd030a0304bf0891d0c861dc464386d11a1251b4b8e8c0d2f8209144ed94190b590616092836900c2005c2bc83ee82ff1dac3b286431bfe2f2c3538184828b005c36c8060824b01843228017055a5f8446f4061824a018400b95bb0b0e56e4ade8d7f2df2030415187230671049600b80c100c208fc12582a30dae56f44608125099a134cb83814526d6162c0d386a911bd0516323980f01862304ab980570c9a25f46638a5d07c21ac429541259b620632030c017028a049430086850d060182092c017056a005c0a280c10c822d6444486db2832049401f963f00b2081cabd964b0d462bac38d8567047e104c3a080571a5a1c843bc4145802e05fc00b86d301820514446819d02621cd402c8b8d0442190411f82a304ca37fc100419d802e03040a2864116b2134c7418aeb0546092cb83833f03560dbc1644145802e05140bfc5fd1c9d051606080171b62049601781e3011a049466586a10d4606cc1f841258bfa177c1f640c1855a005a040c4c9019d018600883d080af0bd40308b5b16f614b45bb40178182015c322801680af015c144823f01021d040ce85fd1995020602b803f049602040a28289047e0994669964b0c8205fc2fe95550d0a0f8c3418495024a03b42b3828717d637f2143cb0d1659)))) (q (q (ReplayFast.packedGroup 6 0xac415582b510560314168822b03fa24746d28d0b01ca08720fec8df056a0314073823f055600fc15881fc843b00fc598821117ad07f68e390d3231247247ae8757041a27aa073c8df05420ac415582b5002e0aec17f81fd01ce08fc11e946d25b2506410e41fd85fe08f415582b511be0ac415082bb01ce5a54659803f2da607f4177840f193e4b0cbde8c4d123a0ddc7f142ff85560ad446f82b105420aec0739695196600fcb6981fd0afa0bbe46f82b5024a08fc1cd8bf1193603141e185d51e0107f639b8971087e1ddc11f8dae81cf0a8415880e71a162a4c658823f045e07f43be87f30b62132c21f42bb99261a7cb9c96388487529448f41f58912086410b8f6c83db19146a3417f82fe225a0e8c6d509f631320d9c6450d5d05fe0bf8b71295210620bfc17f16562cda0bfc32d0c05051e24e850302fd04f61ad95dd188d04569aa964b060901260928048812f0bbc23482e9157d012600886850d0619040d98049012e174c57b8ccb022a123438782ff11cd025e02480110c8206cc32286850d0618b40a388e729e6025c970852b034e1754a2d81ec812f19140248097027a051c47394f31e0607440088641036618b449f85fb03db340c24b41d191ce4f6c550854726462ea411581d0828f025c02480110c821a1434185e326aa0d14a478aeb038206940d382d906ca118c781858727b614bc5df8bbd10ae2f0a09ecb67027a592c04b804911ce53cc78180e90092239cb2580110c8206cc322868303da17ec703814727ce090c0b941ed91ce4f6c5c941478f321a1434185fb127e33347038d03060e1234200894523e904f604b8049026251445b388e725d20c049ed409780c62d9c34180490ef6131c68088e68093004432081b30f3219141ce86850d06025c0248f7f098e018c3bd8d4b0f46592c08e812303da2d5468081af027a106421d81770a1501261ce8048812f0e7404b8049806a012204bc0110c8206cc322839d0d0a1a0c7bf84c700c61decb258495028e374c15d809b0ace025c5a583d10abe07d452640978136004434286830bf63334681848d0bea025a15dc0110c8206cc322839d0d0a1a0c15d8ccd091a2c9438742bb86964f6c5a583d109f237f460682431825051e34286830c820e747bf8063002206cc3cc86451bc60aec0a381cf08490aee1ce8f7f00c6190434280110d06378c32281b3092a131c61385b10baa238cb25877b0c5a026c68a87470a1a328c15d8f03049208fc8f99323079a2cba15dc957165106ce34281b3057633a430441bd88c63c0a08ac3690a420f0426b84ee80933dfc1e481150556012401741159efe0f2411f85d30c120044342868307860ffc017871d0e2e06f444e84e70ae2045426b84f905fe37f227ac4c30e3d13762ea8f8527a513361ef839c894f182c9ed802e88db1e9c9da43c787c65e021dac43909990ec61ce802e875308b44b8886a86c739ec133435d8a0238f20fbc5bb085e0f640fb434f87b619dc2d987690b3607da0c0c18119aa04842eb4331993200fa13fcc1126b509163d3820083a32f144a687c083531ccc195871283075574184882f10ba0cc205ec5bb07ae19d45ba4017869e07441ae801706ae1d2c0ab846d030609142ad855303520adc05e8ae7123a134415c93050efe09fc8ee922f22ae299c41e885b06da0cca13fc557085e49b425c909c817b060c1ab81a9056e09142a9835d02ae09fc15c93050efe256c8df914920ca466405e8a670052504a13fc357002e07441a7827f1a8e225a13fc18306ae06a415b824503a21d9c3b6834f06ba005c1ab8d4704fe4ae4752824c84ff08f446f8d091b5d06a612285530ab653b413f82a303060d743a58157035109fe12285530ab653b40c1801703a211b41a7835d09a20a8c27c424583a20d5c00b8d47030630fc04c835703a2526c00b846d069e0d741228015193e24741c88896848b060c61f81d1265e1b441a7823d0751060e0e88183056a4cba0c1c1d10306156400b835d069e11b4bd9803f07e2311c23c823915a646d210eceaf112d074601f824b0c8a0d7400b817d03a230fc15a827e83a304942ac864508f20d7400b817d069e0ed48da8c471541037e9e895f28097037ca3e40178b8a0d5c1ae804b03a212a41228017069e518c6ac8b1a83a3074415a83c683a30f1c36a85c506ba012c1e383630f16182c58b967d0c0a4f4c10e85d10ba60d5c2ac8485076229740e844858f2a4ce20e8c3570132545cb0181d1094e13720e8c1a703a2099c46f436386c60da446f440f8f2213d21e3c357076e17141e3936711be098c332858c878f08f4025c04b06ae156cb83404b86ba17141ab861b031e2aa418c81b100960f1c32183b7081e1f0c3328d370c661e6439e8063098e5ea4247856c881f5dbc3c58605162e17442d68b69081e3abc526404b86ae186c04182af0b8a0d5c02585d30c0e193430241b183622fe2025c3570c36020c554835d0b8a1d2c0ab8647054653b414c834f00961e2c9e98bad123a06a68e49199237e1214832404b86ae020c18c818f0b8a199402586bb03521b1c1e3c017078d19962ea8d590c9b005c6b8464786ba17141ab864727a6175436a8d7109520ada323c357031e020c18c8aa906ba171402589950d7606a432182b70952191c35686048c8f0adc38b8d370e6e16b445546438eda) (ReplayFast.packedGroup 6 0x7c0484005855a0aac85984ed0eae0a6405e819d000a38b4a0c823d095e104c22b905120aa184c34c8502800b02f415682ab216613b43ab85b9054a0a64002823d000e02cc828904d2076366c47488ef25ae21dc4848d4f049e40ac12294a31e4a413c1e789108167116c82240078af2001c30a8d33095e0c2434d87570b7210e442c88e911fa0cbcbee86bf06d619b437d858d0c0a16fc13e898d212209c45ee8b82800f40fc211903c800b02f415682ab216613b414c8005095615e411e869b0eae16e4003907d207a4484184843904fa23a447e83d52fb9001e211903f0c2a10e447486772fb900160ce851d017a0ab415590b309da1d5c2dc8299047a07c4002848108b623a44778db9209a4b5c43d887729ea3c94828890917ca09fc1278447013602cc0bc8180800b36d481d903f207a000e1be869b03c21d5c2dc86131b36137c98b88e911da17042e1887b11ea1b1435f84b70e0217a42f285e7091a000c002800708062c9c1af830b2cfe596222dc7570b72185424088e908734b5c41d843883e3416484b9049061207c221cc69b175d067615282ad017a0aac85984ed05320674a0c84af047a10e222bc7570d3634cc2818613207d10e682b8d332089104e33e90411a66414a0ced0b30eae18b40ce83af8efa296205ec2ad055642cc27687570c5a0a9403e850b283208f428680bd0efa145425a8bdd082619f41d7809b0a0a33cc217942f2c6a1062209c41320fd0ebe67d8c65061210e205ec50b017a21fc15282ad055642cc27687570c5a01f428084fd2afe16acad98b4f268a18842e59419075e115c22d855d08d22a4222dce0d26ce237a1d7c46319aa0ebc2508e8e817b0a64152823d00fa172c18e850d0a16506415682ab216613b43ab80bd0c2a34cc184862d08b6426c840842f0cfa31647068c5488b742cc2dc845b2ac219f4ab8883c817b506485987570c5a40f48209043085e12dc67180bd1c1a34dc3bb90490b1a1f245c445158eae34cc6718439a08e10e481e450b895e13b415682ab216608f42868d330a1619f4820450d85560a6482b450b895e1d5c2dc869b1a661b1428188fd1202183445088eb266218e427b8dad2086140482384332081140e2dc8d850d8907de33e81f686eb0dfc1ba44fb904a16fc30344ed85560a9483844e78d8a4ff449443eba946512c1f544d78b4e58fc10341078062041a251c8ab094600ca267c01f01aa201440187f90fd6014c004808e899702ec34d954c822302ec34d81108957499c20e9274894b0cf4454449780922d6224ac42f09d90a1e3e892ea809703ec0254245807a09120a5c14b18fd0996132857b050d06ae0e381aa8403081c2d382f9040105ee0bd80110e0d12362d9894689130dac5d340c381861caa234c65d08c6069c2c8443b8d1e1006024868c81d703ac40343b38cba049478143a7838607144d043a5809251da134cf3107ae3ca20a6c47d029a2b120ffc4af155907f6a3685df29e507be33e8a54837f53fca0c410780da007c08395fe808b0114473415d82ba049465c88e682bb32e40928045afb6131c022408d99721a2c46f40459922326a020c1e3011a5604020804519a9041e43d87db006211240ae83aa820706d41698dc880873b1c615804304d103c608382ce81cf18540f74077848e08f415582a101e206fc0fe80770206039c0194103848e08f415582a101e2040c0df81fd056a01dc0ff86ed0a325a5446f92ad0f26344433182c128c507fe3a58247047a0aac15080f103fe040c0fe8077166201dc15582a101e20a0c123823d03fa0ad46a985f685074f4c3c582d083ff030c0ff88ac82070264553810283fb10ec1b885a5034a3802078c2a1055606fc15a8077047a092c12380f1182e4dac2c38adf11a61bc41b8837303461e3c3c9808b152207f420089492ce235f20fecbab03fa0a0c1768b9e85071b3c30e41fd807e07f40fa8487042107f630e89d5129e2792078c2a1055606fc01f82b500ee08f4125824701a211a40fe80e711be4b0c18d8b3100660e9414180f1192e3dac90582172c0e18c444b40f1953a5074b3880f10aea45348a883b3096e188a078ca9d110e2f5c10b82e101e10e968a291150802463c30a81e11eae4604a0e89492ce235ac8bf97032306461c1d3802300e60e92234c1bf00ee2a9c0fe443b86e61bc415087912d110d3e011834e837f0aac15082472a620ad403b823d037e038446f8cab152506fe15a8727037d0c6e05f80ad048506fe20d82472a620ad403b823d04964ddc638831b11be17dc13092a91aa606fc1db8b3080ef092c3458077047a03a4070843b0baa31aca17843fab02512a21dc07701da0aaca0c841b005d01de03b82ab007e03bc5539419005d01de155823d04960ad403b887f0f9630b43924077807e0ad412382ab15d60a8411e824b013621fcac080772d2a10ec017941d099e5de4741851500ae470c55c8de8887750bca25868a883700443d14401958246448c58755231d0f460b384bf073300a406d937107310f3618083cc8317073c0c5818f26fa01e40a18190879b073c0978b6f07830d449e543778b7a1b121b2c41b21110d2e8dd8fe1230a46f48308e0523650bfe29f8ada844f0a2c2594205801200ac113824f04090bbe1ee89d8857712ac25293bd098e54e210ecc1b150907f607388df0542)) (q (ReplayFast.packedGroup 6 0x2ae446f41478286143c5ab92ba827b011409e80070e0504f61528299007e38f496c808717e656a4090812912a602c473a8d0081bb058c01280bb0d360c2475080da817b0444911409d8b7a02ec34d8dbc8123455c91d921f02224492022c7a705560ab40038b25008a32dc01f80590252048465c82a5053200d41f380bd1d5e093435d80910832225c116809d035e1a74115822f29525ddcb258037019e05346198b7f141a05fc227830315e502f615582ad000e2c94022803507ce1e9c65b803f00b204a40908cb9054a08f405e93230b1902f646f8cc52eee592c01b85fd1bfa37d427c80bd00220b7a05ec18b279635e42ae4045807e32e402f97810ef6131cbed803901223abc11e809b008a098472c97c716960eec0ff8c3b1bf9024620c92e9112d020e1e4978112c1001e238824b047e001c00182a505320ab415580a9010602440ab80dd009202f206ecf4d1eee3e5c7b28f3f061222f49af95d881230aac14c82a5000e092c11f80830152000c048879b0d060c7405e8f4d1eca3c5c79f830902c626f2048c2ab05320a94003824b047e020c25480a9024a0374048804913120c7405e8f931eca0c1c5be85f30f9d02f672c815c81230e9405440838152049404180bd01221f4c21d40918152037432084a9024a04f40a587d1179a1a3c30493db0122098c0a3414b9e065e0ca798465028f239c39083ca827b5e041e1843b0f1e1a1418e87212d82239a05ec6830cb619741d9865f26d604f447340838152190409283192c6a50bc0a580830632037405e8da91bee1a3ca5187d1037902f60c78319060a35947408e4916023c0a003c003054a0a6415682ab08e2001c125823f015212a43208319031e020cb1a8125017a0ffc6fb81470296037421d83050fa2359410a8f0282971e4ca2383b2828f051c32e814a828f049418c942f0362063c1df814b0f421e4c6608c2f2d76051c24994470ab9052e0928319285e063c0ab802101ba10ec18286850fa204346b28e17095e035c40287f911ce01347fe95af1e89037602480dc817b01340929635063250bc034cf7f11cd001e0928471000e02a402480688123052c0d64069809a311a003c47101520a9411f824b08e218b414c82d9095201a400389c1147a292450c842d0e6624c4514948f26d607042998a4280d3234c18d88e6800f2704003832b1491009e17a8842800f049450c40058b6a001a001c2ab0006001485840078eb212f42734005824a092c0028007055a0aac85982a505320e7420f823f004e3ee4843904921422e6c798402793120c742da8069012202f4013806b1e4e41bc22a906c817b40f48208f230436307a048cf0b04362762013c02700d32edc1ee8268804f28f401390531e560c2410d8b9c804f10c450c83092099001601384710009009e00182ab2162001c0be823f19720494bed978106b64c8c4734007800a001c00fc049024a182a003c00500920ab4256400580060aac8584003855a0aac85985b909da1d5c0018007000a0e3405e843d004e245c006801f0c7223bc476887711ea0e5435f83c90df602443048b4b00d1024615682ab216616e400280bd087a009c2768757003e18e44778877072a001c006838d18060f5c84e401f855618b4b39866d055a0aac859800509da1d5c00380bd001a009c48b843d071a000c2dc801f072a21d447a86bf0df62c5c30280698ba2174c25790b3214e42b428085ac803f0f24bd4860700c6174c846400d8b721b149fe892a800b003415580051f620ab485984ed05323ebc059801f1f590036155800d210655540038003055a0aac85984ed0eae16e414c9419095e1b1448088eb00ca01a40488d3306b21202048d0410cea4122034c6350c72185421b9040801b0aac0068f2c803f0194001400d8556007c84182ad055642cc27680b30006003421b904100cb18a4048400d855a0aac85984ed0166001c00187570b720e74a0c84af0d8a23f4482890110761ff4475863b0c72183430786110122410498d8e230cea19e4006806500ce01a40b081692092386c20a904707be1864206854f19d50246a0c839d054a0a64155808725b238f45f98b8503fa19a40a294f302a20e2c348829c803f007c00182ad055642cc27687570b720a9414c835920a6526481d8bf314b252a40f74007855a0aac8598299000d000e15682ab21660a6400180078d36415a001c2ab0c5a00140488bd1055a42cc27687570b72000c3628905120221dc475863b0c263ecc495907c80070aac15682a5216618b42768757000a02445e880030a3a12f40c7877d0d562d7a001c2ab21260aac316800501222f4415690b309da1d5c2dc82990702184c31d88e911de1ff40018fb1209a01b40f08007262e3ca42df803508da41ec1ba902e80070ab415590b30b7213b43ab862d000a02445e886130c7623b447a86bf0df623a443d83fd11d60e0414c82d9017a009c97883c90302415c0018a5e83030a64155860927b616fc46a81dd03c240aa05ec2ab000a3eda048c005055a0aac85984ed0eae143434d8091017a184c85985b90302506425786c5120223ac31d842b1f6906062dc8fb715de23bc3fe957d1e5902f61559092816756146994091aaaa1cd415682ab2166143400284ed0eae424c048842b083a3ed2048c61307021a6c0f085b9262e16fc2368416800f) (q (ReplayFast.packedGroup 6 0xab416c8047073a01c406b8f711ada35a409e8f610146087c014823d1e2100a6261802906fa1a6c05d843d001a24ac59a83990ea21d3443788750386056441d88f52ba25764aa980f528f61b84429885510a2211c0d088dd0586019c307813e81470114023839d054a035c7b08071055a3dc4001802900961a6c48b84c306fa001c09e8d691ada02ec0f082d91e76185406e92ff166a0e64437887510e6070c96b883b104a23d447595d12bb21b14aa980f506220c3c3a8811302da116498994dd0146192c4bc41138dc6205c409884711ae172416140dd80e20a9406b8045008e0e747b0842f1ec9035e02282ad0006012c023807101ae3e8c1ce869b0eae03742618d3306ee241443b92ff085e3cfa06ec7570d3602ec79e8309022239e40d68f751e26055c43f40d780e2011c1ce8003009602ec0228007054a0a6415682ab01ba044c2dc8757028e213406b814d1ef9051e11e8f2e82273e0c7d3819f0b760f4206ec045055a3e8c0388047073a012c02280030d3616e43ab80dd11fa1b142618f7a81bb01c4023839d009601140038003114208f406e8f131c0a06047bc40dd8eae1a6c2618377001a24044758d9b1e2a38f41ae84f7078a3c62038c047073a012c022800700060a941568fab1ede3e0406e8f4700e2213445e875910024bdc7d288a110ea4bfc11e81851c7a0d7427b83c51f3503761568007008a3eac0018047073a3e04261804b054a3dbc18480dd2bb23c844209375117a055c088887f1f1901c60b1823d1e41011e00380451f4201141528f690792012c022800700060a9415682ab00e2044c34d85b90eae05ac02381471e26058c037818309823cf47be818186ba06140c58f74828f1d5c2dc94191c5a12bc3be8f2f031e01bc5af8f1d08663c5a023c0030792044c025869b0eae05ac0388045008e055c0b3823d028e506471684af1a663d0a0b5c0290986009a0a3c23d1e7a044443f8f74808f044c3ab83c9009601140018719008e08f479e8121861206b206bc04b008a000c7be84c11a6608f479e404782261d5c2dc804b0d3601c40038003054a0ab4a0c8e2d095e1df436288fd120a241c41d937510be574406b8333057204341b58305008e00ca089c045055a3e8a038c04b008a000c1568fa31f3212ec7028d331e3608f47a0406f804a058c28b404b808a0a647a7829900960f241ce806f07b2455a037c29922cd012e00181e905320ab400382a5055601bc0a3816b22a6048411e916722ee1d5ca0c84af00424584717911106fe00c433e861500965f74281805311d2167434a86990226043c3ed8071075a0eac272844d0fcd000601093750fe20002025c7570b721fa43f787ed0fb623d447586c50096167c2ce97dd08d60eaa090d419095e00848bb85b90eae06049d981f106b22a7c09041f19fa63f54716877d031e3f642198b5e8303058c7eb4147828e0a648ab406f828e01bc14c84cd22ad051e14c82a522a6000c14c82ad22ee130c01081e90b720e5c43788a1028e122c43988eb10ea23d43ed806f0eae2f6c01386fb0b3e16740c083ad22be07c47e88caf1b360ed4336915d22c61e2cabf41f1887a012a0c0c00305320ab48bb81e90eae2f6c37d84c3004216e41cb887511ea01bc2e986050cda06048b341478ade0a6415691770006130c01081e900de178c16c81470eae2f6c01386df0b3e1a5c7178caf0ce219ecae141ef88960eaa0f4c299000e45d20dec59d1d2d051e14c82a522a501be14c9173053201bc8b88299055a45dc152800700de45d48a9875722ce0a9400382ad0efa19d4219868b19f501be14c800722ea01bc14c916705320ab48bb85b900060a948a9915722e61d5ca0c8e2d0cea12bc8b797351c0a24047eb88eb047a35bc888406f85320ab4022800700060a94037917522ce45dc27a887511ea130c4868029028e1d5c8a941478cfa0602037c38d067645ac1c683db06763d32016c719180a070c41d95d90272574434d80bb03c2130c014837d037a0c5430a8825005a051c2e08978805b00b403787d8837b1b841af80f501760784014837d10a621544288847121e068446e8d8b2c3602842e0866f0c1e096432b41b18cfe387a0d6cd812bb1067641d95d88317184c0369319292e18fa039c30900e608a20c0c6c30b990276261809c82fb184c281416582ca059c0b1902682cb3fe40b2920a829b13040a687550a2e0a247e74179858a480a0b0c69b28290536012814c82bb49e4898916724ee34cc8f9412982523fca0a8cf691f461d5c7d040b3a2ce49dc93c80b32261053601080291e25052669a9078828f1fd448a961a827b16e42de91e08253408c3ab9020824323bc482804a820b22ac6488dfc811b14146ca84bf2529012e3ab85b916a1011602580452aaa001c1528cb9049a1a2c03287bf112d012e022839d2aaa001c1528299055600fc090812900b2012c16f83690119012e9e5818b003a38b40254045800e0a9414c82ad0556011409e887f00fa32e40a3810502f2052427184fd1bf9041643f803f039e2c943d38331020a012c682814b802207a2082c03f10fe073c03e94d50a0216942d5934509fa052c082814d2f02131c440414d806e237a082c7a50df210940828c0e8297140415d95b3298e0fd4207855c828f01f443f84af09f200d40a3833129aa14042d584fd0b5a) (ReplayFast.packedGroup 6 0x1a6c0108065005a130c0b58377109a132c02888fd120e20ec41c95d9064e09e2032c003009600a400685b900021d5c002869b004202ec0f0839d28320f7c1e484af12f601bc28b84cb0d8a140c0af815b021e23f42cd85a10c2620ecae8835f00ca401c11e912a80cb1f6c01883ab0fb2028403a402d8006012c006800100570ab41559125047a16e40158ffe800b01c40018029001a012c34d800100ca1d5c039802d000a0a64156809102ae08f40909124812308f443f809080e701c4000800d00ca1d5c002804b0d3601140018073098605ac699823d1e8901ce0388001001a0194002804b000601ccaec883d11d6216c41687570b7208f419791270c2a18d4137822480e701c4002800100960c2411e912680e300040068065000a012c34d8029000e0a9414c82ad073a506411e84af02f21d5c2dc9419095e1b1447f87dd079219dc74b859b0a05019600280010096001c11e8065061244f2032c065283212bc002823d0096003400080030052008405d80072bb221049ba80db02ae019e89e811110fe49a2032c00d0052012c00380030012130c03295d9108221dc27a892907b249fa032c0050096003434d80010052001c0018309047a45041ed802d06561c62023c37d017607843ec87df100223f441f809c8013001c91c4005800e011c001804b005200040068009055a0dbc91c800502c602ec2618aaf07320f6c11140058d36008405d9029200a130c1ed8005155e0e5c016815f10de1d4ca2a819c808f001c156800906de012c006869b0002011400182ab0eae00ac6ad816b1ffd00ae3ab816300de060c015884d011a13e490f835d224900b61ed816a805710ac0c5402791d25f72004c0030096003400485b9283212bc01480010eae1a6c362890111d623fc3ee806f073a0f2480f86771d2e166cbee4009873a0f240068001000600a40108007004e38b401590212512058c72f880510061fe43f5821b011e0024a72402b800e4a5a013d419095e00340008003005200840258007054a059494987590a2e16d494b400d855a003491d9419095e0e741e48011004e0004014804b008a001c152829905560b64016823d227e0c2402385e307be495c0ae867d08fe09d4935910701864b74015807d101a2ae443f8a1b144a545c0df82af0866287c51082bd133d011e15680270052001c94c821b0cee00de34589e6805b0ab4006923b283212bc01380010006012c05d902302c6024c21b9278804f001c156929a801b001c156929b00520ab400683d924f1003616c82ab055a0a940018045009600a4000800d0b76008405d8027155e0e5c0b1886f20464b5c41d823d227e0c2430a802c804f009c16c82ab055a0a940018045009600a4000800d071a008405d808d09f2034c023886f10f200dc3ff913f047a0d748118e7f24d5009e16c82ab055a0a940018045009600a4000800d0b760e3401080bb157a023427c802724d60d7489f803710de011e9b19278806f185418492d7107600b61128281049e0ae49cd80e7220d009e001804b017616ec55e82ab055a00a40008021128621bc43c92d7101601cc06a913f02c608f4291400d871a003452f808d004e49ac211834e804f0e3427c84af06ba44fc5ee8309071a0fc493c842f18a100362dd802101762abc1cb816310de21c494c902310761f7411e913f061206f41424001854a0ab49038037054a009c001804b00520004003813d23ba1a6c01080bb098610f4495800d166a0e6443788750ea220ec47a95d12bb2554c016837d07b6013cb0d845929e100de00382a52409009e00382a5240a0a948f98001005210dc2dc8027073a0f240018021008a001c15283ef240619fc0d88ba323da438403294a3223e093c9b04027873a000400180290042012c05d8007054a0f7c90291f323d210dc1bf80311266447c032878725ea47b2000c2a5000e481400082a523e5000633e82a50006012c014804702ae019c12b800101a6009c051839d07be0f248f48ff3047a447c23f887f23d900ae31284dd285a4ce2013c3d9004d00061528003009602ec014804702ae019c156800700e248042dc8021008a0aac000802b0ba652e426580d90e9620049ba883b120a5744aa982b90df618240c68037022a159a015c001079630148ee4001804202ec1ce941907be0f2425780d90002200c42087eb2ba2014c15c802b2f7a38a2038c51d0eaa10cc1d74067854a001c33f868b008a144c4f3402d9cde009e2dc869b0042009c27a97290ea21d34437802d10e1011e15280670c2a01c4023839d23b9011e033861500e216e402580030052008415280d7008e145a06bc04500ce185406b83ef0b721d541f8804b0d36000c0148021017607841529419095e505406d82b910024b0c26a88250706480471691fc81af0a9403386150b72012c34d80030052008405d81e101ae0e74a0c83df095e145ca0a80db0ea21d54400880326ea4b5c3f589052aa61bec09f88250b7e18141ce83df0052000c15280dc827f0dfc1c191eb1c5a479a06ec3c90bc618542fe80dd02270084029948b00a903761028e2881af019c30a807101470a948ee40718b72012c34d800300520784152837d098622f438c880126ea0f241ed8825120a16fcaa986fb0c12480a033c2a5223e08f47f94047895e50648ee40298006012c0228007054a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6496808682db0cf465e416b82d610c421e90fa82d73f242178fc2802300444b64167802205d203fc01100fd042e008810a82cb004464a4161802205da0afc01119a9057600885b682b700443ce415980221baa0abc01119f905360088a74828f0044718413f8022373a09ec0111a5504a600885d6824300442bb411980221092034d4e709225d32004c68b0f96180497596ed0d165ed43e5868d185e18045148009146a01a49758a2d13e20004366963f1a4a28242298a30822b082c79a406993ae00fc4d080511f21002634597b50c0201a41ce977300020022034d773007e528c1ce80688227004412f8598822309ec35a80d100a9043e37e834c81cf14f40e39485267e07aa016c4bf00590376074827281b725d41958ab316f903661638ab51751035e008827f0135035636885b0818700440e78b02811f00644e34087811e021c6138896812308ec8c440878002021c06b809101270d143784091807e021c06b800115be0cdc60b80d50186023c04986fb043e036404880db14ba4f4ca3640db811e030c00080d7182e021c19b8adf043e036406a8093152e08ec176918481b325f456140d7811e225a06ac08f112e0c9400080872fc24e5419b8a1b14b20cac4e140c3811e00041bc889681470cf4121408f811e028c4ed40c1994204c2051c0010146021c32f809314a628ac17480c329d2035c01f80d5138658ac52c87c50c8a030206bc087012628ac17480a314a63d7410d91c5009203043c787c514b258ac4e1971514360ca41a891888187024c51582e90146294c0e680870cbe28340618f5d043608348e295cf2dd6434cbde8487134a03f41158133039e05fa061c0870cbe34a402f8125018650a434540d581fe15ca061c3c9010e024c37d92e9105606d40008bad1852030c03389da8187024c37d80c30d9600d401740c3810e51b432f826325b219b486991ab234a227c8da40c1a63e021a051c0870fa2028c092931e8147024c37d808701465e6c9ed946c81470e740438a3d0fa2197c06080a30d1d03067308086814739dc7bf4093810e028c44b809314ae1f2c05ec049263d02ce15181028147161c52b40a180022b7a049ca570126021c04ec7cb282d024e2c38896812308ec0fa40878832021c047c00109d5021e52a89f504da276a015c6611196243c32888cf118e14f42b587b705ca212c37080f518f6586caa492cd005604642e385eb0e5e208a03ac0f706f501ce32e843a80e31a2c52e406f81da4f12036c0e90e35019e0008bb480cb1254930842124f5015600082b680a716ac6218b4a809f0ee447d88de80971974a798c4e808f00044034045805e237a016c4bd216500ae1b088da805308ac18d40278e0a42ca007c3a72dfa0302006c6e12a6d0026017860100c5001e2ea8626800b30bc32f84b31a81000e629845e80030ab41528003000e012c000800d001e0024002815702c604a411e8066800b009c0078007247200a40078005000e0e741ef9254805300a4000800d00121d643a9874f004e003c00280030096001c16c8045247200c42f180210176506425792772526058406d8e2d1002200c9ba92890fb622843f589052ab2044c02a9553041a164c0f788f28013003c002800d0002000c0148021009602ec003802b00120e74a0c83df095e00b40b080db035a0ae4402880326ea0c2442d87eb120a0ccc2cb836b0df60c14086804f008e44b2027c005001200040169419095e000c0148021009602ec06d880510b60ccc1b5800d02c20ae49ba89050b2e1bec182810d10061fac003800f00560e741ef823d008e133c80440478062014a016c00f0002000c0038163005a08f4810402d800600040ab80070096003400780670e050026013800f001100ae013800f001a000400180290042012c05d81e1000e0aac1e4839d0056011c11e802d200a488c1c0806d011e1fdc3fd87d925ee013c06a404587920e740078045000e2cf2023c121225100b6013839d1d1e001415282991c7a021c96c8bf3170217546818dc28057055c1b2823d013644a403e80bc804f003c002800d0002000c01480210096011400382a5055a0e342de84c300560f64013802d109a132c0b3815f02b6014402789df13b627ac023877d0a9e10d42bf8e0d13c627944f4872d07f21ee427f402d800e0114002800f071a000c025802900420004006802b004e19b426180bb005a210441e9375106e22f406c832d00a209e2016c001001a1d4c3a78007008a0014007838d0006012c01480210056009c33683cf0792130c2de837d0bc61a6c05d81e105b25744aec832b0652036c40292f726ea20dc48295530df618242df85d30b463ac4016865304ed00ae26185bd1b7d009e1e486070ba605c2007c0050096003434d800103c2000c2dc8757004e19b401588fd120a21dc032800f06fa05ac97f83c90c5e13ea032c001004e001c14c82ad00ca08f433e80b280cb000c025800d0b7200043ab8029004250642578517004e0a94155867d1729003e001804b0002003c006402b8096000400685b90eae1a6c36284af2832003400184c300960004007c005004e19b4007802a805b0d7caf1400f8eae16e434d83090c2a576421c883d11fa20b435f82290df6003c30285bf1045009e0068001009600b430a8439004d00b6001804b005200342dc80010eae) (ReplayFast.packedGroup 6 0xe74bed8aeb2646466405788e682c318b40b0868a81d7060c01f40afa36a05849814003810e000c057919928320e748da94ff024a471c21b841d1fc621fc8d540af815e471c1258832815f0e343168954800746d423c8a5d024a000c4aa8086800705647ae941907c2080c07580af08be000c05581f51b9503ae0ac8f5d10fe01f4075803e83eb03ac0ac805b1eb905860ac8f5d02c255548cc416182b23d740b091c7009246d401f8035024a24d4a79860b2ee64aaa0b0c1f5236905660ac8161010e18b44aa81f7238a01340f941599fc607dc8e28159238e01248da8203233210c41ec823f024a44646ac8bdf0b29080e0ac8471238d05660ac8fe283ef178c0fb91c7236a19d410d803683ef46d4092821b05dd07ce8da81f303ee3564095860a83ef07dc7f1812503fa471a0fbc24b00f6471cabc91c30866021a0f9cf5d0cda01240f98fe3073a0f7c8d2823d00462ae403d82a32232001c13a90d283e7012410241618496471a06dc0db02c22df20f3d3d303bb008ca2541d39b4a4aa20c3d34303a60ef49a2818680d3152403440b7816e2fdc29f8be282e311cc4ec412b82e21f2c09580490d9a392a095c1710f9600046d28400809f518c0008935009e37b40954171a8c623441ce858711be51b40478263047e08f40b841cd83e60fcc101407b873a0f9403d941902fb03b4000813080f701eca0c4165814a121a03dc39d048e07341ef817d03ce059452e932d29fe049443f809b00f601e40fb81dd000208520eeca5d29fe026c03c807b10fe4cb4092816507be088c39081dd0f0e292a111cae12912584468f891c842b46248d291ab23921074224847a83ef48143908ae12912584468f8305123a471a0f3c17d073a091c0e683e50c0201246a481e7000213ac19f91c683cf012404381dd083a10cc0f38f8b24d61d5c4f58217000246aa0f3c87f268a00142a8800123850776902841d086647b490081e710fd05f61ce8247039a49e40ee80490bfa49dc8f987570cda12bcbbb817d0cb22a640028001236905f699c85b124b61a4c0be41dd873a0f7c925837f24f2091c8f984af039a021c23892770eae16e40fb93d30c0a1e2c87b85bf2672077492d8613084e49cc716926d0d324d34b9a41f78bfe161c6b88032839f17644d841cd839a0e741ef835110fe372c00141cd873a0f7ca7983e5047a000403b80550e760e7c43f807d127607343108407028a1adc0e7860111bd073e098878b0cda00148d290d3223209d47ae41cda6621544b068cc3090902f63aa91f4816701fc54940978002008a048c29100a9008e05e87d3012e008c3e2865f06c639ec2ea8b4d285e516c11785b12cba50a4a4387210121025e32f809700460d8c73d81cd2851025e01180bd0f8a1f4c3e8809d0cbe31c4974942f28b617545a6822d0266073c390823b0166025c8f940b38262129c070838b07d1025e36594f3012d008e32f8215255a00fc05e87d30f22012404e80b31eba471c8da82252332008c0fb86150445089605e865f013a1e443e98215255a02cc8da803f0f1e1b2ca7991a5044a46ac43f92d909fa0e7c4078a92844b3d741e98049238e19b423f8223847a446210ac0bd0fa6012404e833f1fc608168e3815983fa46d2059c91d29d2327a04ec001013a17ec10286ed18920564a1780b32645081604e85fb0cbe05cc0ac870f045e3702101c9e914720b6c50941fd886e021a0fac42f010d06361788ade82e3389c0434165a6aa29720aec39d06b5055e3698c2e800b0b6400281f5156e07d416c818c81030204677400585b200141c4833e811b49ec3ab927c800b05c401f82d903fa00bc2ea8157000a05940fc815d045a02320aec7cb06aa1bb42ea92a902ba040a0b2c6ed02ca001a002c15705b200fc0fe802f185e0a2c00241718c0200fc16c81fd005e06940ab870b02ca30bc353818082cb1f2c2ea835502bb0b2cbbb41578f96055c16c803f03fa00bc2ea82031a82121c117835102ba16c20abc15705b20e2401f81fd005e07c407784d10baa039463586b9040a089c37b82cd256a0ad42af4157807e0b640fe802f0baa1f2c07780e518d608541018d412f7a18f424397c502ca2a9c1178ce91b82340c11f815702e1085601f82d903fa00bc376820581ca1ae4150800683fb335c0fad635067d07c616c8c17123907be43e82dc81ef03dcb1641eb8ece1db46f541e98cba049447c41e181da2aaa0d1c1a304a50756000806d86a201b20e6c00107f600f41d492a8838f27cc4f241c383aa03fc70a41bf9d5e021a0dec33d051e0152052c1f9014906c6000802e8103020402a417b883605ecac1406580ca13c20d6c1d70f55068602486ae833725ec0cd419f92f625e20cec97b2a91063e4bd878c827b25ec46b40478da2330a00bc0470002005a023c357039e03a49e5804680bb2bc428c403b80760172046c25d027900b6282808d005a42b20c6c641092d062e08192a9000d05ee0bd805c80d3136c3c8878f00d105ee01d803902f5061621e808682d705ac288418388361c6a0b0c2a909122c82061c001018503f63e886888187073c4c7818501fa060c0e780c3025e03ec1e0801c81fb004c07e8161100d06160e7858a81870474061418381d20abc07e937d039e0d4463c818683030ee43738c4882f30b64b42417785b2305a0bac0111a0d)) (q (ReplayFast.packedGroup 6 0x7540198157042e46ec571918482af3e5461c8f64817f00f405f4021a44a055c01e8001004202fe05f821704323e4a05fcf5b043646e2018d6bd0262221a010c001007a04542ea80210546008c9e987150d9a044c08182f8804311c403d8001007a04542ea824f03ea0a6c11d8b730042085c7c84021a21e41947ad91bb2346445c7f0914700420dfc01880bb017d07d602a824d045e59841a582170451075662b858727a5055e912814d829a000401e8115294600f44b7414d807a00040f98217007a3e4208acb33042e045209fc2d31c023174a4d8c18817f01ac3f194dc8167181c04e8608808b00d4a51804480e300fc0388743007e230c038c26105f258fca14403d807e5554000803d0e4e5064059839d07c2049402c868b197216a4111812917fe135c10081f501fe4f1403840b3807e0e7410180011186068c11d9531007a5554393823f0d160f8402c85a90166506403894f3029a0a12059c0590002230c0d1823b00da54c4102955516724f1405981d701fe08b4118813f017d00f601e9418829b5fbc56440bf80ce2df201ec1d519721cd436982b305460004aaa82250f321e6c0ab8829029a14642d885e1007a552c11580be844b13640008225034600fa112c24102af1b6415982052aaa089436b82a5166211c40ab8686854b555400587d6844b134c112428588ba117c603873b01561b4cb564239807e049402488c31ab25d9c1338934815f4e6411c805f007a1dec263835311be340405783b68473017c01e84c70daa1b449cc860b00ce257cbc942299f2a3d947cb8f2b1e2e38147c7420f99ba0a120c5c0cb00fa59ba0bdc001005e008c003416b841e2da2063cab9031500b62af84b1018e00b20a3c9b713ca14f44f540fba7b64e6c3e58227185e0d52005c00100162d9c345812501f60e7413c814682bb5f6c0334147afb608a207dc68b024a0e740058b670d1604940a38c71188e03ec4734147805e30bcb1f8d4080172e340008eb500160004345812502ba149c001400b800200fc345812507621a2c09294a325860ffc763800b045a21ac27e849d09dd03ee11f92a8819f03ec06740d794ba0192059c1d7028d02a606b80a9007e01640eb80b3003a03760008386816702a401f94390f26075c9aa80190c6e006401f85d507f62d3405940d780c602a406e80d702f6075c0d1811881af018c06180d681bb037430540a98152092c054816b010e555411c809b03ab075401f423980fa5b82105c87f2dc102a610581252aaa02a4152420baaaa08e4043416b807e000423c805907c6297403682a9000611e44be8a5d07c653cc1fd80872aaa0494105816a8553372c5ea41f583ea2da2094c1af034e230c09442a59772182a14cc6fb05110a4e5388a2f05d2277a0fcc01303f23392032c065010d098ea51804a82bf02440af412f80b22dbc683812e8467369413140ef9c8e39ac11940b78526005c149851d01de02dc14c82a50a7e51e401942a5853203bc14980b70a3a51e4455429981de582c05b40ef93d614e44f289eb0a5a0a4c077829913c50a76077829986a20ef2149c9b7052615144f542938526279428e9800852714ec4db4183826604bc02c8182835b4ddc63881ac800b0b64002818981d2062212bcd5904ae4f4a146d383194a0f7ca9a4289923a0c140014285930a38f20f2c9d703ca27c2140cb630005055630f815484ff03a41e6414d8e8a0532029c60100a5066e294819a826b000409a427d81fe0b5a13cce59188d09de1e4836682e7197c0b94275a9e64b0c15f42738a725b1a014c02929020a34056841119cd09be0008c1684d331c49b24233982a11f20eec3a3249906ee0008002837307740174181801e22ac01989d5136e150c2b4417f8b4a07ec16841679ab230320aac629037d052e1008260827717f42d840dd80c6014c6ac8e65009e018a029c0630602012406e80630ef6131caaa813b078e0acc621805310362d9c11d809d0e1e36940ff862b15fe37f209dc0dd00c6068c02484c72fb6310c02994bd05f60a5415b81b904990376031877b098e55543e58d4b0246047402f97810092052cbcb803d01ba1c3c04f81812a9e03a49d282b103760684150814d02aa0cd412692d9020a04ecb9597ad02ce2df40bf820b15b1059e17e8086829b08cc18e40dd80be018c091814b0092352c2fd87cb0e2a310c2d581b9029a37d4472816701b9097e0088ca08077047401d408598a6007404292ce84bb051402d81831acd02160428d6084b3249c043425786a60742129d73f04561b02124c35100a90916002800284871e2422141dfac8e18c40ef4229815e239a102c001283255547318204844703b402d42058446555410291f32832354c269821514ba0896be9803e842b555410a420584465554238868b0cfe08148f94223800250641ce83e107ca34fc11181af034e07d40944223a9e64d945b486d31aa62eaa10ac4710d1508161498cf8840700fc02c8123023a01fc65041f7abf625020facd271185060e00880e282c3349c724415989c24e3402a413583f20ea2048c1af0d3a378404840af824a02bc09a865f083d04d60928dec815f04946f68125073a0494bb3865f0cce20ac05781351a2102be01f879326fe1e84a2781cd0cbe00fc092879326fe326cbb383388007000c0ac8f5d02c2471c0928249047e) (q (ReplayFast.packedGroup 6 0xb04455807f14fa05240af80da81270984606808d836a0242042c3b902cd020e15a82b100ee031412681251ab101fe45288aa80f328c41388a7880e700cc4ea85410ad226da029d2c32f7a056c38780531a3e1b9cb3540539efe0052004c7cb0092001498f868b25d6180400a80530b0e002413589f708ce021a029c00500921a2c300801500a6021a02bc0050151009e01390648097008c3af804b1322015c275891c80af008c084805703e600ba02bc03f0097012401181090096015c01796a70519015e02c83e302463294a4f83bb025e05d411a87e08097012409883e30191004602b801100f2012c08094512879012e03f800b00f201cc02b865d028a0fac02597bd116a135c435407f80f201cc0d8407980ae002c1f193650cba30240d380dc80e7085402b801100922574a28808326c9015e000804912ba07a400ec33f0005004603f80730f8a1f44008856701de00740248005203a07f49494011802219740a28dde802301cc3e987d100f201fc0ed80110f8a1e3c0558e491be21024390805712c6480203fc00100c9007632e81452fda0074072809a80f3197403c804912ba01fc38680838d96002a03fd41900f301cc3e887c501d219740a2807f00f25fb404d407f81d2159c07d80e30812058203cc04904b10046041865d028a32840558e490cba0514039808300fe328400c86f31812528c1538011005e01e4005407f809219740a280730f8a020c07482a70fa21a2c03c81b9023a097409183e300fe328c6838567041d020e153865d028a012402d808300e61f4c3c8895d0d161b2c0f39365036a37141444083809219740a2802f07d6008c345407980922574aaa86cb04d1018e5b6808480bb32c400c805c80bf298c9124053879205c40498467050e277201dc6bd0bf100e69e98bac805b018cbed8039000254c401688e30076013e0e6800280775f6c095402d80720004a98802d0e365e0400a803b002a017cbc097db00ce000401e96d706da2c2cb1381632b025f3201dc20512c100e601c97db164a0acc09587268073000401e802d118600e4005802d11865f6c65c823b17fd00e615997db078e182cbe38b4b0ef6131c11c824719724ba422781ff1bfa2bfc0df402d856200b466280ae805b03b415a8015024e54c409180e900ee00ecbed839b05420b3c0709781020a017c3bd8119007201e40278049000e014c648824d2f8e2d2c728844f02a61584016407980ce1c9c04196d72f9a2df44f48507173205a40a980a30d7a49042b0800711bd01960368244800f592c01f400580922ae40468097007e002c000823d00e20fec24780c701d6055402a8e532eee00140658007071a560404d887f094a01e4032964b2aea35f2046c0eb000a032c003838d018e002c046823d0002055402a802f0baa10fc32f80cd25522a4c0b981af036a317a075c00b009205340658007071a00141058086800b032c003838d018e002c0468001010e03ac0248ab90132001401783910baa010464f82068197002c0638155010e089402480cb0002053410d8213007e1c6c0d1887f047a05ec5d840cb8446000406540fbac96158a065c09701960124bbb80c70016062407d823d29f103ee04b800b018e055406581890132012455c97770366015407d812b19ca00bc5a584c7052906ce00580cb0092197cbda8ded094d0626ac0805f0371032e00585fd0c020124bbb80c702aa021c11281b30002023411e822300aa08a45d880cb1bea0a2c1478291123a2df42088059031108a6000800b011a055403e809b0426201c01f422580022baa0d9c0c70365088e005807b0119086e005955502aa0004109417b80925ddc1908cc516f9055603b8096818f002c123808c812f002c046c04902f6025c0468001073a00bcbbb80fa811b00042fe809702f6053416a80c7047605541c68007042602344f542138262088a0aac049005e05540df8263042604ea063c225043605ec063838d000e088eb5e8998818f17f404b817b005e4e6c1138c2f018e088a10dc21b044b0ac4111c0490499086e0bd8130818f012411d829b018d05ee04b803d009206fc10d817b053609340aa95a7051e04ec617978325b1086e01f804904be337c02c8e7282f700fc01e8cc5029a092402481bf04b20534b258c36829b0124000977700460ad4159824d029a00f401f82a3037e068c18f95a6829b000415a802300922ae4b5e813113320534151817a826f1ccc09b4219a85a04d4a3641f587da00520eace7b25510126024800a81830d6c1f38014817b0c04059c39d016604c41f28d3e81670e7405983e51a76506204ec0191a15024e23a89e6802b000404984eb0002024c473809d017a075400c8015098e03020eac8e7012602740ea8b8f0005075635c80939936276452285870c16291c03385ef03c6024c0ea8a0b184e268c45395cf26d6290a0eac2f1012729145e4833714320de456f8c17148629244e08093043e31845a04149829241c20abd1d32342108c8d84115842e316a05fc5ed0be227a205ecaa10005023608a9225056202fc0928157111a023405e91fa82af47e4446808c822b507491240bf873a4892046ca6b011902ce4468726804319dc4f340078042489400080bf2aaa045415a82b1054202cc9cd800712fe0c340248ab8816702fcaaa81150baa02cc011812504ae) (ReplayFast.packedGroup 6 0xdc4f289e70f1626dc4cc81a5005600e44e94005800a005401a88df0032001c00d8009003a00445ae802f0d96323a017c01b008a0f2a00ec02d000b237c02480350012001401f83fb1572513c0274005800a022c003803511be00644f58011136e2d7400e964b0262071c0a380d10b5e05ba00ec007006a237c00c801116ba001400d899900ee34f2008c06511bd001646f8065006a237c00d8007003227ac018800916ba3da4024824d043e00444ee83c913d2275c3dd800515725ddc02589e10dbe007401786cb00a607348c78fdb230210dc08392d92305014e1138ce5046a04ea00ec65506c2078c9cd825b2d3620d44ea8733031d006600d81a0800f00d4018801b04d6014c1868007034228ea003c053061a0194029803104d6002451c87af003a001c0e389bf0cc2231c465890f061a012401a85e30036000c10b81cd0ebe03e436f954100321ad450b815107f622b2003c053061a00c41358009147200d42f180072aa203e44b381ad1411007602980090039014e018826d003600245759531175626c401dc2ed000500d600d8009006a00ec4f48b7915d628e201dc03b0e9600d4018801b00a624f400589d713ce4dac1b98c172a620dc44f287910f1e26dc4cc81a512d600ac46389d3109e5a6c16989d5168a09eca69405380761ebc018801b04da014c9b58aeb182e54c454289cb011200fc4d8896b0a26232c195811b144608dc508405380160c3201dc035003600dc01d830d03da28ea01dcaeb2fc22e1a01bc9eb15be275a01ac36b0016237a018c00913a2006c018800114062bac4f882e9000500c600d88df26d627fc01880091756237c4e88a01133600dc4f682f713a200245d58a010062266c01b89ed11be00d40c68b86806f17bc05c820d18f500d64dc80311336072c0048bab13a20bb450085ef0f72237c4b5853d1196231c030811b109e1e1436f89ed13f60bc411b930513de09ec09c832b062500c661388de801b57cc465890f108e1ee417280f52c4a003408883f68037006c4e88009003627a41a28351067a0d4c4db89d713aa27ac3dd803113ca00dc01a833f179d00de46386608063006c1a88345136e275c0e2800913d21eec1a989eb067a275446f8325006200d4431891b189604dc16c8293000e599a01ac00913d2213c00c959f0dba1b8413d965f13a500c600d834511be012414389dd014e19544c080370bc60d444db833d13aa04e41a989eb0e66275c0e2800913d21eec1928999067e344c0cf886710d2218c4e9890f2b220064b2980f30dba27846e294a30baa13ca00dc34500360d4c19e8351061a0c9400489b913e228144f78a0305d2064c4348865119e2184481813713f200c401a8661038d00d6024828700d227dc4fe8251010d00c64f8819310d2233c43181c50012280c3dd804913f61b7c0ce86490cc227fc07e85e32b15006e1a9833d06a200241358a3b137e285c51c87af0e6604e400d80f90dbe00644638031126e071c60e8580806309ac1868049050e28b4b25826b074e01d44d0401b86a209ac4df833d142e04e41a98a3b0e66002451c87af061a0124192801b074e26840188c3d006a071c1438069145a28cc053814114121d7c14b8adc806b0e9c0048a390f5e25ac46580010536046c9828a0880631ebc01d401b84d6002451c835314761ebc19e8a1706a226fc1928001003637f409b891b00321b84bd58a0880370404004806f01da071c3af8109026230740e68a09006a0794691856321a900663998361109e04f412a947a8013002400c858711bd0066000801900e2014c018801b00ba019c10c881f27d9006e366829f032a006c0bf886b1091017600480310dda01c43668c9303f2017403f805306aa161c039888715aa00fca418c691a7900c603f80710d9a324c36b858700a62b5400c8073007e1ad400492c3012e023ca368067181a23ec12987ad0f9a2f1c10f80ad00f61d240184019810a01cc01f805301060e3400c8090812f57ec3948daf045e33a200cc12500a657ec03f80190f9a2a042e7851e803301cc2c3826500e21b5c00488ab00a62b5401988872bf600fc35a8003022a279c3d89619022e131400c81ee8123014c039803f0106320c038408580e2014c41581f71a71020e78081f480ff014c9c24021a406144c010920480e701cca16946d00e22bec11781fb1a7101ee598803313aa150496089b680e7014cafd8073006a31c405e8c8104cd01ce02980b3018101c602987268033029400c8ace80a700242c38071047e08ec03d85d50226095c09a8033276a014c13f800302a2085c5eb4053801201ec6ac85d500e204d431e93b52f7a08bc67481132a5a16c411f8257047608ac10f8587166201cc69d82c1110e076c3c78d3d0f520a8402940738012161c5988f6900fe04c409980d1038201cc10b800280ff161c0048887196634f203dc071045e01ec68f812a80f701c411d823f047a08ac116821f0b0e00242d383b90d9a35c46d28267036a02b467380911942377c59880d104063da40c0820d04224332038c07105660a6c1198009010a17fc03d86e70206074a03dcc9305f2121c376810280e30024042812501060934049807119264ab40b240718012020c0498085024a09340e885ff00e250b42c385ab0d9a06f402a807b019a3434148828b0ec22a4c31e85dd0f26)))) (q (q (ReplayFast.packedGroup 6 0x93c27b8be1043e017c03485491356010ca1681dd134d017e02a8997065615140338adb124a22443d8863117c2268c4d4838f088a11040358617121220c43f28405088e0e7402f406f80ce021c3188049004a26bc02a899700de01a41fa89a9134e193c4c5899f06560bfc0048923136623dc22185ef133101be0438025135e01bc2a4807100f3262c4cf4071935226ac02a899700ce1ec419582ff1242246c487800913661b7c35e819d0ce61c22037c025135e0764040404980aa265c0338087013618c42a280458cd202c403387b100aa265ca16945b043e2f844cf402580ce01240408055132e52144648903102a231c427853d0112093c19b899f01ce06a463383852b3e53744188045004a02ec404404580aa265c0228587136501b6328899a80ab015400b89b480ab02040bb80812f5e26cc043806700aa26bc4cc85ef005d015640c8080809311dc0434047868208ac01e403f8dc20b8c2f78de6805b008c016403d800e093201cc5f300f1006e00880873002155400d8039283200f201cc3530f8e1ddc39c85091c7a163a00dd8010a12006c01c803d800e3aba01cd8010aaa5062011c039055a000c0038039055a00f409283c900de1bec03882b3056a04a401f8099260a008c086806d0346070c13e93d50f5603fca2e8dff125e07ec09a81d7156201540c880cf008e04fca4d84af093201f45979071163a012203ec07d05d202d421492910bde017203ec429136d011e02384c880472e5c011403f80720ab4027803e80e30a8c01c406f997200d202cc9b305c2284a02ac40b1bb501268a9839323b900e601c8049007a0004094803f00aa13e4002804f2c7e02343ba4055809232e40424039807202a2024c07d007201f411d8055007e00f43c184e109c601f411d805903222cec0908235045a070c07f875f138a01bc0f0804902b237342a7807080fb029414d812500fa000405340a9824a01f2053c03f0252001402c92a902961e84a2e40a5800e049412640a3845e08b409a8950811b21ac17c407d800e1e7a027cc270012013a024cd3b00b6012203cc0bf0139011e00b887f0da21dcc00d80170a02153c27b80790ee21b5415a82a300fa0234023840703d603542ed816a80fb506491290130546000403e90a3023e49c48b691bb0972146c5b582e3161d01f6a0c81852449006e00d807980f2152c71e85590ee61dc403e857c80f3152c3b987710fa9002e005807880bf002c02f409f801629ba04ec00b13cd026e00581ce803f002c00f4033801600ca04cc00b0505025e005821c8127002c06c409180160882047c00b2dc902360058a5c8117002c58b4085801622aa041c00b12f900d600580348103002c443407f80161e2a03dc00b2dcd01de0058a9a80eb002c9e940738016182a038c00b0fad019e00589b080cb002c5114063801628da02ec00b1685014e0058acc8083002c64e4027801632b200dc0172e45001e00d80171b96001400d8007047a2a4c65d96f28033002c00c8ad08037002c11e8247049601dc00d80050012009c01e80010b1a1bc401a80330262354c14080870eae18c442291c8804f006c1238027047a001400d800700ee0334270402780ee015200dc01b000e1b4c11e8dcb0742001200dc0070da61b5c151823d048e01dc00283a105f2050c0da8080800f08f4123824b00ee001c0138017013250641518087000a0024156942d0126222460c86db26721a84046851904024ed4020801b03e213a2013c007047a091c125809b10fe009c0298007000a342495640538016506415188290e424dac2b3805301ad009e43f80872832091c1258bb08043002c4224007801600240028021000e08f4123807700021634378805d110e00d403080d3004e42ba010c00b000e08f4123824b00ee00240028001184e0154049858d03aa5bcc3338c93037a0a2c59893b5004101864db80578016272c13889be800f002c1238077000e0ef440c9419115613e4a768248800f002c00383472832018403b88e11155001e0059419047a001ca0c806100ee018c02b800111c25af44d44063a8321a02030c00b047a091c1258077000a0024a16806100c6019400f806701865064043818700020cfc0ab40678496091c11e8061000a0194a0c8087013621fc0a787211761019611e82470496005c1db8dcb1525018e005823d000a50b452e4061800a0004378405d801629bc00286f11135016e00580a88027004c098405193ae01444d0402381e2016a005c0010016008c0024053a85a0012018c031024a042c757805320424034213941d2039014e75782c900a6507494940538856507493240318002004e01680ed03ae3324bb980c3002606b40708bfb2aa24d54a1c8b3904ee1e4c5c78087031600c410481d7005a332404e8004809750e43c9814503ae350c09680ab00c500763d786df01ee00740cb875d115e19bc48540498602398a009c0131966075c66440378daa1f0c0258583006e0122025c00115a901264688001013d011619581368073080c0164037824a18ca01ac0090bed00c602495bc805f11dc0ef402b88ee09ca00fc009094500763d7819a803703a419140198c622b32008c009024a005400f847104f1001e002942d0012005430583c308dd001600080310036002401a800713d224f4002836b26d62bac60b953106e2) (q (ReplayFast.packedGroup 5 0xcf44f089d3109e2754a21947b043e0f0a00dc005003227ac012800b13d20bac0e4801b16ba2464432890316ba27ac04e89db012202dc44184511316278a00dc125000a00644f58025001627a417581c9008e276c0488c6913aa02dc67f401981420d4c0058025006e27a417581ba802f0cdc00240138f661ccc087819c801f006419f400b8016003c04b89d6801f004c031800f0022275c3de801b0396587c46588c7121e213c01a85ef05da25cc06f826d10ae1c445178a090d7a27c4518878514760d4c00b803d068626fc10f8a17062e09ec0009304803700d40318013001e275c2f78a2f00360d2404388cb119a243c47b801f003a28ea00fc6bd0c62090c4c9401d93ae018c0078013145e020400d834904da27c4465890f007e282400882f306a6028c01e401b8a6a14dc51d8017137d006601181788027004c04089d7006a0bb40dd4013805a05f2007c08f146a002e005800f009a006400080128033003c00580511451003e004800b001e01cc0ae89d6801f002c03980931f3d002e043801b0016002400780c300320fd4a7f8063147628e45198025146228bc35e801c8033003c0618009003200840dd40198016006c00c400f8016006c00780630033275c01a80330bde28b40cc8a32801f0024005801b024a0fd40038019001e00140eb827508c203fc02587a70305003e24d89d7001e018c19f89bf147228ec518807b146600942f786312d221cc4b29902102c658843b14019800e006c00581250aca5064493400b8032002c01a829925f2127424f81b7000900660058019003e1404be9401fa7061e44a1c40198016040401680188017002c01a4019825a00c49f8400b8016018c00d812513ae17bc37d8a3b145e18c435e92972536022c36d400b80161524be9400b8012006400d800b0a9204940318a3b0c6226fc2a29292801700d44eb8027003e02143db800f00ae002c040833f2a15009e007809f0042014c02e80270b12010200cc035053a1534061801b024a275c000803b13522b4400c853f252500e637d80388087016470480258102009405089b4804b019c043805f135e11dc02a8997035600440248025135a1d2c318804515ca158c0d483251df6267c19b806d0085017e00d89b526aa011604380670c62012401289ad00aa265c4d0832d28b201dc02289a6809300944d68055132e149429889af003626d2021c025135a1cc402a80670f7a265c5b08095118e120c09e804315f226ca021c6e10dbe267497c89aa804b00944cd806704da2662012c025136a010c05089a080870dac040402580f201bc4d18055132e021c2a280670c62012401289af0f62) (ReplayFast.packedGroup 3 0x12009c00b00c209c41938064802300e401a400d8022006c17b800c80230084012801b003a007c00c800d2c620044002833716121ccc043809d00560c9401e82f1026a355a006c009004200944f480170032007c00e9631003602741a289b703e2020c006858517162e4446380b70c6200bc33980128043007400d801f04de2c4200cc01913d5007e00c801f13d5005e00b801a803f021c00d801d0106027431889e50352005c4ea401d80364dac1a2801b801200644f48005003601cc4ec8039003a0d440148c69240500764f4801913d6009400d89d9001600e4039800505d607245ae89b71232480cb8f96eb10c6))) (q (ReplayFast.packedGroup 2 0x16c003800d000a000400480751a61001e0008005001201d403f8bcb009d00160008005184e003401681150005001600481bb000a003400582e7010100160dd800f05b200b409882b50016001c09282b1006a01846a98327000a004c4ea400582da001200ec1350009006e378800480330f0c00240179aae) (q (ReplayFast.packedGroup 1 0x4002839d0012001c0058c27002e006c006801d0086000a005c009000a01cc005801124060db40014007805a00240028073047600647804005800a) (ReplayFast.packedGroup 0 0x5002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34652 : (runProg 6 (evenMask 217) (s34652,get4 s34652 0) p34652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h44 h72 h82 h86 h88 h90 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z6997,(R u1 Z3 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4810 u8 8) u72 72),(R (R Z7723 u44 44) u108 108),(R (R Z964 u81 81) u84 84)⟩,⟨Z1894,(R Z5455 u102 102),Z1894,Z1894⟩,⟨Z2690,Z6312,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z233 65),Z3647,Z7131,(R u65 Z233 65)⟩,⟨(R Z1256 u26 26),(R (R Z4895 u8 8) u72 72),(R Z7831 u104 104),(R Z1256 u26 26)⟩,⟨(R Z2055 u8 8),(R Z5722 u102 102),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2880,Z6532,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z545 79),Z3845,(R (R Z7388 u44 44) u108 108),(R u79 Z545 79)⟩,⟨(R u90 Z1436 90),Z5049,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2326,Z5820,Z2326,Z2326⟩,⟨Z3082,Z6700,Z3082,Z3082⟩⟩,⟨⟨Z712,Z4524,Z7634,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5209 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u44 44),Z6030,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6846,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7029 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1037,(R (R Z4845 u8 8) u72 72),Z7745,Z1037⟩,⟨Z1929,Z5604,Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6412,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,(R Z7155 u104 104),(R u15 Z315 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4927 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2125,Z5742,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6566,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z599,Z3876,Z7445,Z599⟩,⟨Z1497,Z5116,Z1497,Z1497⟩,⟨Z2350,Z5841,Z2350,Z2350⟩,⟨(R Z3118 u108 108),Z6729,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4740 u8 8) u72 72),Z7651,(R u15 Z741 15)⟩,⟨Z1765,(R Z5253 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2519 49),(R (R Z6083 u44 44) u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3257 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R Z7075 u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),(R (R Z4863 u8 8) u72 72),Z7765,(R u86 Z1110 86)⟩,⟨Z1945,Z5653,Z1945,Z1945⟩,⟨(R u86 Z2783 86),Z6456,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3743,Z7295,(R u65 Z434 65)⟩,⟨Z1364,Z4991,Z1364,Z1364⟩,⟨Z2155,Z5778,Z2155,Z2155⟩,⟨(R Z2988 u26 26),(R (R Z6612 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4000 u8 8) u72 72),Z7486,(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),Z5144,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2366,Z5863,Z2366,Z2366⟩,⟨(R u127 Z3163 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R (R Z4758 u8 8) u72 72),Z7677,Z758⟩,⟨Z1813,(R Z5274 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2595 49),Z6128,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3274 63),Z6924,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3613,(R Z7111 u104 104),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z1176 u88 88),(R (R Z4879 u8 8) u72 72),(R Z7801 u104 104),(R Z1176 u88 88)⟩,⟨(R Z2027 u104 104),Z5698,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z6494,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3794,(R (R Z7348 u44 44) u108 108),(R u90 Z488 90)⟩,⟨Z1402,(R Z5023 u102 102),Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R Z5800 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6674 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z685,(R Z4204 u84 84),(R (R Z7600 u44 44) u108 108),Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2397,Z5960,Z2397,Z2397⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4778 u8 8) u72 72) u84 84),Z7695,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,(R Z5293 u84 84),Z1848,Z1848⟩,⟨Z2645,Z6163,Z2645,Z2645⟩,⟨Z3324,(R Z6975 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7007,(R u1 Z8 1)⟩,⟨(R Z969 u81 81),(R (R Z4827 u8 8) u72 72),Z7727,(R Z969 u81 81)⟩,⟨Z1912,(R Z5477 u102 102),Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u114 114),(R (R Z6330 u44 44) u108 108),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩⟩,⟨⟨Z244,Z3663,Z7135,Z244⟩,⟨(R u90 Z1264 90),(R (R Z4900 u8 8) u72 72),(R (R Z7835 u44 44) u108 108),(R u90 Z1264 90)⟩,⟨Z2104,Z5726,Z2104,Z2104⟩,⟨(R Z2907 u88 88),Z6539,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3854,Z7395,(R u79 Z556 79)⟩,⟨Z1452,(R Z5061 u84 84),Z1452,Z1452⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨(R Z3092 u44 44),Z6712,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z719,Z4624,(R (R Z7638 u44 44) u108 108),Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5215 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6054,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),Z6853,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7034,(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),(R (R Z4849 u8 8) u72 72),(R Z7751 u104 104),(R Z1048 u22 22)⟩,⟨Z1933,Z5615,Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R Z6423 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3704,Z7159,(R u79 Z340 79)⟩,⟨(R u90 Z1327 90),(R Z4934 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2133,Z5749,Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z608,Z3880,Z7451,Z608⟩,⟨Z1504,Z5128,Z1504,Z1504⟩,⟨Z2354,Z5845,Z2354,Z2354⟩,⟨(R Z3122 u108 108),Z6738,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4744 u8 8) u72 72),(R Z7660 u104 104),(R u79 Z745 79)⟩,⟨Z1787,(R Z5258 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2532 113),Z6095,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6881,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z7079,(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z4867 u8 8) u72 72),(R (R Z7771 u44 44) u108 108),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1978,Z5657,Z1978,Z1978⟩,⟨Z2806,(R Z6466 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R (R Z7327 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1376,(R Z5003 u102 102),Z1376,Z1376⟩,⟨Z2168,Z5782,Z2168,Z2168⟩,⟨Z2992,Z6623,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4016 u8 8) u72 72) u102 102),(R (R Z7573 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),(R Z5148 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2375,Z5867,Z2375,Z2375⟩,⟨Z3175,Z6807,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4764 u8 8) u72 72),(R (R Z7681 u44 44) u108 108),(R u15 Z764 15)⟩,⟨Z1818,(R (R Z5278 u84 84) u102 102),Z1818,Z1818⟩,⟨(R u49 Z2607 49),Z6136,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3294 127),Z6930,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3618,Z7115,(R u1 Z199 1)⟩,⟨Z1181,(R (R Z4883 u8 8) u72 72),(R (R Z7810 u44 44) u108 108),Z1181⟩,⟨Z2032,(R Z5708 u102 102),Z2032,Z2032⟩,⟨(R u127 Z2852 127),Z6510,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3810,(R Z7355 u104 104),(R u90 Z497 90)⟩,⟨Z1412,(R Z5028 u102 102),Z1412,Z1412⟩,⟨Z2229,(R Z5804 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z691,(R Z4224 u84 84),(R Z7614 u104 104),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5174,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,Z5985,Z2401,Z2401⟩,⟨Z3211,(R (R Z6834 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z926,(R (R (R Z4782 u8 8) u72 72) u84 84),(R (R Z7700 u44 44) u108 108),Z926⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5297 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7014,(R u1 Z18 1)⟩,⟨Z978,(R (R Z4835 u8 8) u72 72),Z7731,Z978⟩,⟨(R Z1919 u102 102),Z5502,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2705 49),Z6338,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3677,Z7146,(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1271 90),Z4908,(R (R Z7843 u44 44) u108 108),(R u90 Z1271 90)⟩,⟨Z2110,Z5732,Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6551 u44 44) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z568,Z3861,(R (R Z7418 u44 44) u108 108),Z568⟩,⟨Z1465,(R Z5069 u84 84),Z1465,Z1465⟩,⟨Z2341,Z5830,Z2341,Z2341⟩,⟨(R Z3096 u44 44),Z6720,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z723,Z4668,Z7642,Z723⟩,⟨Z1733,(R (R Z5238 u84 84) u102 102),Z1733,Z1733⟩,⟨(R (R Z2505 u104 104) u108 108),Z6062,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7061 u104 104),(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R (R Z4853 u8 8) u72 72),Z7755,(R u86 Z1057 86)⟩,⟨Z1937,Z5627,Z1937,Z1937⟩,⟨Z2767,(R (R Z6430 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z346 79),Z3718,(R (R Z7165 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z4963,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2141,(R Z5755 u102 102),Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z615 u108 108),Z3884,(R (R (R Z7469 u44 44) u104 104) u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5135,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4748 u8 8) u72 72),Z7666,(R u79 Z749 79)⟩,⟨Z1797,(R Z5264 u84 84),Z1797,Z1797⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6108,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3266 63),Z6891,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z161,Z3591,Z7099,Z161⟩,⟨(R u24 Z1130 24),(R (R (R Z4871 u8 8) u72 72) u102 102),(R (R Z7787 u44 44) u108 108),(R u24 Z1130 24)⟩,⟨Z2001,(R Z5663 u102 102),Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R (R Z6476 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z459,Z3763,(R Z7336 u104 104),Z459⟩,⟨Z1389,Z5011,Z1389,Z1389⟩,⟨Z2172,(R Z5791 u102 102),Z2172,Z2172⟩,⟨(R u90 Z2998 90),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4032 u8 8) u72 72),Z7582,(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5156,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2381,Z5872,Z2381,Z2381⟩,⟨Z3188,Z6815,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4769 u8 8) u72 72) u84 84),Z7686,(R u79 Z787 79)⟩,⟨Z1824,(R (R Z5282 u84 84) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2622 113),Z6146,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),Z6962,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3633,(R (R Z7123 u44 44) u108 108),(R u1 Z211 1)⟩,⟨(R u24 Z1200 24),(R (R Z4887 u8 8) u72 72),(R Z7821 u104 104),(R u24 Z1200 24)⟩,⟨Z2038,Z5714,Z2038,Z2038⟩,⟨(R u24 Z2863 24),(R (R Z6516 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z507 u66 66),Z3817,Z7361,(R Z507 u66 66)⟩,⟨(R u90 Z1421 90),Z5033,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2238 u108 108),(R Z5809 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z697,(R Z4248 u84 84),(R (R Z7623 u44 44) u108 108),Z697⟩,⟨(R Z1653 u88 88),Z5179,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z6838,Z3220,Z3220⟩⟩,⟨⟨Z937,(R (R Z4802 u8 8) u72 72),Z7710,Z937⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5305 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2666,(R (R Z6274 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3357,(R Z6985 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7020 u104 104),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),(R (R Z4839 u8 8) u72 72),Z7738,(R u24 Z988 24)⟩,⟨Z1925,Z5597,Z1925,Z1925⟩,⟨(R u113 Z2727 113),Z6348,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3686,Z7150,(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4920,(R (R Z7847 u44 44) u108 108),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2116,Z5738,Z2116,Z2116⟩,⟨(R u49 Z2920 49),Z6559,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3868,(R (R Z7429 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1478,Z5091,Z1478,Z1478⟩,⟨Z2345,Z5835,Z2345,Z2345⟩,⟨Z3108,Z6725,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4734 u8 8) u72 72) u84 84),(R (R Z7647 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1737,(R Z5246 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2513 49),Z6072,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3253 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,Z7067,(R u65 Z115 65)⟩,⟨(R Z1075 u81 81),(R (R Z4857 u8 8) u72 72),(R (R Z7761 u44 44) u108 108),(R Z1075 u81 81)⟩,⟨Z1941,Z5643,Z1941,Z1941⟩,⟨(R Z2777 u22 22),Z6444,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,Z7169,(R u1 Z411 1)⟩,⟨Z1341,Z4984,Z1341,Z1341⟩,⟨Z2145,Z5761,Z2145,Z2145⟩,⟨Z2968,Z6607,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3976 u8 8) u72 72),(R (R Z7479 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1529,Z5140,Z1529,Z1529⟩,⟨Z2362,Z5858,Z2362,Z2362⟩,⟨(R u127 Z3152 127),Z6777,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4753 u8 8) u72 72),(R Z7670 u104 104),(R u79 Z753 79)⟩,⟨Z1801,(R (R Z5268 u84 84) u102 102),Z1801,Z1801⟩,⟨(R u49 Z2546 49),Z6118,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z6898,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z176,Z3598,Z7104,Z176⟩,⟨Z1148,(R (R (R Z4875 u8 8) u72 72) u102 102),Z7793,Z1148⟩,⟨Z2019,(R Z5679 u102 102),Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6486,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3771,Z7342,(R Z483 u26 26)⟩,⟨Z1394,Z5015,Z1394,Z1394⟩,⟨Z2182,(R Z5795 u102 102),Z2182,Z2182⟩,⟨(R u90 Z3010 90),(R (R Z6655 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z676,(R (R Z4048 u8 8) u72 72),Z7594,Z676⟩,⟨Z1553,(R Z5160 u102 102),Z1553,Z1553⟩,⟨Z2390,Z5931,Z2390,Z2390⟩,⟨Z3196,Z6819,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4774 u8 8) u72 72) u84 84),(R Z7690 u104 104),(R u79 Z794 79)⟩,⟨Z1831,(R Z5287 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,Z6967,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3641,Z7127,(R u65 Z225 65)⟩,⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),(R (R Z4891 u8 8) u72 72),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨Z2047,(R Z5718 u102 102),Z2047,Z2047⟩,⟨Z2873,Z6526,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R Z7380 u104 104),(R u15 Z531 15)⟩,⟨Z1427,Z5043,Z1427,Z1427⟩,⟨Z2300,(R Z5814 u102 102),Z2300,Z2300⟩,⟨Z3068,(R (R Z6688 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z706,Z4340,Z7630,Z706⟩,⟨(R Z1657 u88 88),Z5186,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6012 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,Z6842,Z3226,Z3226⟩⟩,⟨⟨Z960,(R (R Z4806 u8 8) u72 72),(R Z7716 u104 104),Z960⟩,⟨Z1880,(R Z5310 u84 84),Z1880,Z1880⟩,⟨Z2671,Z6302,Z2671,Z2671⟩,⟨Z3375,Z6990,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z6998,(R u1 Z4 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4811 u8 8) u72 72),(R (R Z7724 u44 44) u108 108),(R (R Z965 u81 81) u84 84)⟩,⟨Z1896,Z5457,Z1896,Z1896⟩,⟨(R Z2694 u114 114),Z6320,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R (R Z7132 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),(R (R Z4897 u8 8) u72 72),(R Z7832 u104 104),(R Z1259 u26 26)⟩,⟨Z2083,(R Z5723 u102 102),Z2083,Z2083⟩,⟨Z2886,Z6534,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z550 79),Z3847,(R (R Z7389 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1439,Z5051,Z1439,Z1439⟩,⟨Z2327,Z5823,Z2327,Z2327⟩,⟨Z3084,Z6702,Z3084,Z3084⟩⟩,⟨⟨Z715,Z4532,Z7635,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6032,Z2478,Z2478⟩,⟨(R u63 Z3235 63),Z6847,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z7030 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),(R (R Z4846 u8 8) u72 72),Z7746,(R Z1044 u22 22)⟩,⟨Z1930,Z5606,Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z6414,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3699,(R Z7156 u104 104),(R u15 Z317 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z4928 u84 84) u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2128,Z5743,Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z602,Z3877,(R Z7446 u104 104),Z602⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨Z2351,Z5842,Z2351,Z2351⟩,⟨Z3119,Z6733,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4741 u8 8) u72 72),(R Z7653 u104 104),(R u79 Z742 79)⟩,⟨Z1770,(R Z5255 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R (R Z6084 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,Z7076,(R u65 Z127 65)⟩,⟨(R u86 Z1111 86),(R (R Z4864 u8 8) u72 72),Z7766,(R u86 Z1111 86)⟩,⟨Z1948,(R Z5654 u102 102),Z1948,Z1948⟩,⟨(R u86 Z2788 86),Z6458,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R (R Z7302 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1366,(R Z4993 u102 102),Z1366,Z1366⟩,⟨Z2156,Z5779,Z2156,Z2156⟩,⟨(R Z2989 u26 26),Z6615,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4004 u8 8) u72 72),Z7488,(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),Z5145,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2367,Z5864,Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z6789,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4759 u8 8) u72 72) u102 102),(R (R Z7678 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1814,(R Z5275 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2596 49),Z6130,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),(R Z6925 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z3614,Z7112,(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨(R Z1177 u88 88),(R (R Z4880 u8 8) u72 72),(R (R Z7803 u44 44) u108 108),(R Z1177 u88 88)⟩,⟨(R Z2028 u104 104),Z5704,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z6496,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z489,Z3795,Z7350,Z489⟩,⟨Z1403,(R Z5025 u102 102),Z1403,Z1403⟩,⟨(R Z2188 u108 108),(R Z5801 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6675 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z688,(R Z4208 u84 84),Z7601,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5167,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2398 u102 102),Z5970,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨Z917,(R (R (R Z4779 u8 8) u72 72) u84 84),Z7696,Z917⟩,⟨Z1854,(R Z5294 u84 84),Z1854,Z1854⟩,⟨Z2647,Z6164,Z2647,Z2647⟩,⟨Z3325,(R (R Z6977 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7009 u104 104),(R u1 Z9 1)⟩,⟨(R u24 Z975 24),(R (R Z4828 u8 8) u72 72),Z7728,(R u24 Z975 24)⟩,⟨Z1913,(R Z5478 u102 102),Z1913,Z1913⟩,⟨(R (R Z2699 u84 84) u114 114),(R (R Z6331 u44 44) u108 108),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩⟩,⟨⟨Z247,Z3665,Z7136,Z247⟩,⟨(R u90 Z1265 90),(R (R Z4901 u8 8) u72 72),(R (R Z7836 u44 44) u108 108),(R u90 Z1265 90)⟩,⟨Z2107,Z5727,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),Z6540,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3858,Z7396,(R u79 Z557 79)⟩,⟨Z1454,(R Z5062 u84 84),Z1454,Z1454⟩,⟨Z2331,Z5827,Z2331,Z2331⟩,⟨Z3093,Z6713,Z3093,Z3093⟩⟩,⟨⟨Z720,Z4644,Z7639,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5235 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6056,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3242 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7055,Z88⟩,⟨(R u86 Z1051 86),(R (R (R Z4850 u8 8) u72 72) u102 102),(R Z7752 u104 104),(R u86 Z1051 86)⟩,⟨Z1934,(R Z5618 u102 102),Z1934,Z1934⟩,⟨Z2750,(R Z6424 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3706,Z7162,(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4935 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2134,Z5750,Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z612,Z3881,(R (R Z7456 u44 44) u108 108),Z612⟩,⟨Z1510,(R Z5129 u102 102),Z1510,Z1510⟩,⟨Z2355,Z5848,Z2355,Z2355⟩,⟨(R Z3123 u108 108),(R Z6741 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4745 u8 8) u72 72),(R (R Z7662 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1788,(R (R Z5259 u84 84) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6883,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3579,Z7080,Z139⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z4868 u8 8) u72 72) u102 102),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1983,Z5659,Z1983,Z1983⟩,⟨(R u63 Z2808 63),Z6470,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3760,Z7329,(R u65 Z450 65)⟩,⟨Z1382,Z5008,Z1382,Z1382⟩,⟨Z2169,Z5785,Z2169,Z2169⟩,⟨Z2994,Z6624,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4020 u8 8) u72 72),Z7575,(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z5149,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2377,Z5868,Z2377,Z2377⟩,⟨Z3177,Z6808,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4765 u8 8) u72 72),Z7683,(R u15 Z765 15)⟩,⟨Z1819,(R (R Z5279 u84 84) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2609 49),Z6138,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),Z6931,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3619,Z7117,(R u1 Z200 1)⟩,⟨(R u24 Z1187 24),(R (R Z4884 u8 8) u72 72),(R (R Z7811 u44 44) u108 108),(R u24 Z1187 24)⟩,⟨Z2033,Z5709,Z2033,Z2033⟩,⟨Z2855,Z6512,Z2855,Z2855⟩⟩,⟨⟨Z498,Z3813,(R (R Z7357 u44 44) u108 108),Z498⟩,⟨Z1413,Z5030,Z1413,Z1413⟩,⟨Z2235,(R Z5806 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,(R Z4228 u84 84),(R Z7615 u104 104),Z694⟩,⟨Z1606,Z5176,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5986,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,Z6835,Z3214,Z3214⟩⟩,⟨⟨Z934,(R (R (R Z4783 u8 8) u72 72) u84 84),Z7701,Z934⟩,⟨(R Z1867 u104 104),(R Z5298 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2658,Z6256,Z2658,Z2658⟩,⟨Z3352,Z6981,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R (R (R Z7017 u44 44) u104 104) u108 108),(R u65 Z24 65)⟩,⟨Z979,(R (R Z4836 u8 8) u72 72),Z7732,Z979⟩,⟨(R Z1920 u102 102),Z5505,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),Z6342,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3682,(R (R Z7147 u44 44) u108 108),(R (R Z271 u8 8) u22 22)⟩,⟨Z1277,Z4909,(R (R Z7844 u44 44) u108 108),Z1277⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨Z2912,(R (R Z6552 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z576,Z3863,Z7421,Z576⟩,⟨Z1470,(R Z5071 u84 84),Z1470,Z1470⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6721,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4676,Z7644,(R u15 Z726 15)⟩,⟨Z1734,(R Z5243 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2509 49),Z6063,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z6866 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R (R Z7063 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u86 Z1058 86),(R (R Z4854 u8 8) u72 72),Z7758,(R u86 Z1058 86)⟩,⟨Z1938,Z5635,Z1938,Z1938⟩,⟨Z2774,(R (R Z6431 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R Z349 u72 72),Z3719,(R (R Z7166 u44 44) u108 108),(R Z349 u72 72)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z4979,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2142,(R Z5756 u102 102),Z2142,Z2142⟩,⟨Z2961,Z6596,Z2961,Z2961⟩⟩,⟨⟨(R Z616 u108 108),Z3885,(R Z7470 u104 104),(R Z616 u108 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5136,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2359,Z5855,Z2359,Z2359⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4749 u8 8) u72 72),(R Z7667 u104 104),(R u79 Z750 79)⟩,⟨Z1798,(R Z5265 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2542 49),Z6110,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6893,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3593,(R Z7100 u104 104),(R Z163 u8 8)⟩,⟨(R u24 Z1132 24),(R (R (R Z4872 u8 8) u72 72) u102 102),(R (R Z7788 u44 44) u108 108),(R u24 Z1132 24)⟩,⟨Z2002,Z5671,Z2002,Z2002⟩,⟨(R u63 Z2821 63),Z6477,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z472,Z3764,(R (R Z7338 u44 44) u108 108),Z472⟩,⟨Z1390,(R Z5012 u102 102),Z1390,Z1390⟩,⟨Z2179,(R Z5792 u102 102),Z2179,Z2179⟩,⟨(R u90 Z3001 90),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4036 u8 8) u72 72),(R (R Z7583 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5157 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2384,Z5903,Z2384,Z2384⟩,⟨Z3190,Z6816,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4771 u8 8) u72 72) u84 84),Z7687,(R u79 Z788 79)⟩,⟨Z1825,(R (R Z5283 u84 84) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2623 113),Z6148,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3299 127),(R Z6964 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3635,Z7124,(R u1 Z213 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4888 u8 8) u72 72),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨(R u24 Z2866 24),Z6519,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z512,Z3820,(R (R Z7365 u44 44) u108 108),Z512⟩,⟨(R u90 Z1423 90),Z5036,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2240 u108 108),(R Z5810 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,(R Z4252 u84 84),(R (R Z7624 u44 44) u108 108),Z702⟩,⟨(R Z1654 u88 88),Z5180,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5994,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,Z6839,Z3222,Z3222⟩⟩,⟨⟨Z939,(R (R Z4803 u8 8) u72 72),(R (R (R Z7713 u44 44) u104 104) u108 108),Z939⟩,⟨Z1871,(R Z5307 u84 84),Z1871,Z1871⟩,⟨Z2667,(R (R Z6276 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3359,(R (R Z6987 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7022 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4840 u8 8) u72 72) u102 102),Z7740,(R u24 Z989 24)⟩,⟨Z1926,Z5598,Z1926,Z1926⟩,⟨(R u113 Z2731 113),Z6404,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3689,(R Z7152 u104 104),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4922 u84 84),(R (R Z7848 u44 44) u108 108),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2119,Z5739,Z2119,Z2119⟩,⟨(R u49 Z2921 49),Z6562,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3873,Z7431,(R Z590 u44 44)⟩,⟨Z1494,Z5098,Z1494,Z1494⟩,⟨Z2347,Z5836,Z2347,Z2347⟩,⟨Z3110,(R (R Z6726 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4736 u8 8) u72 72),Z7648,(R u15 Z733 15)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5247 u84 84),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2514 49),Z6078,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6872,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,Z7069,(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z4858 u8 8) u72 72),(R (R Z7762 u44 44) u108 108),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1942,Z5648,Z1942,Z1942⟩,⟨(R Z2778 u22 22),Z6446,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3737,Z7170,(R u1 Z414 1)⟩,⟨Z1343,Z4987,Z1343,Z1343⟩,⟨Z2146,Z5764,Z2146,Z2146⟩,⟨Z2971,Z6608,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3980 u8 8) u72 72),(R (R Z7480 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1530,Z5141,Z1530,Z1530⟩,⟨Z2363,Z5859,Z2363,Z2363⟩,⟨(R u127 Z3153 127),Z6782,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4755 u8 8) u72 72),(R Z7671 u104 104),(R u79 Z754 79)⟩,⟨Z1808,(R Z5270 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6120,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z6899,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z3601,Z7105,(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1155,(R (R Z4876 u8 8) u72 72),(R (R (R Z7798 u44 44) u104 104) u108 108),Z1155⟩,⟨Z2022,Z5692,Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6487,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3773,Z7343,(R Z484 u26 26)⟩,⟨Z1399,Z5016,Z1399,Z1399⟩,⟨(R Z2183 u108 108),(R Z5796 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3012 u114 114),(R (R Z6656 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z677,(R Z4124 u84 84),Z7595,Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5161 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2393,(R (R Z5935 u44 44) u108 108),Z2393,Z2393⟩,⟨Z3197,(R Z6822 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z810 u72 72),(R (R (R (R Z4775 u8 8) u72 72) u84 84) u102 102),Z7691,(R Z810 u72 72)⟩,⟨Z1834,(R Z5288 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6154,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3642,Z7128,(R u65 Z226 65)⟩,⟨Z1235,(R (R Z4892 u8 8) u72 72),(R Z7828 u104 104),Z1235⟩,⟨Z2051,(R Z5719 u102 102),Z2051,Z2051⟩,⟨(R u24 Z2874 24),Z6527,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z539 79),Z3831,(R Z7381 u104 104),(R u79 Z539 79)⟩,⟨Z1430,Z5044,Z1430,Z1430⟩,⟨Z2312,(R Z5815 u102 102),Z2312,Z2312⟩,⟨Z3071,Z6693,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4344,Z7631,Z708⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3227,(R (R Z6843 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z961,(R (R Z4807 u8 8) u72 72),(R Z7717 u104 104),Z961⟩,⟨Z1886,(R Z5312 u84 84),Z1886,Z1886⟩,⟨Z2678,Z6304,Z2678,Z2678⟩,⟨Z3376,Z6993,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z6999,(R u1 Z5 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4812 u8 8) u72 72),(R (R Z7725 u44 44) u108 108),(R (R Z966 u81 81) u84 84)⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R (R Z2695 u84 84) u114 114),Z6326,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,Z7133,(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),(R (R Z4898 u8 8) u72 72),(R (R Z7833 u44 44) u108 108),(R Z1260 u26 26)⟩,⟨Z2084,(R Z5724 u102 102),Z2084,Z2084⟩,⟨Z2896,Z6536,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z551 79),Z3848,(R (R Z7390 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R Z1445 u84 84),Z5054,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨Z3086,Z6706,Z3086,Z3086⟩⟩,⟨⟨Z717,(R Z4596 u102 102),(R Z7636 u104 104),Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5211 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u44 44),Z6042,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3237 63),(R Z6849 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7031,(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R (R Z4847 u8 8) u72 72),(R (R (R Z7749 u44 44) u104 104) u108 108),(R Z1045 u22 22)⟩,⟨Z1931,Z5607,Z1931,Z1931⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R Z7157 u104 104),(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z4930 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2130,Z5745,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z603,Z3878,(R (R Z7448 u44 44) u108 108),Z603⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨Z2352,Z5843,Z2352,Z2352⟩,⟨(R Z3120 u108 108),Z6735,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4742 u8 8) u72 72) u102 102),(R (R Z7655 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1783,(R Z5256 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z6088,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6879,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R (R Z7077 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),(R (R Z4865 u8 8) u72 72),Z7767,(R u86 Z1112 86)⟩,⟨Z1950,Z5655,Z1950,Z1950⟩,⟨(R u86 Z2794 86),Z6462,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7306,(R u65 Z440 65)⟩,⟨Z1369,Z5001,Z1369,Z1369⟩,⟨(R Z2162 u44 44),Z5780,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2990 u26 26),Z6616,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4008 u8 8) u72 72),Z7567,(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5146,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2368,Z5865,Z2368,Z2368⟩,⟨(R u127 Z3165 127),Z6790,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4760 u8 8) u72 72),(R (R Z7679 u44 44) u108 108),(R u15 Z761 15)⟩,⟨Z1815,(R Z5276 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6131,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R (R Z6927 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3615,(R (R Z7113 u44 44) u108 108),Z194⟩,⟨(R Z1179 u88 88),(R (R Z4881 u8 8) u72 72),(R (R Z7808 u44 44) u108 108),(R Z1179 u88 88)⟩,⟨Z2029,Z5706,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6504,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3799,Z7352,(R u90 Z491 90)⟩,⟨Z1404,(R Z5026 u102 102),Z1404,Z1404⟩,⟨(R Z2212 u44 44),(R Z5802 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6676 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,(R Z4212 u84 84),(R (R Z7607 u44 44) u108 108),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5172,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u102 102),Z5978,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3208,(R Z6832 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z922,(R (R (R Z4780 u8 8) u72 72) u84 84),(R Z7698 u104 104),Z922⟩,⟨Z1860,(R Z5295 u84 84),Z1860,Z1860⟩,⟨Z2652,Z6168,Z2652,Z2652⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R (R Z7011 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4829 u8 8) u72 72) u102 102),Z7729,(R u24 Z976 24)⟩,⟨Z1917,(R Z5479 u102 102),Z1917,Z1917⟩,⟨Z2700,(R (R Z6332 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z256,Z3668,(R (R Z7140 u44 44) u108 108),Z256⟩,⟨(R u90 Z1267 90),(R (R Z4902 u8 8) u72 72),Z7837,(R u90 Z1267 90)⟩,⟨Z2108,Z5730,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),Z6548,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z3859,Z7397,Z565⟩,⟨Z1456,(R (R Z5064 u84 84) u102 102),Z1456,Z1456⟩,⟨Z2338,Z5828,Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z6715,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z721,Z4661,Z7640,Z721⟩,⟨Z1712,(R Z5236 u84 84),Z1712,Z1712⟩,⟨(R Z2503 u108 108),Z6058,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3247 63),Z6861,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,Z7056,(R u1 Z89 1)⟩,⟨(R u86 Z1052 86),(R (R Z4851 u8 8) u72 72),(R Z7753 u104 104),(R u86 Z1052 86)⟩,⟨Z1935,(R Z5623 u102 102),Z1935,Z1935⟩,⟨Z2753,Z6428,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3708,(R (R Z7163 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z4936 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3882,Z7459,(R Z613 u108 108)⟩,⟨Z1516,Z5131,Z1516,Z1516⟩,⟨Z2356,Z5849,Z2356,Z2356⟩,⟨Z3124,(R (R Z6743 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4746 u8 8) u72 72),Z7663,(R u79 Z747 79)⟩,⟨Z1789,(R Z5261 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3585,Z7097,Z141⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z4869 u8 8) u72 72) u102 102),(R Z7778 u104 104),(R (R u86 Z1126 86) u88 88)⟩,⟨Z1984,Z5660,Z1984,Z1984⟩,⟨(R u63 Z2811 63),(R (R Z6474 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z7332,(R u65 Z452 65)⟩,⟨Z1387,Z5009,Z1387,Z1387⟩,⟨Z2170,(R Z5789 u102 102),Z2170,Z2170⟩,⟨(R u90 Z2995 90),Z6628,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4024 u8 8) u72 72),Z7578,(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),Z5151,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2378,Z5870,Z2378,Z2378⟩,⟨Z3182,(R Z6811 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4766 u8 8) u72 72),Z7684,(R u15 Z768 15)⟩,⟨Z1821,(R (R Z5280 u84 84) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2610 49),Z6139,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,Z7118,(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),(R (R Z4885 u8 8) u72 72),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u24 Z1189 24)⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨Z2859,(R (R Z6514 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z501 90),Z3814,Z7359,(R u90 Z501 90)⟩,⟨Z1414,Z5031,Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R Z5807 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z695,(R Z4237 u84 84),(R Z7616 u104 104),Z695⟩,⟨(R u24 Z1617 24),Z5177,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5987,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z6836,Z3215,Z3215⟩⟩,⟨⟨Z935,(R (R Z4800 u8 8) u72 72),(R (R Z7707 u44 44) u108 108),Z935⟩,⟨(R Z1868 u108 108),(R Z5299 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,Z6264,Z2664,Z2664⟩,⟨Z3353,Z6982,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7018 u104 104),(R u65 Z25 65)⟩,⟨Z980,(R (R Z4837 u8 8) u72 72),(R Z7734 u104 104),Z980⟩,⟨(R Z1922 u102 102),Z5587,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z6344,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3683,Z7148,(R Z272 u22 22)⟩,⟨(R Z1287 u81 81),Z4910,(R (R Z7845 u44 44) u108 108),(R Z1287 u81 81)⟩,⟨Z2113,Z5736,Z2113,Z2113⟩,⟨(R u49 Z2914 49),Z6555,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z577,Z3864,Z7423,Z577⟩,⟨Z1471,(R Z5072 u84 84),Z1471,Z1471⟩,⟨Z2343,Z5832,Z2343,Z2343⟩,⟨Z3099,Z6723,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z730 15),Z4680,(R Z7645 u104 104),(R u15 Z730 15)⟩,⟨Z1735,(R Z5244 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z6867 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,Z7065,(R u1 Z102 1)⟩,⟨(R u86 Z1059 86),(R (R Z4855 u8 8) u72 72),(R (R Z7759 u44 44) u108 108),(R u86 Z1059 86)⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨(R Z2775 u22 22),(R (R Z6432 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z406,Z3722,Z7167,Z406⟩,⟨(R u90 (R u82 Z1334 82) 90),Z4980,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2143,(R Z5758 u102 102),Z2143,Z2143⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R Z617 u108 108),Z3886,(R Z7471 u104 104),(R Z617 u108 108)⟩,⟨(R u90 Z1527 90),Z5138,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R Z6772 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4750 u8 8) u72 72),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u79 Z751 79)⟩,⟨Z1799,(R Z5266 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2543 49),Z6111,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z6894 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3595,Z7101,(R Z164 u8 8)⟩,⟨(R u24 Z1133 24),(R (R (R Z4873 u8 8) u72 72) u102 102),(R (R Z7789 u44 44) u108 108),(R u24 Z1133 24)⟩,⟨Z2015,(R Z5677 u102 102),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6478,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3765,Z7339,(R Z480 u26 26)⟩,⟨Z1392,Z5013,Z1392,Z1392⟩,⟨Z2180,(R Z5793 u102 102),Z2180,Z2180⟩,⟨(R u90 Z3004 90),(R Z6640 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z669,(R (R Z4040 u8 8) u72 72),Z7586,Z669⟩,⟨(R u90 Z1545 90),(R Z5158 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2386,Z5907,Z2386,Z2386⟩,⟨Z3194,Z6817,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z790 79),(R (R (R Z4772 u8 8) u72 72) u84 84),Z7688,(R u79 Z790 79)⟩,⟨Z1828,(R (R Z5284 u84 84) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2624 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3300 127),Z6965,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z218,Z3637,Z7125,Z218⟩,⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),(R (R Z4889 u8 8) u72 72),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨Z2042,Z5716,Z2042,Z2042⟩,⟨Z2871,Z6520,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z518 15),Z3823,(R (R Z7372 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1424 90),Z5040,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2241,(R Z5811 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R Z6686 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,Z4320,(R (R Z7625 u44 44) u108 108),Z703⟩,⟨Z1655,Z5181,Z1655,Z1655⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6010 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6840,Z3224,Z3224⟩⟩,⟨⟨Z940,(R (R (R Z4804 u8 8) u72 72) u102 102),(R Z7714 u104 104),Z940⟩,⟨Z1873,(R Z5308 u84 84),Z1873,Z1873⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,⟨Z3366,Z6988,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3460,(R (R Z7027 u44 44) u108 108),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z990,(R (R Z4842 u8 8) u72 72),(R Z7741 u104 104),Z990⟩,⟨Z1927,(R Z5599 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2732 113),Z6408,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3690,(R (R (R Z7153 u44 44) u104 104) u108 108),Z300⟩,⟨(R u90 Z1320 90),(R Z4924 u84 84),Z7850,(R u90 Z1320 90)⟩,⟨Z2121,Z5740,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6563,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z593,Z3874,Z7434,Z593⟩,⟨Z1495,Z5101,Z1495,Z1495⟩,⟨Z2348,Z5839,Z2348,Z2348⟩,⟨Z3112,Z6727,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4738 u8 8) u72 72),Z7649,(R u15 Z734 15)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z5248 u84 84),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,Z7072,(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z4859 u8 8) u72 72) u102 102),Z7763,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1943,Z5651,Z1943,Z1943⟩,⟨(R Z2779 u22 22),Z6450,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7171,(R u1 Z415 1)⟩,⟨Z1349,Z4989,Z1349,Z1349⟩,⟨Z2153,Z5767,Z2153,Z2153⟩,⟨Z2977,(R (R Z6610 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z3983 u8 8) u72 72) u84 84),(R (R Z7481 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5142,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2364,Z5861,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6783,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4756 u8 8) u72 72),(R Z7672 u104 104),(R u79 Z755 79)⟩,⟨Z1809,(R Z5271 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2549 49),Z6122,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),Z6920,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3602,Z7107,(R (R Z189 u66 66) u72 72)⟩,⟨Z1167,(R (R Z4877 u8 8) u72 72),(R Z7799 u104 104),Z1167⟩,⟨(R Z2024 u104 104),Z5693,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z6488,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3774,Z7344,(R Z485 u26 26)⟩,⟨Z1400,Z5019,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R Z5797 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z6663,Z3018,Z3018⟩⟩,⟨⟨Z682,(R Z4156 u102 102),Z7597,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2395 u102 102),Z5954,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3198,(R (R Z6824 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4776 u8 8) u72 72) u84 84),(R (R Z7692 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1837,(R Z5289 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3644,Z7129,(R u65 Z227 65)⟩,⟨Z1247,(R (R Z4893 u8 8) u72 72),(R Z7829 u104 104),Z1247⟩,⟨(R Z2052 u8 8),(R Z5720 u102 102),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u24 Z2875 24),Z6528,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z543 79),Z3842,(R Z7382 u104 104),(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),Z5045,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2318,Z5817,Z2318,Z2318⟩,⟨Z3073,Z6695,Z3073,Z3073⟩⟩,⟨⟨Z709,Z4368,Z7632,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5191,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u44 44),Z6022,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3228,Z6844,Z3228,Z3228⟩⟩,⟨⟨Z962,(R (R Z4808 u8 8) u72 72),(R (R Z7718 u44 44) u108 108),Z962⟩,⟨Z1892,Z5443,Z1892,Z1892⟩,⟨Z2679,Z6306,Z2679,Z2679⟩,⟨Z3378,(R Z6994 u104 104),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R (R Z7004 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4826 u8 8) u72 72),(R (R Z7726 u44 44) u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨(R (R Z2696 u84 84) u114 114),Z6328,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,Z7134,(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R (R Z4899 u8 8) u72 72),(R (R Z7834 u44 44) u108 108),(R u90 Z1262 90)⟩,⟨Z2096,Z5725,Z2096,Z2096⟩,⟨(R Z2906 u104 104),Z6538,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3849,(R (R Z7391 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1447,(R Z5060 u84 84),Z1447,Z1447⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨Z3089,Z6710,Z3089,Z3089⟩⟩,⟨⟨Z718,(R Z4620 u102 102),Z7637,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5213 u84 84) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,Z6052,Z2496,Z2496⟩,⟨(R u63 Z3239 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,Z7032,(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),(R (R Z4848 u8 8) u72 72),(R Z7750 u104 104),(R Z1046 u22 22)⟩,⟨Z1932,Z5612,Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z6420,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3703,(R (R Z7158 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u90 Z1326 90),(R Z4933 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2131,Z5746,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z605,Z3879,Z7450,Z605⟩,⟨Z1503,Z5126,Z1503,Z1503⟩,⟨Z2353,Z5844,Z2353,Z2353⟩,⟨(R Z3121 u108 108),Z6737,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4743 u8 8) u72 72),Z7656,(R u79 Z744 79)⟩,⟨Z1786,(R Z5257 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6880,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7078,(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4866 u8 8) u72 72),Z7768,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1977,Z5656,Z1977,Z1977⟩,⟨(R (R Z2800 u102 102) u114 114),Z6464,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R Z7325 u104 104),(R u65 Z441 65)⟩,⟨Z1375,Z5002,Z1375,Z1375⟩,⟨Z2167,Z5781,Z2167,Z2167⟩,⟨(R Z2991 u26 26),Z6622,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4012 u8 8) u72 72),(R Z7571 u104 104),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z5147,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2369,Z5866,Z2369,Z2369⟩,⟨(R u127 Z3166 127),Z6791,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4762 u8 8) u72 72),(R (R Z7680 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1817,(R (R Z5277 u84 84) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6132,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),Z6929,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3616,Z7114,(R u1 Z195 1)⟩,⟨(R Z1180 u88 88),(R (R Z4882 u8 8) u72 72),(R (R Z7809 u44 44) u108 108),(R Z1180 u88 88)⟩,⟨Z2031,Z5707,Z2031,Z2031⟩,⟨(R u127 Z2850 127),(R Z6507 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3800,Z7354,(R u90 Z495 90)⟩,⟨Z1411,(R Z5027 u102 102),Z1411,Z1411⟩,⟨(R Z2214 u44 44),(R Z5803 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z6677 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z690,(R Z4221 u84 84),(R (R (R Z7613 u44 44) u104 104) u108 108),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5173,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2400 u102 102),Z5982,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3209,Z6833,Z3209,Z3209⟩⟩,⟨⟨Z925,(R (R (R Z4781 u8 8) u72 72) u84 84),Z7699,Z925⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5296 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2655,Z6236,Z2655,Z2655⟩,⟨Z3327,Z6979,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3434,Z7012,(R u1 Z14 1)⟩,⟨(R u24 Z977 24),(R (R Z4834 u8 8) u72 72),Z7730,(R u24 Z977 24)⟩,⟨(R Z1918 u102 102),Z5491,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2701 49),Z6336,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3672,Z7143,(R (R Z268 u8 8) u22 22)⟩,⟨(R u90 Z1268 90),(R Z4904 u84 84),Z7839,(R u90 Z1268 90)⟩,⟨Z2109,Z5731,Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6550 u44 44) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z567,Z3860,(R Z7416 u104 104),Z567⟩,⟨Z1464,(R Z5066 u84 84),Z1464,Z1464⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,⟨(R Z3095 u44 44),Z6719,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z722,Z4664,Z7641,Z722⟩,⟨Z1723,(R Z5237 u84 84),Z1723,Z1723⟩,⟨(R Z2504 u104 104),Z6060,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R Z6863 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,Z7058,(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R Z4852 u8 8) u72 72),(R (R Z7754 u44 44) u108 108),(R u86 Z1053 86)⟩,⟨Z1936,Z5626,Z1936,Z1936⟩,⟨Z2756,(R (R Z6429 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z344 79),Z3716,(R (R Z7164 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u90 Z1330 90),Z4955,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6590,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3883,(R (R Z7463 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5134,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2357,Z5853,Z2357,Z2357⟩,⟨(R u63 Z3126 63),Z6744,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4747 u8 8) u72 72),Z7665,(R u79 Z748 79)⟩,⟨Z1796,(R Z5262 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z150,Z3589,Z7098,Z150⟩,⟨Z1129,(R (R (R Z4870 u8 8) u72 72) u102 102),(R (R Z7782 u44 44) u108 108),Z1129⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R (R Z6475 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z455,Z3762,Z7333,Z455⟩,⟨Z1388,Z5010,Z1388,Z1388⟩,⟨Z2171,(R Z5790 u102 102),Z2171,Z2171⟩,⟨Z2997,(R (R (R Z6634 u44 44) u104 104) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4028 u8 8) u72 72),Z7579,(R u79 Z658 79)⟩,⟨Z1542,Z5153,Z1542,Z1542⟩,⟨Z2380,Z5871,Z2380,Z2380⟩,⟨Z3184,(R (R Z6813 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4767 u8 8) u72 72),Z7685,(R u79 Z785 79)⟩,⟨Z1822,(R (R Z5281 u84 84) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2621 113),Z6140,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3297 127),Z6961,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3632,(R Z7121 u104 104),(R u1 Z206 1)⟩,⟨(R u24 Z1191 24),(R (R Z4886 u8 8) u72 72),(R Z7819 u104 104),(R u24 Z1191 24)⟩,⟨Z2036,Z5712,Z2036,Z2036⟩,⟨Z2860,(R (R Z6515 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u90 Z504 90),Z3816,Z7360,(R u90 Z504 90)⟩,⟨(R Z1415 u26 26),Z5032,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2237 u108 108),(R Z5808 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z696,(R Z4244 u84 84),(R (R Z7618 u44 44) u108 108),Z696⟩,⟨Z1629,Z5178,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z6837,Z3217,Z3217⟩⟩,⟨⟨Z936,(R (R Z4801 u8 8) u72 72),Z7708,Z936⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5303 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3355,Z6984,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R Z7019 u104 104),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),(R (R Z4838 u8 8) u72 72),(R (R Z7736 u44 44) u108 108),(R u24 Z987 24)⟩,⟨Z1923,Z5595,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3684,Z7149,(R (R Z273 u8 8) u22 22)⟩,⟨(R u90 Z1315 90),(R Z4912 u102 102),(R (R Z7846 u44 44) u108 108),(R u90 Z1315 90)⟩,⟨Z2115,Z5737,Z2115,Z2115⟩,⟨(R u49 Z2917 49),Z6558,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z579,Z3866,(R Z7427 u104 104),Z579⟩,⟨Z1473,Z5090,Z1473,Z1473⟩,⟨Z2344,Z5834,Z2344,Z2344⟩,⟨Z3106,(R Z6724 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4733 u8 8) u72 72),Z7646,(R u15 Z731 15)⟩,⟨Z1736,(R Z5245 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2511 49),Z6071,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z6868 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z7066,(R u1 Z104 1)⟩,⟨Z1063,(R (R Z4856 u8 8) u72 72),(R (R Z7760 u44 44) u108 108),Z1063⟩,⟨Z1940,Z5639,Z1940,Z1940⟩,⟨(R Z2776 u22 22),Z6438,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7168,(R u1 Z408 1)⟩,⟨(R u90 Z1337 90),(R Z4982 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2144,(R Z5759 u102 102),Z2144,Z2144⟩,⟨Z2966,(R Z6604 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z620 15),Z3946,(R (R Z7474 u44 44) u108 108),(R u15 Z620 15)⟩,⟨(R u86 Z1528 86),(R Z5139 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2361,Z5857,Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4751 u8 8) u72 72) u84 84),(R Z7669 u104 104),(R u79 Z752 79)⟩,⟨Z1800,(R Z5267 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2544 49),Z6112,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z165,Z3596,(R (R Z7102 u44 44) u108 108),Z165⟩,⟨(R u24 Z1136 24),(R (R (R Z4874 u8 8) u72 72) u102 102),(R (R Z7790 u44 44) u108 108),(R u24 Z1136 24)⟩,⟨Z2016,(R Z5678 u102 102),Z2016,Z2016⟩,⟨Z2829,Z6482,Z2829,Z2829⟩⟩,⟨⟨(R Z482 u26 26),Z3769,Z7341,(R Z482 u26 26)⟩,⟨Z1393,Z5014,Z1393,Z1393⟩,⟨Z2181,(R Z5794 u102 102),Z2181,Z2181⟩,⟨(R u90 Z3007 90),(R (R Z6654 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z671,(R (R Z4044 u8 8) u72 72),(R (R Z7592 u44 44) u108 108),Z671⟩,⟨(R u86 Z1546 86),(R Z5159 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2387,Z5911,Z2387,Z2387⟩,⟨Z3195,Z6818,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4773 u8 8) u72 72) u84 84),Z7689,(R u79 Z791 79)⟩,⟨Z1830,(R Z5285 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,(R (R Z6966 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3639,Z7126,(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1206 u8 8) u22 22) 24),(R (R Z4890 u8 8) u72 72),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u24 (R (R Z1206 u8 8) u22 22) 24)⟩,⟨Z2044,(R Z5717 u102 102),Z2044,Z2044⟩,⟨(R u24 Z2872 24),Z6522,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z519 15),Z3829,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u15 Z519 15)⟩,⟨Z1426,Z5042,Z1426,Z1426⟩,⟨Z2295,(R Z5813 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4324,(R (R Z7626 u44 44) u108 108),Z704⟩,⟨(R Z1656 u88 88),Z5183,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6011 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,(R Z6841 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z941,(R (R Z4805 u8 8) u72 72),(R Z7715 u104 104),Z941⟩,⟨Z1879,(R Z5309 u84 84),Z1879,Z1879⟩,⟨Z2670,Z6300,Z2670,Z2670⟩,⟨Z3372,Z6989,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7028 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4843 u8 8) u72 72),(R (R Z7743 u44 44) u108 108),Z1023⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨(R u113 Z2733 113),Z6410,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3691,(R Z7154 u104 104),(R u15 Z314 15)⟩,⟨(R u90 Z1321 90),(R Z4926 u84 84),Z7852,(R u90 Z1321 90)⟩,⟨Z2122,Z5741,Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6564,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z594,Z3875,(R (R Z7439 u44 44) u108 108),Z594⟩,⟨Z1496,Z5115,Z1496,Z1496⟩,⟨Z2349,Z5840,Z2349,Z2349⟩,⟨Z3115,Z6728,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4739 u8 8) u72 72),Z7650,(R u15 Z737 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z5249 u84 84) u102 102),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2518 49),(R (R Z6082 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,Z7074,(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z4860 u8 8) u72 72),Z7764,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1944,Z5652,Z1944,Z1944⟩,⟨Z2781,Z6454,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z426 1),Z3741,Z7172,(R u1 Z426 1)⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨Z2154,Z5769,Z2154,Z2154⟩,⟨(R Z2987 u26 26),(R (R Z6611 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z3984 u8 8) u72 72) u84 84),(R (R Z7482 u44 44) u108 108),(R u15 Z631 15)⟩,⟨(R u90 Z1532 90),Z5143,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2365,Z5862,Z2365,Z2365⟩,⟨(R u127 Z3162 127),(R Z6786 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4757 u8 8) u72 72),(R (R Z7673 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1812,(R Z5273 u84 84),Z1812,Z1812⟩,⟨Z2594,Z6126,Z2594,Z2594⟩,⟨(R u63 Z3273 63),Z6922,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z3604,Z7108,(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1168,(R (R Z4878 u8 8) u72 72),(R Z7800 u104 104),Z1168⟩,⟨(R Z2025 u104 104),Z5694,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),Z6490,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z486,Z3793,(R Z7346 u104 104),Z486⟩,⟨Z1401,(R Z5021 u102 102),Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R Z5798 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3024 63),Z6668,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z683,(R Z4196 u84 84),Z7599,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5164 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2396 u102 102),Z5958,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3199,Z6826,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4777 u8 8) u72 72) u84 84),Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,(R Z5291 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2636 113),Z6158,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,Z6974,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3645,(R Z7130 u104 104),(R u65 Z232 65)⟩,⟨Z1248,(R (R Z4894 u8 8) u72 72),(R Z7830 u104 104),Z1248⟩,⟨(R Z2053 u8 8),(R Z5721 u102 102),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u24 Z2878 24),Z6530,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z544 79),Z3843,(R (R Z7383 u44 44) u108 108),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),Z5047,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,Z5818,Z2319,Z2319⟩,⟨Z3075,Z6696,Z3075,Z3075⟩⟩,⟨⟨Z710,(R Z4480 u102 102),Z7633,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5192,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u44 44),Z6026,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3229,Z6845,Z3229,Z3229⟩⟩,⟨⟨Z963,(R (R Z4809 u8 8) u72 72),Z7722,Z963⟩,⟨Z1893,Z5453,Z1893,Z1893⟩,⟨Z2681,Z6310,Z2681,Z2681⟩,⟨Z3380,(R (R Z6996 u44 44) u108 108),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34652 ok34652)
