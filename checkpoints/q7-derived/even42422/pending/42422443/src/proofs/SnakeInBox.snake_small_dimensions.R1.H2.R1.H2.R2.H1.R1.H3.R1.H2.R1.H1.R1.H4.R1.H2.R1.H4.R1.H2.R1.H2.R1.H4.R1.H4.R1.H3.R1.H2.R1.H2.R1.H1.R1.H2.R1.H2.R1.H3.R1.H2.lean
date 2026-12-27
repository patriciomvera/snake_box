import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s9330 : Store4 := (node (node (node (node (node (lf 155653) (lf 16443662547) (lf 12348489740) (lf 155653)) (node (lf 86441664369572614215221262) (lf 3326259) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 66524279136281) (lf 1335374) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215052822) (lf 11543740460) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 22541666230281) (lf 113643749955258445950943288) (lf 557092) (lf 22541666230281)) (node (lf 10773348923200854310916) (lf 3424599) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311917) (lf 92364614205456) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 117660629778496) (lf 1925349) (lf 1925349))) (node (node (lf 5301739535) (lf 2023663) (lf 14093746258) (lf 5301739535)) (node (lf 128104447402121) (lf 3539321) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806492703664705601568) (lf 1116987273641295896) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 1015920) (lf 16443580645) (lf 16443580645))) (node (node (lf 5838921751) (lf 3490073) (lf 5838921751) (lf 5838921751)) (node (lf 12617883818) (lf 13086916632) (lf 12617883818) (lf 12617883818)) (node (lf 4765294601) (lf 14362001436) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 1564780) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1597573) (lf 16443654372) (lf 15570108428) (lf 1597573)) (node (lf 4362346525) (lf 3408193) (lf 4362346525) (lf 4362346525)) (node (lf 66524279021593) (lf 117660831105108) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973401685) (lf 11677581358) (lf 5973401685) (lf 5973401685))) (node (node (lf 92368171745412) (lf 136905641238713) (lf 127554489745446) (lf 92368171745412)) (node (lf 8486322024707362447522) (lf 3514795) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12886450362) (lf 688144) (lf 12886450362) (lf 12886450362)) (node (lf 1990887) (lf 688206) (lf 1990887) (lf 1990887))) (node (node (lf 1224996691971768328) (lf 8658067521) (lf 16375513196) (lf 1224996691971768328)) (node (lf 90068884532266470469812234) (lf 3416479) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 565315) (lf 639000) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 105012487979016) (lf 16040911047) (lf 16040911047))) (node (node (lf 48932092846101) (lf 3490077) (lf 48932092846101) (lf 48932092846101)) (node (lf 11142328850567594819598) (lf 1335324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047159877) (lf 6715389554328785485864) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930605) (lf 91268592222216) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 1335443) (lf 8121147447) (lf 9932668948) (lf 1335443)) (node (lf 303139) (lf 3522881) (lf 303139) (lf 303139)) (node (lf 136902151184553) (lf 196624) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901657) (lf 12214730806) (lf 8120901657) (lf 8120901657))) (node (node (lf 2885787659) (lf 8389615675) (lf 127555697705016) (lf 2885787659)) (node (lf 22542605918217) (lf 3457393) (lf 22542605918217) (lf 22542605918217)) (node (lf 516151) (lf 1015824) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 16643981390) (lf 1925315) (lf 1925315))) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898341) (lf 3359103) (lf 33538124898341) (lf 33538124898341)) (node (lf 11953940565910645915652) (lf 16643981336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 12819152934) (lf 8121098345) (lf 8121098345))) (node (node (lf 3959660571) (lf 3522847) (lf 3959660571) (lf 3959660571)) (node (lf 11289920813158002606098) (lf 819749701120606252) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12322920488879339913230) (lf 11274977320) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 9127526408) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 10000343173) (lf 16712130775) (lf 11140382756) (lf 10000343173)) (node (lf 1400995) (lf 3359055) (lf 1400995) (lf 1400995)) (node (lf 35738222026781) (lf 8321695760) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 136351925076026) (lf 778327) (lf 778327))) (node (node (lf 9887652990688889487364) (lf 1056887) (lf 720964) (lf 9887652990688889487364)) (node (lf 57728185999397) (lf 3252619) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564855) (lf 92364614205464) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1015892) (lf 7852630117) (lf 7852630117))) (node (node (lf 10000416900) (lf 3490065) (lf 10000416900) (lf 10000416900)) (node (lf 59926403964941) (lf 286744) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661100425350) (lf 12214255644) (lf 117661100425350) (lf 117661100425350)) (node (lf 128108541542568) (lf 13289119814) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10478020867438799962132) (lf 3424553) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1515577) (lf 11678277678) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 11543363628) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657395039200723052) (lf 828737104132898824) (lf 1657395039200723052) (lf 1657395039200723052))))) (node (node (node (node (lf 1106053) (lf 68727597867093) (lf 12616957964) (lf 1106053)) (node (lf 1237135) (lf 3359035) (lf 1237135) (lf 1237135)) (node (lf 35737953443865) (lf 1335386) (lf 35737953443865) (lf 35737953443865)) (node (lf 135254360342726) (lf 7084369473998944649260) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 1677860873) (lf 113643491687329514818043960) (lf 720932) (lf 1677860873)) (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (node (lf 68723839311901) (lf 11543085072) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 12885819456) (lf 1990885) (lf 1990885))) (node (node (lf 5301985295) (lf 137455464202430) (lf 884824) (lf 5301985295)) (node (lf 128105521160329) (lf 3187075) (lf 128105521160329) (lf 128105521160329)) (node (lf 11806492703664705568800) (lf 12214255640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798663) (lf 16644014200) (lf 7986798663) (lf 7986798663))) (node (node (lf 14429642899) (lf 3522841) (lf 14429642899) (lf 14429642899)) (node (lf 1417386) (lf 117658683621400) (lf 1417386) (lf 1417386)) (node (lf 7047159879) (lf 917532) (lf 7047159879) (lf 7047159879)) (node (lf 7181262891) (lf 9126903816) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1204359) (lf 16645005540) (lf 884748) (lf 1204359)) (node (lf 2214797329) (lf 3440961) (lf 2214797329) (lf 2214797329)) (node (lf 106115288719529) (lf 136352529055828) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401625) (lf 11677859886) (lf 5973401625) (lf 5973401625))) (node (node (lf 9195012228) (lf 136905708437736) (lf 11140956198) (lf 9195012228)) (node (lf 8486322024707295297670) (lf 3342691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12886450348) (lf 737296) (lf 12886450348) (lf 12886450348)) (node (lf 1892547) (lf 14362001486) (lf 1892547) (lf 1892547))) (node (node (lf 5570453523) (lf 8658034801) (lf 5570453523) (lf 5570453523)) (node (lf 102816082665643) (lf 3441021) (lf 102816082665643) (lf 102816082665643)) (node (lf 614467) (lf 688152) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1564684) (lf 16577781959) (lf 16577781959))) (node (node (lf 84628054144109948558278664) (lf 3522845) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 855780147877691534) (lf 105564055535644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973254153) (lf 7084324435803647606824) (lf 5973254153) (lf 5973254153)) (node (lf 13429734148749317144620) (lf 101164197019656) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 2483134469) (lf 7986667575) (lf 9932832788) (lf 2483134469)) (node (lf 352291) (lf 3547567) (lf 352291) (lf 352291)) (node (lf 1531963) (lf 105557411430416) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 136351656640566) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 5033271307) (lf 8255135803) (lf 12348915768) (lf 5033271307)) (node (lf 57727112241189) (lf 3482023) (lf 57727112241189) (lf 57727112241189)) (node (lf 516143) (lf 229400) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1015886) (lf 1990851) (lf 1990851))) (node (node (lf 10182981046451145187346) (lf 3293453) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 24741897609229) (lf 3383707) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 1015832) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 12819185706) (lf 7584161833) (lf 7584161833))) (node (node (lf 6107144219) (lf 3178789) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 94568939372588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 133055068520594) (lf 11275206696) (lf 133055068520594) (lf 133055068520594)) (node (lf 7584210991) (lf 127552476479496) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 13355786375) (lf 16712130743) (lf 11408850980) (lf 13355786375)) (node (lf 1466531) (lf 3440975) (lf 1466531) (lf 1466531)) (node (lf 68723839311931) (lf 229392) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 12483264570) (lf 778319) (lf 778319))) (node (node (lf 9887652997285959254020) (lf 974959) (lf 884804) (lf 9887652997285959254020)) (node (lf 57727112224777) (lf 3424633) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564847) (lf 11543085080) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 14362312790) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220740) (lf 3522833) (lf 1220740) (lf 1220740)) (node (lf 59927477723173) (lf 1335320) (lf 59927477723173) (lf 59927477723173)) (node (lf 126457193447558) (lf 12482723868) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093864) (lf 1564746) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 221207) (lf 3162411) (lf 221207) (lf 221207)) (node (lf 35737953558569) (lf 12215148598) (lf 35737953558569) (lf 35737953558569)) (node (lf 48933972254741) (lf 11543412780) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395039200723048) (lf 9932275724) (lf 1657395039200723048) (lf 1657395039200723048))))) (node (node (node (node (lf 1204357) (lf 136355885498596) (lf 557068) (lf 1204357)) (node (lf 2214830105) (lf 3350935) (lf 2214830105) (lf 2214830105)) (node (lf 66524816023593) (lf 1335408) (lf 66524816023593) (lf 66524816023593)) (node (lf 135254360342678) (lf 7084387488397454164012) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 2751602697) (lf 113643749955258445145505848) (lf 15570108452) (lf 2751602697)) (node (lf 30239724216359) (lf 3539291) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570745373) (lf 12482723856) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 136352327729216) (lf 1876163) (lf 1876163))) (node (node (lf 1224996691971784716) (lf 8658067577) (lf 16375513176) (lf 1224996691971784716)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (node (lf 12953567420) (lf 12482723864) (lf 12953567420) (lf 12953567420)) (node (lf 15638257863) (lf 12818907144) (lf 15638257863) (lf 15638257863))) (node (node (lf 14429642887) (lf 3375389) (lf 14429642887) (lf 14429642887)) (node (lf 1540269) (lf 117660831105048) (lf 1540269) (lf 1540269)) (node (lf 5973270537) (lf 16643981340) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930667) (lf 81372987424776) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 1335431) (lf 8121147507) (lf 9932406804) (lf 1335431)) (node (lf 4362346521) (lf 3473729) (lf 4362346521) (lf 4362346521)) (node (lf 136902151184567) (lf 1879244816) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 105565330604086) (lf 8120901717) (lf 8120901717))) (node (node (lf 11275411590) (lf 136905708339384) (lf 103365502009386) (lf 11275411590)) (node (lf 1384489) (lf 3244397) (lf 1384489) (lf 1384489)) (node (lf 532543) (lf 917520) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 737358) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 8658034753) (lf 14161191059) (lf 14161191059)) (node (lf 8633913991695816810658) (lf 3506557) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 737304) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 12819005460) (lf 15503777959) (lf 15503777959))) (node (node (lf 84628054252200188107210772) (lf 3359007) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1071961176664260774) (lf 11275624488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7046995977) (lf 9150359772062875484200) (lf 7046995977) (lf 7046995977)) (node (lf 13429788191944845590572) (lf 9127362568) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 4630618117) (lf 16712130803) (lf 9932996628) (lf 4630618117)) (node (lf 417827) (lf 3293509) (lf 417827) (lf 417827)) (node (lf 94905178124558541550665754) (lf 5637341200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 12214829110) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 5033517067) (lf 14020102025499227619388) (lf 134152767569976) (lf 5033517067)) (node (lf 57727112241161) (lf 3506545) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 105557411463192) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 917588) (lf 1990819) (lf 1990819))) (node (node (lf 10182981046451145187332) (lf 3375377) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 59926403964965) (lf 3506559) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839118407) (lf 11274616860) (lf 5839118407) (lf 5839118407)) (node (lf 136355080093924) (lf 12819333180) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 6107389979) (lf 3227941) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 94568939421740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972369477) (lf 136350717116456) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449731119) (lf 9127690248) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 13355901063) (lf 16577650871) (lf 12348489764) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 3490127) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 105557411463184) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 12885540928) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 115457138689183988937637950) (lf 16375513156) (lf 1171471)) (node (lf 57728185999369) (lf 3449251) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 819749693805658136) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 16643981402) (lf 7315693605) (lf 7315693605))) (node (node (lf 3691192343) (lf 3326229) (lf 3691192343) (lf 3691192343)) (node (lf 59926403915789) (lf 548888) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973270597) (lf 12885426204) (lf 5973270597) (lf 5973270597)) (node (lf 136355080077480) (lf 1564760) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 221199) (lf 3326251) (lf 221199) (lf 221199)) (node (lf 35737953558553) (lf 12483584058) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 11543642156) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 294924) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1335429) (lf 16645005554) (lf 720908) (lf 1335429)) (node (lf 2214830097) (lf 3375425) (lf 2214830097) (lf 2214830097)) (node (lf 66524816023577) (lf 1335420) (lf 66524816023577) (lf 66524816023577)) (node (lf 135254360244374) (lf 9150449846254446313516) (lf 135254360244374) (lf 135254360244374))) (node (node (lf 2751668233) (lf 113643749955257345633878072) (lf 884772) (lf 2751668233)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187757) (lf 12885426192) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876131) (lf 12885917760) (lf 1876131) (lf 1876131))) (node (node (lf 1224996691971784712) (lf 8658067569) (lf 15570141288) (lf 1224996691971784712)) (node (lf 90068884478223274941366282) (lf 3391869) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12953567416) (lf 12885426200) (lf 12953567416) (lf 12953567416)) (node (lf 15638257831) (lf 891817738707189768) (lf 15638257831) (lf 15638257831))) (node (node (lf 14429905047) (lf 3473693) (lf 14429905047) (lf 14429905047)) (node (lf 11142328850567594852366) (lf 136352529055768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7047012361) (lf 1015836) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930661) (lf 9127100424) (lf 68727060930661) (lf 68727060930661)))) (node (node (node (lf 1597575) (lf 8121147495) (lf 103364025614356) (lf 1597575)) (node (lf 4362346513) (lf 3506497) (lf 4362346513) (lf 4362346513)) (node (lf 136901614297257) (lf 94560952975376) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973385241) (lf 12214501430) (lf 5973385241) (lf 5973385241))) (node (node (lf 11275411588) (lf 8389615707) (lf 11409391658) (lf 11275411588)) (node (lf 31338833174565) (lf 3375473) (lf 31338833174565) (lf 31338833174565)) (node (lf 516155) (lf 16643981328) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 917582) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 8657969217) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 917528) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1564708) (lf 1908841) (lf 1908841))) (node (node (lf 84628054252200188107210760) (lf 3490079) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1071961176664227982) (lf 11544059948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047159817) (lf 105564391079976) (lf 7047159817) (lf 7047159817)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 16712130791) (lf 134150351650836) (lf 4630814725)) (node (lf 1368227) (lf 3342661) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7516389392) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 105565599039546) (lf 778331) (lf 778331))) (node (node (lf 24740957921293) (lf 14020102025499227553852) (lf 13288128580) (lf 24740957921293)) (node (lf 31338833158153) (lf 3539313) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564859) (lf 774711497837576216) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 16643981396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220754) (lf 3440913) (lf 1220754) (lf 1220754)) (node (lf 59927477723179) (lf 1335312) (lf 59927477723179) (lf 59927477723179)) (node (lf 126458200121538) (lf 11543085084) (lf 126458200121538) (lf 126458200121538)) (node (lf 1117020816129425576) (lf 1564740) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 33537050976269) (lf 3309861) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 963864889196724268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 11275305000) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946281) (lf 134149546344456) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13356032135) (lf 2039929) (lf 12616957988) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 3359063) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738221912093) (lf 774711497837576208) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 12885590080) (lf 1892581) (lf 1892581))) (node (node (lf 3154255887) (lf 2056439) (lf 13288276038) (lf 3154255887)) (node (lf 10920940896786378440712) (lf 3506553) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 96718788228421268288241696) (lf 864785690750451736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 16643981424) (lf 6778560549) (lf 6778560549))) (node (node (lf 5838675991) (lf 3424537) (lf 5838675991) (lf 5838675991)) (node (lf 59927477723149) (lf 100066497314840) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047012421) (lf 639004) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 15570821224) (lf 1925227) (lf 1925227))) (node (node (lf 188431) (lf 3359023) (lf 188431) (lf 188431)) (node (lf 31339772715033) (lf 12886237248) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 136350985551916) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 11408850956) (lf 7718199347) (lf 7718199347))))))
set_option maxRecDepth 524288 in
private def p9330 : Prog := (q (q (ReplayFast.packedGroup 6 0x93c0b381408157023c0af405582c202d40594049852a0122029c3d701560f7a000c0550002014a069c08b03c102060fa8080815306f40544067843a019a05dc0db01760ffc069840a82c302cc0bc817b082d02fe05f8279051503561b58337020e0db205dc0db01aa0ffa05ac44502fe104a059c43d087205f420840b181620fcc05983e6816302c405a8418816302ec058842881730fcc05c83e6816702ec05983e881af10fc21c816107e1016e06e805a81a3076c06b842f01a2109a0afc24d02be050a0c3c24f028500e6069803882bf057c0c341e1811a021418e41dd81f2051a0e4c07d064e041c188412d8392055a041c09901c501e604c80970136020a036c051011a048c096828b051e097c134807900d9064e0c2818300ca056a0a7c14f029a060a03ac23300ea064a06cc0d90675061e1138239044501ee101823480c7061c031818280c301840aa821300f505c61b18051076903661ab805106f502461ac8051071d01ee12b817080c7018c0b9406780ce03d200bc0170121016602c800b005500e6009803904a2027203cc07b00f100b6108802d01b10666108805d04790426084833e8297041c1a74035829600d20acc2a5088d036604581dc8153004c054403181b200c208ac11d022905260448198818f052413f403180620784063405980320162061c21d0505007600e8158817b030c00140b7817a02da01dc03b01620f12130c2e305ca06da11bc089011e023418641ed86ba0e7c028834682cf07c4020828f051a096414e82ab02ce011a073c04103e205c2021c04301cd078e0a182a705190546124822f046d03260f080d9019103c613b8261002e06fc0a840a1837e005c07880a0833b07840f6415f85220b0209cc2810339006e00d829881e30b1c13b40a981ba027201dc3d701520f4401d80ab82be0f62054c3df07ae02ac05483d081570f4401d80aa815304e409d80a9018200ec1e3815d079102ae0b083d8806b078c0788034807300c401c403b827204ec0e6801f015500ce019803a858f09840a8403b84ee094c01d411982320e6a161c03100750946128827482370d741ad811b06cd013600c804d00b103b604c809701d90afe0f981fa85530aa40a1411580e208c408a42b98222051a05bc0b708490ace1f5843101761072133c2ab04cd0a9620480dd08490a6e20080dd083909b6211844301ba101a0eec02304d9076e20f840301a610b207bc1db033e0772041c0eb010603da037c02300dd0a6600c802a8507019c0c3418185060a640c0817082c707c412a825905060ad40b14045848e021c0f480370089095e12b829a85270a4c02342a38216051a135c26b0469029e05380ed01d6090404180f4854309a4147426d80ba01ba0b1c17102c607ea0c0c23b0301082e0e980250415039e0fa80e68333048c124814080fb0d94197807d033205141d24199877e021c12781990566048c1e14237828208dc132c29f0511095e150818083f3008c023417784be095a040c04302e101f61df83c306ca0afc08b817706fe04ac0f4814702160d441c9813100ba0cbc042824701020ec403e802303e207e402341778786091c1b2811702ee0e94044832f05720666147828d04b20a7415582a3076207c40b3c04102e2059c0fd4177857e045c0a3812702160e641a88393025e01c402e832f010302141d8819b008202041368199059a0a94132817684d709ac1674295855205020cac073045e06520bbc3bd076e01cc117819300f205dc14a405b80b607b215fc365077e0f0c1238375065e074c012808705460ec412c81f1056a07ea15ec05100f10ae604482b3849e0502158c141008e0aa612c828e854f0aac0fd42a3808e01041d8429385060952105c047041607ea05ac0b5084903c6078819c847b020411e4045808a07e60fc820b84b60ada09fc041008d03a609980e8825b04b409f4143825a050a073c13301cd031e04980c6813f023c10540918122027a050c091014105460a48150832b065c0ca426d852609b2148c2930521098e149826284b70a4c12d408185520202134c2a904d10a76154829c850b0aa4151425985520962140c2850501094e153825285570acc15842a1857a0a8214fc2c9058d09be169826e83330b4c0cc429985a60a7a141c2d3053109c6169828284a30ae4128423d85aa08f2137c2d104790676155819c810309bc040426d84e202020ccc26d0101045609781148327065c0c94181833206020b8c19b02e100d60f1803481db04ec07640cd81320332079c13901e503d609c80f481ef04e407b40ab812e02aa0adc14d02b5055e0a6815682b305340ac4173829e05ca102c1c10409097e15e825e84f30af413c42bb80e201e2135c29304d509f615e82ba81e30a1413e4095812a03c2156c14d038a056a054c097038e02a2074c03f01d103be09d80ee8193024c01880c8852b091c11a427f802a09fa01ac093006a032213fc1bb02a10986153829484bb0a1412e413f849204fa0f5c2d304fd051e09a814680b700bc13a405783c203640f5402f85720ab2016c22504c20aa415f400580b6001402b4003805e000c016427b858609ea20dc24703f503ae09d80ea828b04d40a2420b807e011a0a0c12d0281081e10581a3040d0ffe1ff80dd085d036e1fe842701b2106a04ec0910139035e06b80db0835) (q (ReplayFast.packedGroup 6 0x8d416582c504fa013c0fb822080730e9c19383a3073a07c4020803d08360ad412c8038807b0e8c1d38247064e0d74043839d008200f40b7807e807b0e8c0e8807d073a0c9c1ae8087074e091c00b836f00820d1c0f6805f007a007402e403b83a2092c0c8803b056e0b04096403b84b6098c01d403980720d1a02fc3a103da017c01e400f823a003a01ec08b007900261228082800f001c0044083840602da007c231001d019e0948067081d01fe0b1813e80ef0d7419980fd06b101ce091808280cb08a403b4027876a0d2c01383b9048e011404582b906e2005c1d44027828e0014088806500e6009c012831480e70c84011833880b701fc02d406f80e6021202cc18b00b100ee01d806e810b052409182a10125016e06c805a8107092408080f280ff02fc1bd4077823e0812035c20701d2105a02dc005082d016602f808b0046035202bc00307e50006063829704ba0002027c04f04dd014e07e8138809f066c0cb83ac808f02bc006403d804600e40bb806a807701fc01c40138026036a01cc08b03f100c60f7803d01450076087801c805f0d4c091833280370d641c681230729005602c80d30131004e00981cf002a014c00d8030802b004c1eb816d0789004e00a802f07ae04dc09d83d507a60f6c07280cd07c20f2c0ef81bb01be04dc09a803b079e004c02d8123010500561f08039009e00ec01780c501a20f5c1e78015079500e6062802f01c20f2c068835700ee0f32018c3cd07ae0f3c0238085014100be09b8135025100560df8015013a09dc13a802f04a609cc13d80390136021c02b80310192026c0ce8247029a099c15f402186660d54010831a810b0f5c0bd83dc80ef01dc1ea406580060f92004c18500ca08640ad8193055a002c0cf800880b302140438089062500ce0198376807702b4001803a80670d54091836e8027004c01980a88033006402c401d803a030a06bc08b00460644126810702fa057a06ac041027e055412a401180060042054c0130139016e0de805b015102fe0748380814b07440d34099846e0cd204ac07d06ba041c199408182960e8a03dc0d700f605ac0ae407b87da059421b406781d6029408d40118132004404a8147003e019a008c0990022007c1b6814701020cdc0c880be80cf01ec0334099828e007c0d180dd07da0fac03d809902b9007e05880d504d9007600f801c81bb068c1f8406783460faa00ec06702ae00740e580f481ab05ac1fa83e701ba0f8a05fc1a307f1025e07180e5019604a203dc07b012e0e0c07f833e817308fc1154079849201e205bc08501dd02c6210843b01ba1012053c40d082a03741fd408181020352052c1ab072d026600f81c500ce055a04bc10301f60cf2041c11d07090206040838702060d02040c105021101ee1b5833701fa0da2008c0110565011e1e583e101ba0f3a004c00904550116194831100a20c6a021c29b086500d605f81428053043c0534017808207c41054011816e02e2007c24500f500360788016800f0ba416b8305006a010c18083070336021c008803f03e6091c00382fd046201c40a382b902160b6c03e80b105f5001e0088247007e07cc0068007008a003c01482ed0106073c0fd82b5055e09640f58047014a0b7a022c2ed0306025a021c0350252026201ac30705ae004418281f3007e01141778099024e0c0400881f503360ba404383070132045c099812b02520bfc067811304920524181828f050e0a241178151050a0a740f5826f053e08d40dc81950102010c0e181fd006902360e3808c801300240bf4097815a025a075c13d0231018e0478062807700ec1e740bb811e061a058c1310331024e04282bc806b024c01a4097801a025c00380290161026605d8181013102ee1838099028a048409282ea81330bbc04c80e081370054161400f8136025c086800e8107025c05840798082057a030c08f049e053a008c2f901da025c04c80eb007a090403c81ef036a00440d680990176020c0b9819305e20bd417982f7031201820c0c09903b505560aa8180835704741d341a5849e078a0a7c167030d04e6011815e811b03040ec404b8272012a016c24b03a200b2015c08d030d00260158008829b047415d402b8056062c0c482e08057053401581a505c100ae0a7802b034b063c0a7818d05cd053618481b3034a06c40d5818f04c103ce1178249046900ae0c8830a802f06fc00b400f843603ca004c14d001e00240154119835e04620a6c14d01ad011e0458021008d053e10c814e835f048c08d41198232046a0b8c171069d06a61c8834f01fa0e8a0c2c2190309017602e838c8347068c18f8027061d068e0128023066d047e0d481a303a90126047811f006e01220d0c1a1035e08220d3c24b05160a3413e82ab025b04b411240e780820a4c073419f833e06a41044095843608b2025c04b0129060e0d681a703ad056e10c8182828307140ab410184ca0502077c26b057900b6080802c812b07fc04a40a3814603ba016c1910059018e1278062803f007c0e6815a82bb05741f740e9840601f2052c1f5014a03a20bfc217042a06da0bec14300fe0a2c12f806e82bf023c0af4161822e05120afc2a9008d01be045806e825b08ec0fd406383e600fc105400b833e068c0c9806302e6002c0ad40db82ae04b40e58242816b023c0a040b3811e) (ReplayFast.packedGroup 4 0x2c198800106220c8c093831b064a08c40388009065100360b0800b83920c4401c807d065a013c015400386a6001410f800b00060054002821f00d60114074800303da003c21a809500e60032007c0f9031a02aa001c21f0002016c002806b028e05140938013043e01ac02280e9022e03e4023800f0666000c085802d0021000e001802107ed003e0f281e7025e087c0748051001e0b7416c82cd058a0a14138834d022a00f403a820f042208340254013868a01441ad401181220d0a005c07d03a20132003c147000a009c008801300aa086400581a10412080400340118222000c03d400d820e0d32000c047016209b402e8043001a0ff40088019014e01a40008037063207a418b40198032007a008c0110161003602e826d01620034008c17b000a029a006c0cf002202b400680b080bb02c4136801f017a05a40ac401382ae004c0a0819f0171013e0c880a4809b05c403583c0808f110c21d805d07ea013c0238175009a1102023c0650866011c224842700ba0fd402f81c100fe02bc046842a80ff00342134065808e1124032805e808f01741fa8047086602f402fc169088d011e02f842b02f2011c213405f80ba0fd40b480030182111a027c04f07ea0176221816b0875013e20a8003088602b4213843b02f6003201ec245045e))) (q (ReplayFast.packedGroup 3 0xecc000800506a6008c127808f027a0104059805901ce014c1dd81530186006a007c001000a035c006c349005e02ca005c00107560d8409180b2800b001403e834f0002008c09e8081001500161e0824900120dcc000834f00460d8c006804906fa04f40028171076a019c0c780cb00da00a40d4400d87820d8c0918001069e008c124808f071600fc15840098002023c0048103069e093c1a78001002e0d22004c0010012074c012800a801300040128009001700041e08079075d00260008025011e018c12780bb02ce06941c480350062057a000c001000e00e4188833106360ca4037832a8003002c0a2807d001a) (q (ReplayFast.packedGroup 2 0x1401c8007040e01f40018009000a00e4003807d0002077401d40098782001401c800701d2081c03e818d08890016002824f000204f40068023001202cc05a835f051e012412c8379013e025c1c44009801a0044007807d00020014004813d024600cc1af806100b201dc00e800a801b001400680008023) (ReplayFast.packedGroup 1 0x3076a000c0028039000e01f40008009069600b4151838e8013001401c800700fa0744000800306e200940028039000e03dc02b40038012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9330 : (runProg 5 (evenMask 217) (s9330,get4 s9330 0) p9330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2494 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s9330 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2946 113),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z3561,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1404,(R (R (R Z4390 u26 26) u90 90) u103 103),Z1404,Z1404⟩,⟨Z2214,(R (R (R Z5339 u26 26) u90 90) u126 126),Z2214,Z2214⟩⟩,⟨⟨Z158,Z3093,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z158⟩,⟨(R Z889 u26 26),Z3719,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1515,(R (R Z4777 u72 72) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2526 113),(R (R Z5536 u26 26) u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z309 15),(R u127 Z3257 127),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1006,Z3864,Z1006,Z1006⟩,⟨(R Z1630 u24 24),(R Z4950 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3437,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z4096 u76 76) u106 106),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u36 Z1822 36),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z3615,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1414,(R Z4652 u106 106),Z1414,Z1414⟩,⟨(R u36 Z2244 36),(R (R (R Z5423 u26 26) u90 90) u103 103),(R u36 Z2244 36),(R u36 Z2244 36)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3112,(R (R Z7317 u24 24) u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨Z965,Z3763,Z965,Z965⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2531 113),(R (R (R (R Z5559 u26 26) u90 90) u103 103) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u63 Z3268 63),(R (R (R Z7566 u24 24) u88 88) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1048,Z3875,Z1048,Z1048⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6010 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z581,Z3456,Z581,Z581⟩,⟨(R Z1154 u24 24),(R (R (R Z4134 u26 26) u78 78) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z1832 36),Z5195,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2768,(R (R Z6765 u24 24) u88 88),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3025 63),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z3619,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1438,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),Z1438,Z1438⟩,⟨(R u36 Z2262 36),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u36 Z2262 36),(R u36 Z2262 36)⟩⟩,⟨⟨(R u1 Z200 1),(R u63 Z3128 63),(R (R Z7509 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z973,Z3829,Z973,Z973⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z4825 u26 26) u72 72) u90 90) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R (R (R Z5564 u26 26) u90 90) u103 103),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z472,Z3375,Z472,Z472⟩,⟨Z1081,Z3880,Z1081,Z1081⟩,⟨(R Z1737 u38 38),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R (R Z6238 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z621 15),Z3467,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1259 u26 26),Z4262,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2002 u40 40),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3050 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3680,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1503,(R (R (R Z4750 u72 72) u76 76) u126 126),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5530 u26 26) u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z270 u38 38),(R u63 Z3233 63),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R Z270 u38 38)⟩,⟨Z985,Z3854,Z985,Z985⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4930 u76 76) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R (R (R Z5571 u26 26) u90 90) u106 106) u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3397,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1086,(R (R (R Z4065 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5102 u26 26) u78 78) u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6366 u24 24) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z694 u46 46),Z3510,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1394,(R (R Z4314 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2150,(R (R (R Z5332 u26 26) u90 90) u103 103),Z2150,Z2150⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6824 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2977,(R (R (R Z6948 u24 24) u70 70) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z3589,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1411,(R (R (R Z4402 u26 26) u90 90) u109 109),Z1411,Z1411⟩,⟨(R (R Z2236 u108 108) u111 111),Z5341,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩⟩,⟨⟨(R u36 Z159 36),Z3095,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u36 Z159 36)⟩,⟨Z917,Z3739,Z917,Z917⟩,⟨Z1516,(R (R (R Z4785 u26 26) u72 72) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R (R (R Z7559 u24 24) u88 88) u108 108) u118 118),(R u15 Z320 15)⟩,⟨Z1016,Z3866,Z1016,Z1016⟩,⟨(R Z1631 u24 24),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2608 49),(R (R (R Z5586 u26 26) u90 90) u126 126),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3439,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z4098 u76 76),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u36 Z1826 36),(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z3616,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1425,(R Z4668 u106 106),Z1425,Z1425⟩,⟨(R u36 Z2251 36),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u36 Z2251 36),(R u36 Z2251 36)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z3118 u108 108) u128 128),(R (R (R Z7318 u24 24) u88 88) u118 118),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z969,Z3774,Z969,Z969⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R (R Z4821 u26 26) u72 72) u90 90) u109 109),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2532 113),(R (R (R Z5560 u26 26) u90 90) u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z3269 63),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1051,Z3876,Z1051,Z1051⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z587,Z3458,Z587,Z587⟩,⟨(R Z1176 u88 88),(R Z4146 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z1833 36),Z5197,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2776 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3037 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z3620,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1447,(R (R Z4740 u72 72) u76 76),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R (R Z5519 u26 26) u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u1 Z201 1),(R u63 Z3140 63),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u1 Z201 1)⟩,⟨Z974,Z3830,Z974,Z974⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z5565 u26 26) u90 90) u103 103) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3378,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1082,Z3881,Z1082,Z1082⟩,⟨Z1765,(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),Z1765,Z1765⟩,⟨(R u36 Z2666 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z622 15),Z3488,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1389,(R Z4282 u103 103),Z1389,Z1389⟩,⟨(R (R Z2134 u106 106) u109 109),(R (R (R Z5232 u26 26) u90 90) u120 120),(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,⟨(R u63 Z2815 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3051 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z3683,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1504,(R (R (R (R Z4754 u26 26) u72 72) u78 78) u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z272 u38 38),(R u63 Z3241 63),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R Z272 u38 38)⟩,⟨Z986,Z3860,Z986,Z986⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R (R Z5576 u26 26) u90 90) u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),Z3399,(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1094,(R (R (R Z4066 u26 26) u76 76) u90 90),Z1094,Z1094⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5103 u26 26) u78 78) u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R (R Z6370 u24 24) u88 88) u101 101),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z731 15),Z3517,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1399,(R (R Z4370 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2151,(R (R (R Z5333 u26 26) u90 90) u106 106),Z2151,Z2151⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6887 u24 24) u70 70) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3013 u90 90) u126 126),(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z3613,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1412,(R (R (R Z4410 u26 26) u90 90) u120 120),Z1412,Z1412⟩,⟨(R (R Z2238 u108 108) u111 111),Z5352,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨(R u36 Z160 36),Z3096,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z922,Z3741,Z922,Z922⟩,⟨Z1520,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R Z5540 u26 26) u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u63 Z3265 63),(R (R (R Z7560 u24 24) u88 88) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1023,Z3873,Z1023,Z1023⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2623 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3451,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z4100 u76 76),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u36 Z1827 36),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2755,(R (R Z6734 u24 24) u88 88),Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3019 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z3617,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1427,(R (R (R Z4733 u72 72) u76 76) u78 78),Z1427,Z1427⟩,⟨(R u36 Z2256 36),(R (R Z5510 u26 26) u90 90),(R u36 Z2256 36),(R u36 Z2256 36)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z3122 u108 108) u128 128),(R (R Z7400 u24 24) u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z970,Z3813,Z970,Z970⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R (R (R (R Z5561 u26 26) u90 90) u103 103) u109 109),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z441 65),(R u63 Z3271 63),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1071,Z3878,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z4974 u26 26) u76 76) u90 90) u109 109),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z588,Z3460,Z588,Z588⟩,⟨(R Z1177 u88 88),(R (R Z4198 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z1834 36),Z5206,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3045 127),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z3639,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1470,(R (R (R Z4744 u72 72) u76 76) u106 106),Z1470,Z1470⟩,⟨(R Z2319 u46 46),(R (R (R Z5520 u26 26) u90 90) u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3200 u46 46),(R (R Z7511 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z980,Z3831,Z980,Z980⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4910 u76 76) u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3392,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1083,Z3885,Z1083,Z1083⟩,⟨(R u36 Z1770 36),(R (R (R Z5059 u26 26) u78 78) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6358 u24 24) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z634 15),Z3491,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1392,(R Z4286 u106 106),Z1392,Z1392⟩,⟨Z2138,(R (R Z5233 u26 26) u90 90),Z2138,Z2138⟩,⟨(R u63 Z2826 63),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3063 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z887,Z3686,Z887,Z887⟩,⟨Z1510,(R (R Z4757 u72 72) u78 78),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R (R Z5534 u26 26) u90 90) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,(R u63 Z3247 63),(R (R (R Z7530 u24 24) u88 88) u98 98),Z300⟩,⟨Z990,Z3861,Z990,Z990⟩,⟨Z1606,(R Z4939 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R (R (R Z5579 u26 26) u90 90) u109 109),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3420,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1095,(R (R (R Z4067 u26 26) u76 76) u90 90),Z1095,Z1095⟩,⟨(R u36 Z1820 36),(R (R (R Z5104 u26 26) u78 78) u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z732 15),Z3525,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1400,(R (R Z4374 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2152,(R (R (R Z5337 u26 26) u90 90) u120 120),Z2152,Z2152⟩,⟨(R u49 Z2914 49),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R (R Z6954 u24 24) u70 70) u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z3614,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1413,(R (R (R Z4418 u26 26) u90 90) u126 126),Z1413,Z1413⟩,⟨(R (R Z2240 u108 108) u111 111),Z5371,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩⟩,⟨⟨(R u36 Z161 36),Z3097,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u36 Z161 36)⟩,⟨Z948,Z3756,Z948,Z948⟩,⟨Z1528,(R (R (R Z4815 u26 26) u72 72) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2529 113),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u63 Z3266 63),(R (R (R Z7564 u24 24) u88 88) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1046,Z3874,Z1046,Z1046⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z4968 u26 26) u76 76) u90 90),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2624 113),Z5994,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3455,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1153 u24 24),(R Z4116 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z1828 36),(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3023 63),(R (R Z7084 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z3618,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1429,(R (R Z4735 u72 72) u76 76),Z1429,Z1429⟩,⟨(R u36 Z2257 36),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u36 Z2257 36),(R u36 Z2257 36)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R u63 Z3127 63),(R (R (R Z7409 u24 24) u88 88) u118 118),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z972,Z3826,Z972,Z972⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z459,(R u63 Z3273 63),Z459,Z459⟩,⟨Z1076,Z3879,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z590,Z3465,Z590,Z590⟩,⟨(R Z1180 u88 88),(R (R Z4258 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z1838 36),(R (R Z5224 u26 26) u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2806,(R (R Z6797 u24 24) u88 88),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3049 127),(R (R Z7094 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z3641,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1500,(R (R (R Z4748 u72 72) u76 76) u120 120),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5521 u26 26) u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z261,(R Z3201 u46 46),(R (R (R Z7522 u24 24) u88 88) u98 98),Z261⟩,⟨Z984,Z3832,Z984,Z984⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4921 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),Z3394,(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1085,(R (R (R Z3994 u26 26) u72 72) u90 90),Z1085,Z1085⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5074 u26 26) u78 78) u90 90),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2695 u120 120),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z688,Z3495,Z688,Z688⟩,⟨Z1393,Z4290,Z1393,Z1393⟩,⟨Z2146,(R (R (R Z5234 u26 26) u90 90) u126 126),Z2146,Z2146⟩,⟨Z2860,(R (R Z6805 u24 24) u88 88),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3071,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R Z888 u26 26),Z3716,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1514,(R Z4768 u72 72),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z308 15),(R u127 Z3253 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u15 Z308 15)⟩,⟨(R Z995 u24 24),Z3863,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1629,(R Z4941 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3434,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1096,(R Z4070 u76 76),Z1096,Z1096⟩,⟨(R u36 Z1821 36),(R (R (R (R Z5107 u26 26) u78 78) u90 90) u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,(R (R Z6390 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z735 15),Z3536,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1402,(R (R Z4378 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2156,(R (R Z5338 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u49 Z2932 49),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9330 ok9330)
