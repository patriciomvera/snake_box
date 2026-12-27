import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s20930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171996) (lf 57349) (lf 57349)) (node (lf 1126004372998013082) (lf 115455096930364) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1876165) (lf 3522845)) (node (node (lf 3154255887) (lf 7600896322462261133356) (lf 3154255887) (lf 3154255887)) (node (lf 12175328519691862294538) (lf 9395699724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104396091621) (lf 3391835)) (node (node (lf 270363) (lf 9298167921729048674362) (lf 270363) (lf 270363)) (node (lf 1728595) (lf 14496235576) (lf 1728595) (lf 1728595)) (lf 8121147495) (lf 138551552344092)) (node (node (lf 128104447402121) (lf 1117024657037197396) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725987057755) (lf 1044953867785797688) (lf 68725987057755) (lf 68725987057755)) (lf 1056863) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 1135043453861691420) (lf 2617319431) (lf 2617319431)) (node (lf 1581247) (lf 1062958370959122502) (lf 1581247) (lf 1581247)) (lf 66528037642343) (lf 3522863)) (node (node (lf 10035389073414974177288) (lf 131952938975276) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 14832722061) (lf 7674728317161321299980) (lf 14832722061) (lf 14832722061)) (lf 7449731119) (lf 3195235)) (node (node (lf 1564823) (lf 8855446067257749012544) (lf 1564823) (lf 1564823)) (node (lf 51133264076869) (lf 114362363281476) (lf 51133264076869) (lf 51133264076869)) (lf 66528306077785) (lf 12885426211)) (node (node (lf 1053944578930204810) (lf 972852292678778888) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 794719) (lf 120954064437308) (lf 794719) (lf 794719)) (lf 2023647) (lf 9150512881256066826256))) (node (node (node (lf 9740061023700435124228) (lf 9150404808059149271080) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 581699) (lf 1062968266563772504) (lf 581699) (lf 581699)) (lf 1117020816129425576) (lf 3506497)) (node (node (lf 3691175943) (lf 117659421818926) (lf 3691175943) (lf 3691175943)) (node (lf 1062970472298741900) (lf 11141021734) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13577380161132323242064) (lf 3539313)) (node (node (lf 319523) (lf 16912449620) (lf 319523) (lf 319523)) (node (lf 9076798002144061571222) (lf 13556940874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389615707) (lf 963883583041880142)) (node (node (lf 11142328850567594819598) (lf 882796792805621798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 141302345441489) (lf 8117540285406610391122) (lf 141302345441489) (lf 141302345441489)) (lf 17249050873) (lf 837761893560287260))) (node (node (node (lf 11476885643) (lf 123156577386536) (lf 11476885643) (lf 11476885643)) (node (lf 12027664488512300269574) (lf 127552476479496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772246187) (lf 3260747)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 1712209) (lf 972870983906426922) (lf 1712209) (lf 1712209)) (lf 1990771) (lf 3506557)) (node (node (lf 100617059360903) (lf 1008919572671791182) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133398278219) (lf 129757136912476) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005) (lf 79170474573840)) (node (node (lf 104465886920854) (lf 14497079384) (lf 104465886920854) (lf 104465886920854)) (lf 1990891) (lf 3293443) (lf 12482723868)))) (node (node (node (node (lf 548869) (lf 981897974504865820) (lf 548869) (lf 548869)) (node (lf 33539064438813) (lf 936856481008582724) (lf 33539064438813) (lf 33539064438813)) (lf 6912794663) (lf 3162407)) (node (node (lf 9731956871) (lf 9150422824656682041388) (lf 9731956871) (lf 9731956871)) (node (lf 13893197963) (lf 111060070252556) (lf 13893197963) (lf 13893197963)) (lf 139104396091565) (lf 3178845)) (node (node (lf 221199) (lf 12885590080) (lf 221199) (lf 221199)) (node (lf 102158438020456222074355730) (lf 950328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 7986667575) (lf 13087637548)) (node (node (lf 32438747504683) (lf 9298167937122211463254) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725718605853) (lf 120954064437304) (lf 68725718605853) (lf 68725718605853)) (lf 909407) (lf 864770298930003984))) (node (node (node (lf 10134560903) (lf 774711500521963560) (lf 10134560903) (lf 10134560903)) (node (lf 1581121) (lf 990902975072010314) (lf 1581121) (lf 1581121)) (lf 13282160193960349040680) (lf 3424567)) (node (node (lf 114908697059469) (lf 8265069181109560524844) (lf 114908697059469) (lf 114908697059469)) (node (lf 14027366541) (lf 8117513225325939146764) (lf 14027366541) (lf 14027366541)) (lf 16175194287) (lf 3178857)) (node (node (lf 2214830097) (lf 13825114190) (lf 2214830097) (lf 2214830097)) (node (lf 12544308438262711230546) (lf 127556503011396) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950943320) (lf 1597524)) (node (node (lf 59927477723179) (lf 12818939916) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843423) (lf 909834884653596740) (lf 1843423) (lf 1843423)) (lf 9445859000902036996286) (lf 1080943082922999824))) (node (node (node (lf 11342520455) (lf 837761895305265192) (lf 11342520455) (lf 11342520455)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (lf 8255283307) (lf 3195205)) (node (node (lf 1761431) (lf 138550143057966) (lf 1761431) (lf 1761431)) (node (lf 100949364644900102929432590) (lf 972868784883204134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107217) (lf 3342709)) (node (node (lf 1876137) (lf 136353804124246) (lf 1876137) (lf 1876137)) (node (lf 53332287348821) (lf 127557308317776) (lf 53332287348821) (lf 53332287348821)) (lf 16980599019) (lf 117660831105108)) (node (node (lf 1071961176664260774) (lf 1564722) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9445746397716005191840) (lf 17249018097) (lf 1116985074618007580))) (node (node (node (lf 1155085) (lf 9150512894450206359592) (lf 1155085) (lf 1155085)) (node (lf 127008023109831) (lf 972852292208754696) (lf 127008023109831) (lf 127008023109831)) (lf 62129722712109) (lf 3178833)) (node (node (lf 6107389979) (lf 105565599039546) (lf 6107389979) (lf 6107389979)) (node (lf 62128917192721) (lf 13556596786) (lf 62128917192721) (lf 62128917192721)) (lf 8255332435) (lf 3408255)) (node (node (lf 1035927981531660455) (lf 8265123242996786741326) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 121510733439179) (lf 15838642284) (lf 121510733439179) (lf 121510733439179)) (lf 114852565098911132447113276) (lf 7084306408210998558736)) (node (node (lf 35737953558569) (lf 14764728412) (lf 35737953558569) (lf 35737953558569)) (lf 1876069) (lf 3211529) (lf 1080966172666970140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745450012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723839311917) (lf 990899676537126980) (lf 68723839311917) (lf 68723839311917)) (lf 15638257831) (lf 3424553)) (node (node (lf 13892706443) (lf 8265006130714777223212) (lf 13892706443) (lf 13892706443)) (node (lf 8634058124478159274122) (lf 127552744914956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906676909) (lf 3375457)) (node (node (lf 1319067) (lf 131954281152576) (lf 1319067) (lf 1319067)) (node (lf 133055538421954) (lf 13959299132) (lf 133055538421954) (lf 133055538421954)) (lf 16712130743) (lf 107214598209590)) (node (node (lf 96218878664843) (lf 9298240000213807661152) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725718556701) (lf 990899676335603772) (lf 68725718556701) (lf 68725718556701)) (lf 2105583) (lf 9664364560))) (node (node (node (lf 13355835527) (lf 95668786282536) (lf 13355835527) (lf 13355835527)) (node (lf 11806492703664705601568) (lf 122609506091088) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136904835915945) (lf 3391803)) (node (node (lf 720655664502898824) (lf 8855446056262632734764) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15906611397) (lf 107763280150566) (lf 15906611397) (lf 15906611397)) (lf 16040911023) (lf 3178861)) (node (node (lf 6509830161) (lf 131955220676686) (lf 6509830161) (lf 6509830161)) (node (lf 103366625961301253300994070) (lf 114362497499206) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141303956185305) (lf 16107044899)) (node (node (lf 11068532865973856059404) (lf 909804096918732812) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1843297) (lf 945863681672626244) (lf 1843297) (lf 1843297)) (lf 8658067553) (lf 9150548910053085855760))) (node (node (node (lf 5033271307) (lf 864783493069537320) (lf 5033271307) (lf 5033271307)) (node (lf 1459221260487139394) (lf 93467615510536) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040960235) (lf 3342661)) (node (node (lf 1237129) (lf 105565330604086) (lf 1237129) (lf 1237129)) (node (lf 114912858267791) (lf 107763548586026) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347153) (lf 3449251)) (node (node (lf 30239724216359) (lf 136354072559706) (lf 30239724216359) (lf 30239724216359)) (node (lf 12691900407449987498068) (lf 120960372670546) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16846315707) (lf 1008923977362178134)) (node (node (lf 32439284424723) (lf 13154115652) (lf 32439284424723) (lf 32439284424723)) (lf 942187) (lf 17248952513) (lf 94563637493788))) (node (node (node (lf 9887652990688889487364) (lf 9150593959243499175976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 963883583311200390) (lf 8117513223126915891208) (lf 963883583311200390) (lf 963883583311200390)) (lf 13429734148749317144620) (lf 3227987)) (node (node (lf 119859250946186) (lf 8855301948771138011194) (lf 119859250946186) (lf 119859250946186)) (node (lf 16174948559) (lf 15838576690) (lf 16174948559) (lf 16174948559)) (lf 137455464243410) (lf 878304191582781456)) (node (node (lf 1384489) (lf 9298239990318203011150) (lf 1384489) (lf 1384489)) (node (lf 120410684874907) (lf 127550328635448) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606910172) (lf 7084324422609508073488)) (node (node (lf 1405189058262908968) (lf 15839256684) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 7852630117) (lf 3375377) (lf 105558753935388)))) (node (node (node (node (lf 13020250246) (lf 1135026961187029020) (lf 13020250246) (lf 13020250246)) (node (lf 532543) (lf 122608700784708) (lf 532543) (lf 532543)) (lf 16577781927) (lf 3391789)) (node (node (lf 44531361898505) (lf 11543412780) (lf 44531361898505) (lf 44531361898505)) (node (lf 14027415693) (lf 882782497342423052) (lf 14027415693) (lf 14027415693)) (lf 7584211023) (lf 3490145)) (node (node (lf 1269911) (lf 8855365002464456196160) (lf 1269911) (lf 1269911)) (node (lf 64327403610195) (lf 15570108476) (lf 64327403610195) (lf 64327403610195)) (lf 16577781943) (lf 981891933633462330)) (node (node (lf 102816082649227) (lf 9127583752) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980353243) (lf 115456506216508) (lf 16980353243) (lf 16980353243)) (lf 2056431) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 7084369471799921393704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 140750441922720) (lf 1062964968028889170) (lf 140750441922720) (lf 140750441922720)) (lf 136905372803241) (lf 3375425)) (node (node (lf 936836693155217544) (lf 102266258800686) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1062970472298791108) (lf 118758396592166) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 62129856946281) (lf 3375473)) (node (node (lf 1843361) (lf 14630469716) (lf 1843361) (lf 1843361)) (node (lf 119311441649815) (lf 115462277578826) (lf 119311441649815) (lf 119311441649815)) (lf 136905708339416) (lf 16912449571)) (node (node (lf 130303739125901) (lf 990868890211549196) (lf 130303739125901) (lf 130303739125901)) (node (lf 106390194929471084095537184) (lf 8117513257211776352326) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658034753) (lf 9150666003643397701648))) (node (node (node (lf 11476770955) (lf 113260972589096) (lf 11476770955) (lf 11476770955)) (node (lf 11953940565910645915652) (lf 111059801817096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943819) (lf 3260743)) (node (node (lf 1777825) (lf 12214501430) (lf 1777825) (lf 1777825)) (node (lf 8191291231262545068174) (lf 120957688315946) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1085498367919587536) (lf 3375485)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (node (lf 16711885015) (lf 127557845188696) (lf 16711885015) (lf 16711885015)) (lf 2072701) (lf 1135030264486920288)) (node (node (lf 31339772796951) (lf 13556768842) (lf 31339772796951) (lf 31339772796951)) (lf 1990885) (lf 3219847) (lf 11677319196))) (node (node (node (lf 11611021453) (lf 6863008545114027376684) (lf 11611021453) (lf 11611021453)) (node (lf 1663051) (lf 91268860657676) (lf 1663051) (lf 1663051)) (lf 132507057873069) (lf 3424599)) (node (node (lf 10478164998020239958042) (lf 131953878499386) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15101206673) (lf 13288128568) (lf 15101206673) (lf 15101206673)) (lf 68727329300565) (lf 1597468)) (node (node (lf 57728185999369) (lf 1135026961187029076) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029609626) (lf 990899676335603768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105000063196) (lf 8264916043329066860560)) (node (node (lf 94905178124558541550600218) (lf 12818284600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638241477) (lf 3522833) (lf 13825064988))))) (node (node (node (node (node (lf 90117) (lf 16107044892) (lf 90117) (lf 90117)) (node (lf 35738222026797) (lf 891820484734795844) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3359007)) (node (node (lf 5301739535) (lf 837764094328520748) (lf 5301739535) (lf 5301739535)) (node (lf 99740291233317385788735498) (lf 9395732492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175177957) (lf 3440987)) (node (node (lf 270351) (lf 9298239979323086733370) (lf 270351) (lf 270351)) (node (lf 50033618231379) (lf 14764703800) (lf 50033618231379) (lf 50033618231379)) (lf 8121147479) (lf 11274616867)) (node (node (lf 15637749897) (lf 9150566962934502342742) (lf 15637749897) (lf 15637749897)) (node (lf 53332555816989) (lf 1062968266563715128) (lf 53332555816989) (lf 53332555816989)) (lf 1007735) (lf 102264245534736))) (node (node (node (lf 4764803079) (lf 6862963506918730334248) (lf 4764803079) (lf 4764803079)) (node (lf 1564859) (lf 936859779543466058) (lf 1564859) (lf 1564859)) (lf 66528037642341) (lf 3162419)) (node (node (lf 10035389081661512728588) (lf 136350985551916) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 15906463885) (lf 8560172032700990390284) (lf 15906463885) (lf 15906463885)) (lf 16175194347) (lf 3228003)) (node (node (lf 1564815) (lf 9298167925027583557696) (lf 1564815) (lf 1564815)) (node (lf 64327672078421) (lf 115461874925636) (lf 64327672078421) (lf 64327672078421)) (lf 66528306077753) (lf 12885450816)) (node (node (lf 1053944579064422538) (lf 990866691188293640) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 778331) (lf 127551134302268) (lf 778331) (lf 778331)) (lf 2023615) (lf 9298086833846011674640))) (node (node (node (lf 1188972292462395396) (lf 9297978760649094119464) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 614467) (lf 1044956066809110620) (lf 614467) (lf 614467)) (lf 1117024664621465768) (lf 3522881)) (node (node (lf 5838921751) (lf 123156980039726) (lf 5838921751) (lf 5838921751)) (node (lf 1695823) (lf 91263492096038) (lf 1695823) (lf 1695823)) (lf 13577380161132323209296) (lf 3178869)) (node (node (lf 352291) (lf 119861129461846) (lf 352291) (lf 352291)) (node (lf 9076798002144061472918) (lf 115462680232016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389615675) (lf 1008919579315667022)) (node (node (lf 131403384971431) (lf 12819185706) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622460577) (lf 972892976018292818) (lf 123709622460577) (lf 123709622460577)) (lf 17249050865) (lf 864783491727163420))) (node (node (node (lf 13624369291) (lf 131952670539816) (lf 13624369291) (lf 13624369291)) (node (lf 12027736546106338197510) (lf 129751499767816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224444023324234301610) (lf 3293515)) (node (node (lf 1946378251) (lf 138550679928886) (lf 1946378251) (lf 1946378251)) (node (lf 62128917192783) (lf 458802) (lf 62128917192783) (lf 62128917192783)) (lf 8255348851) (lf 3539325)) (node (node (lf 127005875364007) (lf 1080977167783460942) (lf 127005875364007) (lf 127005875364007)) (node (lf 67626072694859) (lf 14764900444) (lf 67626072694859) (lf 67626072694859)) (lf 68726792364093) (lf 1008885487810871312)) (node (node (lf 135252682399910) (lf 14496292952) (lf 135252682399910) (lf 135252682399910)) (lf 1925315) (lf 3318163) (lf 927843783054671900)))) (node (node (node (node (lf 90119) (lf 1008919572671741980) (lf 90119) (lf 90119)) (node (lf 68723570860077) (lf 945863680263340100) (lf 68723570860077) (lf 68723570860077)) (lf 16040927463) (lf 3211559)) (node (node (lf 11745239183) (lf 105564659515436) (lf 11745239183) (lf 11745239183)) (node (lf 15772377291) (lf 114358605185036) (lf 15772377291) (lf 15772377291)) (lf 16175177901) (lf 3244381)) (node (node (lf 188431) (lf 117660629778496) (lf 188431) (lf 188431)) (node (lf 133605361377491) (lf 13153894460) (lf 133605361377491) (lf 133605361377491)) (lf 16712130803) (lf 107214061338670)) (node (node (lf 90068884478223274941366282) (lf 8855446081551400173658) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057749) (lf 1062977062656868408) (lf 68725987057749) (lf 68725987057749)) (lf 115457138689183988937637950) (lf 8265006115321614434320))) (node (node (node (lf 11208302727) (lf 8264916056523206393896) (lf 11208302727) (lf 11208302727)) (node (lf 11806208975238779568160) (lf 1062960569982378058) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13282196222757368004648) (lf 3178809)) (node (node (lf 114908697059465) (lf 8855364991469339918380) (lf 114908697059465) (lf 114908697059465)) (node (lf 15906611409) (lf 945832895347048460) (lf 15906611409) (lf 15906611409)) (lf 16040943823) (lf 3211625)) (node (node (lf 4362346525) (lf 117661569302606) (lf 4362346525) (lf 4362346525)) (node (lf 1761367) (lf 129755526299716) (lf 1761367) (lf 1761367)) (lf 113643749955258445950812216) (lf 14362894422)) (node (node (lf 59926403964941) (lf 9396019212) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827035) (lf 936856482417868868) (lf 1827035) (lf 1827035)) (lf 2105473) (lf 1116971880478834704))) (node (node (node (lf 11342585993) (lf 9150422822457658785832) (lf 11342585993) (lf 11342585993)) (node (lf 1663171) (lf 630578718380752904) (lf 1663171) (lf 1663171)) (lf 7315742795) (lf 3227973)) (node (node (lf 12282159239) (lf 7084387493895012302902) (lf 12282159239) (lf 12282159239)) (node (lf 114912858300615) (lf 8560262118987189125158) (lf 114912858300615) (lf 114912858300615)) (lf 132507192074449) (lf 3252619)) (node (node (lf 1876141) (lf 138552827412566) (lf 1876141) (lf 1876141)) (node (lf 66526426882133) (lf 129756331606096) (lf 66526426882133) (lf 66526426882133)) (lf 16980599003) (lf 123158389325908)) (node (node (lf 1071961176664260750) (lf 1564728) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9445746397716005126304) (lf 17249018081) (lf 1134999473395925020))) (node (node (node (lf 15944059559947) (lf 1008898681950863400) (lf 15944059559947) (lf 15944059559947)) (node (lf 118211393151111) (lf 990866690986672136) (lf 118211393151111) (lf 118211393151111)) (lf 68727060930661) (lf 3211601)) (node (node (lf 12550627467) (lf 7600923351756606799930) (lf 12550627467) (lf 12550627467)) (node (lf 1513271053890756686) (lf 13959299122) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7718199347) (lf 3506559)) (node (node (lf 1035923583082487942) (lf 9150593980134220103758) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 138003542139091) (lf 118753161838642) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792886373586534460) (lf 92368640737296)) (node (node (lf 66524816023607) (lf 14967079004) (lf 66524816023607) (lf 66524816023607)) (lf 7315726437) (lf 3293449) (lf 1116994970222805020)))) (node (node (node (node (lf 1138823) (lf 136347495596060) (lf 1138823) (lf 1138823)) (node (lf 68723839311901) (lf 1044942878508122180) (lf 68723839311901) (lf 68723839311901)) (lf 16040911047) (lf 3162411)) (node (node (lf 11745222791) (lf 8855301941074556616748) (lf 11745222791) (lf 11745222791)) (node (lf 14027415749) (lf 129751768203276) (lf 14027415749) (lf 14027415749)) (lf 16980484269) (lf 3408225)) (node (node (lf 1319063) (lf 136352327729216) (lf 1319063) (lf 1319063)) (node (lf 1089990970954113218) (lf 14093533244) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577880279) (lf 981891933365026870)) (node (node (lf 129204361732267) (lf 9298276037806919712880) (lf 129204361732267) (lf 129204361732267)) (node (lf 12839492374438441861204) (lf 107759924707388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105567) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 7600842277067709333544) (lf 11208417415) (lf 11208417415)) (node (lf 11806492703664705568800) (lf 972892974609006674) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905372803301) (lf 3522875)) (node (node (lf 936828446616682632) (lf 9298167914032467279916) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 14832672909) (lf 108862791794726) (lf 14832672909) (lf 14832672909)) (lf 16040714415) (lf 3244397)) (node (node (lf 6510092321) (lf 136353267253326) (lf 6510092321) (lf 6510092321)) (node (lf 103367511432038939215151126) (lf 120959567364166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315186392) (lf 16107044931)) (node (node (lf 1351139265865949196) (lf 936825694683004940) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 53332555800657) (lf 8117540277710028996676) (lf 53332555800657) (lf 53332555800657)) (lf 8658067521) (lf 8265123208911926280208))) (node (node (node (lf 5033517067) (lf 8265006128515753967656) (lf 5033517067) (lf 5033517067)) (node (lf 1459212463387459588) (lf 9127264264) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16846266603) (lf 3162439)) (node (node (lf 1777815) (lf 864791189650931766) (lf 1777815) (lf 1777815)) (node (lf 131405532717255) (lf 111062083518506) (lf 131405532717255) (lf 131405532717255)) (lf 141303419314385) (lf 3539321)) (node (node (lf 56628540203047) (lf 138553095848026) (lf 56628540203047) (lf 56628540203047)) (node (lf 1549304248486510676) (lf 129756465823826) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16846250203) (lf 1135024766928781398)) (node (node (lf 11289920813158002606098) (lf 13289119814) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 106994141370981130044981282) (lf 17248821441) (lf 1008900880973791260))) (node (node (node (lf 9887652997285959254020) (lf 9150666016837537234984) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1035941177349128326) (lf 945830696323792904) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13429788191944845590572) (lf 3277139)) (node (node (lf 51131384569869) (lf 9150449853951027707962) (lf 51131384569869) (lf 51131384569869)) (node (lf 14027448465) (lf 950322) (lf 14027448465) (lf 14027448465)) (lf 68727597867123) (lf 13087408144)) (node (node (lf 31338833174537) (lf 981902372551442516) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224371956933029675210) (lf 7785119800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140754468946156) (lf 94567664025616)) (node (node (lf 1531963) (lf 15838576735) (lf 1531963) (lf 1531963)) (lf 7315693637) (lf 3440913) (lf 1008911876090232860)))) (node (node (node (node (lf 872488965) (lf 1080987063388209180) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 909835982755938374) (lf 516155) (lf 516155)) (lf 15503777959) (lf 3457325)) (node (node (lf 44531361882121) (lf 117659287601196) (lf 44531361882121) (lf 44531361882121)) (node (lf 14832722117) (lf 1044912086343680012) (lf 14832722117) (lf 14832722117)) (lf 7584210991) (lf 3514795)) (node (node (lf 1269903) (lf 1008911876090396736) (lf 1269903) (lf 1269903)) (node (lf 51132995625029) (lf 15838576700) (lf 51132995625029) (lf 51132995625029)) (lf 16577650871) (lf 1008913531397734458)) (node (node (lf 837765199746654346) (lf 882780300131205128) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16980386013) (lf 990910671452045372) (lf 16980386013) (lf 16980386013)) (lf 2056415) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (node (lf 140750441922720) (lf 115456506216511) (lf 140750441922720) (lf 140750441922720)) (lf 1117024664621465828) (lf 3408193)) (node (node (lf 5570453523) (lf 105564793733166) (lf 5570453523) (lf 5570453523)) (node (lf 990906280788394124) (lf 120957419880486) (lf 990906280788394124) (lf 990906280788394124)) (lf 62129722695761) (lf 3457393)) (node (node (lf 12953329809) (lf 15033172052) (lf 12953329809) (lf 12953329809)) (node (lf 135804116164807) (lf 118760812511306) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410315186392) (lf 16912449603)) (node (node (lf 15906218125) (lf 1044912086343999500) (lf 15906218125) (lf 15906218125)) (node (lf 106390194929471084095471648) (lf 945864781184254022) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8657969249) (lf 9298239956233342550032))) (node (node (node (lf 13624254603) (lf 11274977320) (lf 13624254603) (lf 13624254603)) (node (lf 15302435010) (lf 114358336749576) (lf 15302435010) (lf 15302435010)) (lf 16040943787) (lf 3162443)) (node (node (lf 1777801) (lf 119858981978166) (lf 1777801) (lf 1777801)) (node (lf 8781650092566125297806) (lf 127554758180906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1153054011731837136) (lf 3391869)) (node (node (lf 96218610196615) (lf 136355548954736) (lf 96218610196615) (lf 96218610196615)) (node (lf 16711950553) (lf 129756868477016) (lf 16711950553) (lf 16711950553)) (lf 68727732084845) (lf 837748699420655632)) (node (node (lf 31339772698647) (lf 13960208464) (lf 31339772698647) (lf 31339772698647)) (lf 1876163) (lf 3227907) (lf 864791188308672540))) (node (node (node (lf 94567664820362) (lf 7084369473998944649260) (lf 94567664820362) (lf 94567664820362)) (node (lf 12175328519692063694914) (lf 747674507715854348) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980484331) (lf 3178841)) (node (node (lf 85837127663781805736280076) (lf 136351925076026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16174948497) (lf 13556596792) (lf 16174948497) (lf 16174948497)) (lf 13724936103172250681444) (lf 13086916636)) (node (node (lf 10920940896786378440712) (lf 1080987063388209236) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9224371956382669815962) (lf 107759924707384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140754468831452) (lf 8855211853688846254096)) (node (node (lf 104466155389082) (lf 12818743352) (lf 104466155389082) (lf 104466155389082)) (lf 1908965) (lf 3391773) (lf 688156))))) (node (node (node (node (node (lf 155653) (lf 16643981340) (lf 155653) (lf 155653)) (node (lf 35738222026781) (lf 909834883244310596) (lf 35738222026781) (lf 35738222026781)) (lf 7047274567) (lf 3490079)) (node (node (lf 5301985295) (lf 8264979109117012951084) (lf 5301985295) (lf 5301985295)) (node (lf 14698537163) (lf 107761535320076) (lf 14698537163) (lf 14698537163)) (lf 132507057823917) (lf 3490139)) (node (node (lf 778273) (lf 9298276008120105762874) (lf 778273) (lf 778273)) (node (lf 102158438020456222141603906) (lf 15570108472) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147447) (lf 11274838056)) (node (node (lf 127554691580040) (lf 9298140915524447191126) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718605909) (lf 118755041148984) (lf 68725718605909) (lf 68725718605909)) (lf 1007727) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 7084324435803647606824) (lf 4765048839) (lf 4765048839)) (node (lf 1564855) (lf 945866978798223434) (lf 1564855) (lf 1564855)) (lf 62129454227497) (lf 3227955)) (node (node (lf 10035389081661512728584) (lf 138550008840236) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 14832771269) (lf 7748569336651822268428) (lf 14832771269) (lf 14832771269)) (lf 16175194343) (lf 3309923)) (node (node (lf 8191210140627507527822) (lf 9298239982621621616704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327403610181) (lf 118760409858116) (lf 64327403610181) (lf 64327403610181)) (lf 66528305946681) (lf 13087801408)) (node (node (lf 1417261) (lf 747674510333100044) (lf 1417261) (lf 1417261)) (node (lf 778327) (lf 8117459212916736180292) (lf 778327) (lf 778327)) (lf 1958111) (lf 963849490866536464))) (node (node (node (lf 1188972292932182020) (lf 7084387486198430908456) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 680003) (lf 1062970465587028060) (lf 680003) (lf 680003)) (lf 1117024664621449384) (lf 3547567)) (node (node (lf 1237127) (lf 131953073193006) (lf 1237127) (lf 1237127)) (node (lf 44535523139655) (lf 972868784883171366) (lf 44535523139655) (lf 44535523139655)) (lf 13577380161132188991568) (lf 3277173)) (node (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 118761215164496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255135803) (lf 1135020368882270286)) (node (node (lf 131403384971407) (lf 11409285162) (lf 131403384971407) (lf 131403384971407)) (node (lf 9445746397716005191888) (lf 990907374527807570) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 17249050849) (lf 11274616860))) (node (node (node (lf 13624500363) (lf 136350717116456) (lf 13624500363) (lf 13624500363)) (node (lf 12027736550504384708614) (lf 9127755784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941613) (lf 3359055)) (node (node (lf 3959660571) (lf 1116992771199762486) (lf 3959660571) (lf 3959660571)) (node (lf 53331750412305) (lf 491570) (lf 53331750412305) (lf 53331750412305)) (lf 7852679251) (lf 3359103)) (node (node (lf 127005875298439) (lf 1117005965339295822) (lf 127005875298439) (lf 127005875298439)) (node (lf 104576584825608357357961242) (lf 129757942218856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658288700) (lf 1080943082922541072)) (node (node (lf 135252682399894) (lf 14967046232) (lf 135252682399894) (lf 135252682399894)) (lf 1990851) (lf 3350935) (lf 102260219002908)))) (node (node (node (node (lf 155655) (lf 1080977167783411740) (lf 155655) (lf 155655)) (node (lf 68723570860061) (lf 1004418178778546244) (lf 68723570860061) (lf 68723570860061)) (lf 16577798375) (lf 3227943)) (node (node (lf 13892722831) (lf 7600923344060025405484) (lf 13892722831) (lf 13892722831)) (node (lf 14698504331) (lf 118756651761676) (lf 14698504331) (lf 14698504331)) (lf 16980484325) (lf 3277149)) (node (node (lf 778263) (lf 119859653066816) (lf 778263) (lf 778263)) (node (lf 119861130453186) (lf 13288128572) (lf 119861130453186) (lf 119861130453186)) (lf 16712130791) (lf 878304194132918326)) (node (node (lf 90068884532266470469812234) (lf 9298167939321234718810) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555767837) (lf 945863679390810172) (lf 53332555767837) (lf 53332555767837)) (lf 2105595) (lf 8855301925681393827856))) (node (node (node (lf 13355786375) (lf 9150359772062875484200) (lf 13355786375) (lf 13355786375)) (node (lf 11806492703664705601592) (lf 1004418179583852624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136905372803303) (lf 3309881)) (node (node (lf 114908697043081) (lf 1080958476085788716) (lf 114908697043081) (lf 114908697043081)) (node (lf 14832771213) (lf 11140530214) (lf 14832771213) (lf 14832771213)) (lf 16040943791) (lf 3260777)) (node (node (lf 6509830173) (lf 119860592590926) (lf 6509830173) (lf 6509830173)) (node (lf 48934106587207) (lf 13154287684) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955258445145505848) (lf 14631329882)) (node (node (lf 59927477723149) (lf 882782499154460684) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827031) (lf 7969939303522319876164) (lf 1827031) (lf 1827031)) (lf 8658067577) (lf 1134986279256752144))) (node (node (node (lf 92368641532038) (lf 9297996775047603634216) (lf 92368641532038) (lf 92368641532038)) (node (lf 1728707) (lf 91268592222216) (lf 1728707) (lf 1728707)) (lf 7315742763) (lf 3260741)) (node (node (lf 14429642887) (lf 102266795671606) (lf 14429642887) (lf 14429642887)) (node (lf 114912858300559) (lf 11408965674) (lf 114912858300559) (lf 114912858300559)) (lf 141303419347177) (lf 3375481)) (node (node (lf 15302230184) (lf 123159932829786) (lf 15302230184) (lf 15302230184)) (node (lf 66526963769431) (lf 13959594064) (lf 66526963769431) (lf 66526963769431)) (lf 16980598971) (lf 131954482479188)) (node (node (lf 1071961176664227982) (lf 1564732) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9445746397715736690848) (lf 17249018049) (lf 11543085084))) (node (node (node (lf 15944059559941) (lf 1116985074618368040) (lf 15944059559941) (lf 15944059559941)) (node (lf 127007486173319) (lf 972852292208787464) (lf 127007486173319) (lf 127007486173319)) (lf 62129722662957) (lf 3244369)) (node (node (lf 14698111115) (lf 864793388674187322) (lf 14698111115) (lf 14698111115)) (node (lf 1513262256791076880) (lf 14496235570) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577880275) (lf 3539327)) (node (node (lf 1035927981128999046) (lf 9298167932724164952142) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510733439131) (lf 118753161871410) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180253) (lf 756683907872915472)) (node (node (lf 66524279136297) (lf 15570821224) (lf 66524279136297) (lf 66524279136297)) (lf 7852597349) (lf 3326217) (lf 12885426204)))) (node (node (node (node (lf 1597575) (lf 138546787287068) (lf 1597575) (lf 1597575)) (node (lf 68723570745373) (lf 1044942872669577284) (lf 68723570745373) (lf 68723570745373)) (lf 16040911015) (lf 3244331)) (node (node (lf 13892706439) (lf 9150449846254446313516) (lf 13892706439) (lf 13892706439)) (node (lf 14832771275) (lf 9396191244) (lf 14832771275) (lf 14832771275)) (lf 9298240007368016167084) (lf 3440993)) (node (node (lf 1319055) (lf 138551351017536) (lf 1319055) (lf 1319055)) (node (lf 51133264076883) (lf 14496235580) (lf 51133264076883) (lf 51133264076883)) (lf 16577880247) (lf 13087752250)) (node (node (lf 102815948431499) (lf 630578720997998600) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101305051) (lf 972886377069330492) (lf 15101305051) (lf 15101305051)) (lf 2105535) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 9150368779262130241576) (lf 13355901063) (lf 13355901063)) (node (lf 12953567392) (lf 990907373118521426) (lf 12953567392) (lf 12953567392)) (lf 132506789388457) (lf 3326269)) (node (node (lf 936836693155233932) (lf 9298276000423524368428) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 15906414733) (lf 111061815083046) (lf 15906414733) (lf 15906414733)) (lf 8855513644349823500462) (lf 3342701)) (node (node (lf 1319057) (lf 138552290541646) (lf 1319057) (lf 1319057)) (node (lf 119311441748167) (lf 129755660517446) (lf 119311441748167) (lf 119311441748167)) (lf 140754200477928) (lf 16107724912)) (node (node (lf 11611234445) (lf 945832893937762316) (lf 11611234445) (lf 11611234445)) (node (lf 106390194929471084095537232) (lf 972885279436898372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 8658034801) (lf 9150593946049359642640))) (node (node (node (lf 9597722763) (lf 9150449844055423057960) (lf 9597722763) (lf 9597722763)) (node (lf 1459221259480481796) (lf 9127297032) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15906726091) (lf 3211591)) (node (node (lf 14563860617) (lf 9298023804341949300790) (lf 14563860617) (lf 14563860617)) (node (lf 113813078204559) (lf 114360618450986) (lf 113813078204559) (lf 113813078204559)) (lf 9445818464107210014928) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 131956428636256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 136904298930391) (lf 14093811794) (lf 136904298930391) (lf 136904298930391)) (lf 16846250171) (lf 1008926176385433690)) (node (node (lf 11289920815357025861650) (lf 13288333382) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1892581) (lf 3162371) (lf 1080958476085461020))) (node (node (node (lf 9731940491) (lf 9298275998224501112872) (lf 9731940491) (lf 9731940491)) (node (lf 1035945575395639430) (lf 8560262102494514708488) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104396091627) (lf 3424597)) (node (node (lf 10478020867438799962124) (lf 12482936890) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 132506252353743) (lf 491576) (lf 132506252353743) (lf 132506252353743)) (lf 68727597867093) (lf 107212048072720)) (node (node (lf 57728185999399) (lf 1008923970718318676) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191345281055680184474) (lf 945863679390810168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 140754468946140) (lf 7600833256674315042832)) (node (node (lf 33539064487979) (lf 1564788) (lf 33539064487979) (lf 33539064487979)) (lf 7852564549) (lf 3457297) (lf 1080969471201902620)))) (node (node (node (node (lf 4630585349) (lf 1135030259721961500) (lf 4630585349) (lf 4630585349)) (node (lf 516151) (lf 972886377539240006) (lf 516151) (lf 516151)) (lf 9076870068535266164902) (lf 3359023)) (node (node (lf 44532435656717) (lf 119858310889516) (lf 44532435656717) (lf 44532435656717)) (node (lf 13624713357) (lf 1044912086343712780) (lf 13624713357) (lf 13624713357)) (lf 7449960527) (lf 3539297)) (node (node (lf 1564827) (lf 1116998268757901376) (lf 1564827) (lf 1564827)) (node (lf 64327672045651) (lf 950332) (lf 64327672045651) (lf 64327672045651)) (lf 2039929) (lf 1080971125435793466)) (node (node (lf 1053944579064430763) (lf 891787499385962504) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 138553499295962) (lf 1044953867785797692) (lf 138553499295962) (lf 138553499295962)) (lf 2056383) (lf 138548129792016))) (node (node (node (lf 22541129293829) (lf 819747496795750440) (lf 22541129293829) (lf 22541129293829)) (node (lf 1597507) (lf 122609640308818) (lf 1597507) (lf 1597507)) (lf 9150666052579048063144) (lf 3440961)) (node (node (lf 1237015) (lf 864786791604420654) (lf 1237015) (lf 1237015)) (node (lf 1062963874826322060) (lf 127554489745446) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13577380161132323242088) (lf 3482023)) (node (node (lf 15100813457) (lf 16107044948) (lf 15100813457) (lf 15100813457)) (node (lf 9076798002144061571270) (lf 120959835799626) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754200363224) (lf 16913031292)) (node (node (lf 129753983303820) (lf 1062926485121916940) (lf 129753983303820) (lf 129753983303820)) (node (lf 106390194929471083827036192) (lf 990900777458040902) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8657969217) (lf 774711497837576220))) (node (node (node (lf 11476787339) (lf 117659019165736) (lf 11476787339) (lf 11476787339)) (node (lf 1630279) (lf 118756383326216) (lf 1630279) (lf 1630279)) (lf 16846250187) (lf 3195211)) (node (node (lf 14563942537) (lf 123157516910646) (lf 14563942537) (lf 14563942537)) (node (lf 8781650092566125265038) (lf 129753781469226) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153054011731804368) (lf 3416479)) (node (node (lf 100616656707719) (lf 138554572243056) (lf 100616656707719) (lf 100616656707719)) (node (lf 136354476007638) (lf 14496464984) (lf 136354476007638) (lf 136354476007638)) (lf 68727329366109) (lf 9663905808)) (node (node (lf 93696104730989123407757334) (lf 13959422032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925351) (lf 3252619) (lf 12214255644))) (node (node (node (lf 1140973579) (lf 100067101294636) (lf 1140973579) (lf 1140973579)) (node (lf 12175256455500754599946) (lf 93467883945996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 139104127639725) (lf 3211609)) (node (node (lf 10478164998020038606860) (lf 138550948364346) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 132506252353681) (lf 13959299128) (lf 132506252353681) (lf 132506252353681)) (lf 13724918087124272316500) (lf 119859854393372)) (node (node (lf 11342766217) (lf 1117015860944044116) (lf 11342766217) (lf 11342766217)) (node (lf 1810525) (lf 972892974139195448) (lf 1810525) (lf 1810525)) (lf 1056891) (lf 95667175669776)) (node (node (lf 137451705688234) (lf 107758515421244) (lf 137451705688234) (lf 137451705688234)) (lf 15906676933) (lf 3473693) (lf 14362001436))))) (node (node (node (node (node (lf 286725) (lf 16912449564) (lf 286725) (lf 286725)) (node (lf 68723839311931) (lf 936856487451033668) (lf 68723839311931) (lf 68723839311931)) (lf 7047274535) (lf 3522847)) (node (node (lf 9731956875) (lf 8855274919476792344620) (lf 9731956875) (lf 9731956875)) (node (lf 15772278987) (lf 108861046964236) (lf 15772278987) (lf 15772278987)) (lf 16980517101) (lf 3539291)) (node (node (lf 221207) (lf 113262583201856) (lf 221207) (lf 221207)) (node (lf 102158438002440724053245970) (lf 15838576696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986896951) (lf 13087604776)) (node (node (lf 1400875) (lf 9150593984532266614870) (lf 1400875) (lf 1400875)) (node (lf 51133398294557) (lf 1044956066809086008) (lf 51133398294557) (lf 51133398294557)) (lf 974959) (lf 7600923328666862616592))) (node (node (node (lf 9597689991) (lf 94569274638376) (lf 9597689991) (lf 9597689991)) (node (lf 1564847) (lf 972888576562495562) (lf 1564847) (lf 1564847)) (lf 66528037642281) (lf 3326259)) (node (node (lf 10035389081661512712200) (lf 927836086876094508) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 15906513093) (lf 936825696092291084) (lf 15906513093) (lf 15906513093)) (lf 16175194319) (lf 3342691)) (node (node (lf 1318945) (lf 9298276011418640646208) (lf 1318945) (lf 1318945)) (node (lf 64327672045637) (lf 120959433146436) (lf 64327672045637) (lf 64327672045637)) (lf 66527500640313) (lf 13826023502)) (node (node (lf 33538124898317) (lf 765688908842614796) (lf 33538124898317) (lf 33538124898317)) (node (lf 778319) (lf 891820486144081988) (lf 778319) (lf 778319)) (lf 1958079) (lf 1008885487811330064))) (node (node (node (lf 9731907719) (lf 102265856147496) (lf 9731907719) (lf 9731907719)) (node (lf 1614019) (lf 127556167565416) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3178821)) (node (node (lf 1499287) (lf 136351119769646) (lf 1499287) (lf 1499287)) (node (lf 100949364644900102929465358) (lf 990883183661088806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107241) (lf 3309941)) (node (node (lf 1417385) (lf 131955757547606) (lf 1417385) (lf 1417385)) (node (lf 1777753) (lf 120960238452816) (lf 1777753) (lf 1777753)) (lf 16980599027) (lf 117653516222499)) (node (node (lf 855780147877691534) (lf 990885382885965866) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8302034753247350751392) (lf 990910673062690904) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17249050817) (lf 92364614205468))) (node (node (node (lf 7453250302387237781643) (lf 138549740404776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 98531217821735768159698950) (lf 74770817679368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68727060930667) (lf 3490127)) (node (node (lf 6107144219) (lf 9298276005921082507318) (lf 6107144219) (lf 6107144219)) (node (lf 62127843434513) (lf 13153894450) (lf 62127843434513) (lf 62127843434513)) (lf 7852679219) (lf 3383707)) (node (node (lf 819750800968704134) (lf 8265105228598277226574) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 104576584825608357357895706) (lf 15570206824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672121417788) (lf 6715371526736136437776)) (node (node (lf 1107989974220062870) (lf 14765514844) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1089999768121016514) (lf 3178761) (lf 1008908577555300380)))) (node (node (node (node (lf 155659) (lf 119852807913500) (lf 155659) (lf 155659)) (node (lf 35738221912093) (lf 972885278027612228) (lf 35738221912093) (lf 35738221912093)) (lf 15638257863) (lf 3326247)) (node (node (lf 11745222795) (lf 864785692092792876) (lf 11745222795) (lf 11745222795)) (node (lf 129207314800843) (lf 120955675049996) (lf 129207314800843) (lf 129207314800843)) (lf 139104127590573) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 123158187999296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133055269986498) (lf 13556596796) (lf 133055269986498) (lf 133055269986498)) (lf 16712130775) (lf 13087719478)) (node (node (lf 102816082665643) (lf 9150666047623862812768) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725987057693) (lf 972885277557686332) (lf 68725987057693) (lf 68725987057693)) (lf 2105591) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 9297933724652820332584) (lf 11208351879) (lf 11208351879)) (node (lf 96718788228421268288241696) (lf 972891875097378896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132506789404841) (lf 3359035)) (node (node (lf 114909770817677) (lf 1135001672419541036) (lf 114909770817677) (lf 114909770817677)) (node (lf 15906513037) (lf 11140562982) (lf 15906513037) (lf 15906513037)) (lf 16040911055) (lf 3309929)) (node (node (lf 4362346513) (lf 123159127523406) (lf 4362346513) (lf 4362346513)) (node (lf 103367511432038939215151174) (lf 111063962566726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775456473) (lf 15033983072)) (node (node (lf 1351139265865949226) (lf 891789698409218060) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1827023) (lf 8117513256112264724548) (lf 1827023) (lf 1827023)) (lf 8658067569) (lf 8265105194513416765456))) (node (node (node (lf 2885787659) (lf 105564391079976) (lf 2885787659) (lf 2885787659)) (node (lf 1613893) (lf 7969741112153366380552) (lf 1613893) (lf 1613893)) (lf 7181262891) (lf 3293509)) (node (node (lf 14429905047) (lf 9297996782744185028662) (lf 14429905047) (lf 14429905047)) (node (lf 131405666967751) (lf 11408998442) (lf 131405666967751) (lf 131405666967751)) (lf 132507057856721) (lf 3424633)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (node (lf 66526963769429) (lf 118761349382226) (lf 66526963769429) (lf 66526963769429)) (lf 16846315739) (lf 981902379597906006)) (node (node (lf 8781505959233624260750) (lf 13154902084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 942183) (lf 17248952545) (lf 927836086473162780))) (node (node (node (lf 24740957921293) (lf 1134999473396285480) (lf 24740957921293) (lf 24740957921293)) (node (lf 1035945575865442498) (lf 8117450172732132589576) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 68727060930605) (lf 3162451)) (node (node (lf 14698373275) (lf 8265006138411358617658) (lf 14698373275) (lf 14698373275)) (node (lf 15101206735) (lf 15570108466) (lf 15101206735) (lf 15101206735)) (lf 16846315731) (lf 13086916643)) (node (node (lf 1035927981531652230) (lf 9150666037728258162766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 138003542139035) (lf 118753161871416) (lf 138003542139035) (lf 138003542139035)) (lf 141304224653533) (lf 9150341744470226436112)) (node (node (lf 66524816023593) (lf 15570108511) (lf 66524816023593) (lf 66524816023593)) (lf 7047258181) (lf 3326221) (lf 927847081589604380)))) (node (node (node (node (lf 1597579) (lf 1008926169741606940) (lf 1597579) (lf 1597579)) (node (lf 11658900736126696767532) (lf 1062957271447494724) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 16577781959) (lf 3309867)) (node (node (lf 13892968591) (lf 113261241024556) (lf 13892968591) (lf 13892968591)) (node (lf 15906513099) (lf 76969840934924) (lf 15906513099) (lf 15906513099)) (lf 1957999) (lf 3473761)) (node (node (lf 1564833) (lf 8265069192104676802624) (lf 1564833) (lf 1564833)) (node (lf 48933972369477) (lf 14764703804) (lf 48933972369477) (lf 48933972369477)) (lf 16577781975) (lf 927848738104918074)) (node (node (lf 129205167038635) (lf 12818907144) (lf 129205167038635) (lf 129205167038635)) (node (lf 139103322218715) (lf 972892974139195452) (lf 139103322218715) (lf 139103322218715)) (lf 2056439) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 6863008542915004121128) (lf 13356032135) (lf 13356032135)) (node (lf 140750441922720) (lf 1044950569250971730) (lf 140750441922720) (lf 140750441922720)) (lf 136904835899561) (lf 3350935)) (node (node (lf 936836693155233928) (lf 100067235512366) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 15906611341) (lf 114360350015526) (lf 15906611341) (lf 15906611341)) (lf 1974385) (lf 3285391)) (node (node (lf 1581217) (lf 14362001492) (lf 1581217) (lf 1581217)) (node (lf 135804250415303) (lf 114362765934666) (lf 135804250415303) (lf 135804250415303)) (lf 140754200477912) (lf 16644595832)) (node (node (lf 15906218155) (lf 972854491702034444) (lf 15906218155) (lf 15906218155)) (node (lf 106389051217826615441096736) (lf 990899677946413124) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 8658034785) (lf 9298167898639304491024))) (node (node (node (lf 10403029131) (lf 9298023796645367906344) (lf 10403029131) (lf 10403029131)) (node (lf 11953940565910645915652) (lf 107761266884616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726059) (lf 3227975)) (node (node (lf 1319049) (lf 113261912113206) (lf 1319049) (lf 1319049)) (node (lf 8781650092566125297862) (lf 118758665027626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153054011731837160) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 136354475212896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101272279) (lf 120960775323736) (lf 15101272279) (lf 15101272279)) (lf 16846119099) (lf 1135026965952036954)) (node (node (lf 31339772796967) (lf 13557555274) (lf 31339772796967) (lf 31339772796967)) (lf 1925349) (lf 3187075) (lf 1116987273641295900))) (node (node (node (lf 11610988683) (lf 95669054717996) (lf 11610988683) (lf 11610988683)) (node (lf 8486466157489704943750) (lf 990866692597579784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177963) (lf 3359063)) (node (node (lf 10478164982626875817996) (lf 123157785346106) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16175079633) (lf 13153894456) (lf 16175079633) (lf 16175079633)) (lf 66528306045013) (lf 107214597963804)) (node (node (lf 57727112241161) (lf 1008926169741606996) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956933029675162) (lf 972885277557686328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606910172) (lf 774698306382430224)) (node (node (lf 94905178124558541550665754) (lf 950367) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906709733) (lf 3490065) (lf 1116998268757737500)))) (node (node (node (node (lf 4630618117) (lf 1135039055815114780) (lf 4630618117) (lf 4630618117)) (node (lf 516143) (lf 990900776048754758) (lf 516143) (lf 516143)) (lf 1908841) (lf 3506479)) (node (node (lf 10035172900632860393480) (lf 123156845821996) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15906611403) (lf 76973599064076) (lf 15906611403) (lf 15906611403)) (lf 7449927759) (lf 3162467)) (node (node (lf 1237135) (lf 1135012667535818816) (lf 1237135) (lf 1237135)) (node (lf 64327135158341) (lf 111063828348996) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833) (lf 1135014320964337722)) (node (node (lf 1053937981860438154) (lf 909801897895477256) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1826911) (lf 118755041148988) (lf 1826911) (lf 1826911)) (lf 2023663) (lf 927820693713305616))) (node (node (node (lf 1188959098322862084) (lf 8264961092519480180776) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 565315) (lf 990910671653404760) (lf 565315) (lf 565315)) (lf 1080992019110461608) (lf 3473729)) (node (node (lf 3691175955) (lf 11677630510) (lf 3691175955) (lf 3691175955)) (node (lf 1062970471896088716) (lf 129753513033766) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13577312605488510992464) (lf 3506545)) (node (node (lf 15101075617) (lf 16643981396) (lf 15101075617) (lf 15101075617)) (node (lf 8191327264458147414166) (lf 127556905664586) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056315) (lf 113262784577614)) (node (node (lf 11142328850567594852366) (lf 12819152934) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709890961617) (lf 945870278742392912) (lf 123709890961617) (lf 123709890961617)) (lf 8657838145) (lf 819747494782369820))) (node (node (node (lf 13624270987) (lf 119858042454056) (lf 13624270987) (lf 13624270987)) (node (lf 12027736550504854511682) (lf 120955406614536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16846250155) (lf 3244363)) (node (node (lf 118757994446984) (lf 131953610063926) (lf 118757994446984) (lf 118757994446984)) (node (lf 8781650092016033906830) (lf 11409457194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011597586640) (lf 3441021)) (node (node (lf 127005875314855) (lf 138555109113976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1794139) (lf 127558113624156) (lf 1794139) (lf 1794139)) (lf 68727329366077) (lf 927820693310242832)) (node (node (lf 93696104730988573316399126) (lf 14093639762) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1990887) (lf 3285391) (lf 100061195714588))) (node (node (node (lf 1140973575) (lf 102266124582956) (lf 1140973575) (lf 1140973575)) (node (lf 12175328513094792527882) (lf 9395650572) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15906726061) (lf 3359067)) (node (node (lf 10478164998020239958028) (lf 1135009369000935482) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1080987069898670224) (lf 14093533240) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13724936101522781798484) (lf 123158389325852)) (node (node (lf 15637749927) (lf 1135030259721961556) (lf 15637749927) (lf 15637749927)) (node (lf 53332555817045) (lf 115456506216504) (lf 53332555817045) (lf 53332555817045)) (lf 1056879) (lf 783705505637187600)) (node (node (lf 137451705688218) (lf 111057050353724) (lf 137451705688218) (lf 137451705688218)) (lf 1941733) (lf 3490077) (lf 14630469660))))))
set_option maxRecDepth 524288 in
private def p20930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd061d6834083c308940f041e5844a0792139c24904e509be124826e84e309241384311849a0c4219ec3ad06790cfe1d6833e846b088411a43c987520f225e8c4a717a10dee1d5837a86ef0eac1bb437587560dd21bcc3ab06f10f1e1d483c6878b0ea41e243cb87520f2a13bc24904ed31061ff8c408cc708943314c7989521372308c6d10c2118a6368862898ef12a426b4c75826a02da639c4fd04ae31c630b86c698df00bc636816a890311d424083e684ef00dc20d827698db024c047801884af08fc12b4c6b844a144406381e498d30e842df83b898cf08146314c65841e318e1c68c3c98c30f540a64c5f8256081462ec0e501f1316e0768087024931661fb844098af04b434e80f90c0319143004c3d826630f262ac0e90a8a0c0c1b24c538a9a07f2608cc1101ed0ef61d083bc98a310442204c4f894a128c1f34c4d844a031c0f04c4b8d2a1b3e36886ce98930e84096838d0771311e200814c988b163c2cb8570911322243fb87eb04061f5a621c5c3091215ca61ec3a10b7e0ee46058230911330f444a8205111131060dd814c83ff088c0ff4419883210542d44c3f831e07f20e9c14503a530f6104820f11e530ee2a681fe97f7170c5fd430f849a0c3a357c405004610ac347c0430d5e17ae34785ea975704d406f4ba98492103c1394ba7974e2ea41628baa987310440b44237844204dc11b4c3781020702100c223040130d6111854d040130ce23080650341073611381cc94fb29f454181a9152530c61f7842a97ef0724256c4b1095a0f9a1a9c32d06a5094e11f825297a70fbc12b4a7783ca05ba538ca5301362a02537c5af0ac9193e121844f17ee18760a18053031909661f982588c2f1a3c32746158222046406f460d94e229dc18f8a6e8beb106c5e945e1869e0ee2283c2e9026216ec1d0849b043e02040f986910d2e1b9c35e86030c3a1b942fa86bb185e070405180a50982130c0c384070042013c00d844d07d6063430b86150d1e1b2c2f086a30c1a00441e98157017e141c087858b01c214fc100413f8ba604fc11c4c2f8936087c04081be985b171c11c4c2b893611bc2604c298b6608ba613c3a10b760ba41dd4c25827608e2611c23f07e609525ffc3f117fd188e60a85c10b5102e636a8622816702e408a80b2807f007412a803f0bd317a43244c2187f60532604c2191811307e00e8254983b0fec0da814c98371b9c30e4c198d2617ee36e85fa982f032406f4c158a92151c1f34c1388b212d211dc2210b9a08ea608c1090145303e24d84c285b70ebc04b82da981b0e840998c090776302e32086998d361a62604c13304652ff6111855517f7128c2d44bf98756088c2ab85a895cf0f4c573847297eb102401282648bd31b5c2f44bef8952136a29ec54d0b5114e629e858f0a712fb62e1857097d7194c3234be787b60f541394be387a62b9e35886d50d3d2b4e22584709547192c359c6cb0d65198e28d80cf03c9196e32d86d50c8d183e06b80d10249182e26684c70b51178e096810f0772180c37386908bbb0bc42ecc4a709b5175e08a8113039a167c0f3457b8952073226fc05900f50f361d483cc89b314bc29885a8852713642c884de8133112c23940078aaa07f2002c007000a175a000c09900020a4c2bd82b517d915ee00e8b21055e2caa149cbfb00360a4c1538a8a8527006c54940018102026401e808300020a4a16dc4b305b5072e11381ca8af30ebc25982de831715e42c6857a800300040c583eb053a0acc1548b4d168e2cdc5758afd0aba148c00484e70cc613ec2f186c6801300240018bfc8baf139c0e9418b87d60074004800316422cb45858ae715ee0a642af84e70a462f9c58f4155875e0b6a000c1550bae10040048003053a0aa400081a5036a2b540c58b368baf007459641558bba10041f8801d053a0aa400081a5036a2b4c5f58b370bae157c2258bf88003002400380030002053459b8b4915d62bf4225827f02fe197455b85d903ae182c0aa45e58bca183a2eec01d0012001c00180010bba2f8c0a68af716522c84573817f05322ac458f81d7089609fc60481548bbb119400e81a5036a2fac2ee8ad08317112c13f8bf503150a4e041809905262fea309cbef0c250a4e00d8aa305262a52604c60b0dae1972149c01b07d600240018a8b14fe2a04541829309ce148c2af8a8917cf13ec2258be6980f1b5432d46538bae194a602c6530daa1aa2601c6d50c25300632a865c95a7002400186130cb6062c5fe8ad28317001c001844d03152ffe2af84728ce7032409245df8bbe19ca355c0090002101413146258bb21aaa2eec01d000e00140018b2b089a062c30a85dd165a2b9c31281f509ce07525f1c01d17c52a8e00e801b1546096c54246558bb219525fec44b04fd2fee00e801b15092fe6358847297ef09fc5facbe50c2d2fce2398bf18cb62fbe36a86b097db0aa45a54beb96160aa45884be98b5e130a0e3c227038d2f9e363827f17cb178c3314be387f6100459446098daa182212dc24704b52f8631286cb0c292a8e1fd840115452f7e0538bdd8d2e2f6e35e85f4819b033400c4bd9819600625ebc0c5003108e6110823897ab02040524bd3806e05b25e8c3ab05e20a1416d4231843208c204fc06f013d2f3e3d587a7069a1e925e6cb1b09762c625e5c1ad035229f25e4c133045d) (ReplayFast.packedGroup 6 0x34ae02380189a5304e464bc5c5192d326e64d81be9a4f03940fbc54303ed333e1cd85c5092615da11dc13105ca333a09dc13b047529be1c780fa931f04ec11a496f819e0d124b5c541070a29ba3dcc79b12b60b9c49947a18f42263c3dc82e512dd1e863d082e905ce25aa3d0c7b505c61e82692c4b3012e0b72691c79b1a43256c17489568c6318c431d4cf799ee095264cc133193111164ab879b05ca24ca221c44307aa111268fccd51a3b2f740514d1b812605840e64d118966344268cc5410acd345e06783429a2b03241a14c1f8b62307a689cc6d0399344604b81cc831306246174d0f85b630cc63e428d851a03b41bc4d0b850a342a686c06f17f5342e2c6859106f2342608d81549a0f08e467fc58f0b2233fa682cca501f5340e0c881ca9a03046c1bc46a18c4a1a82302c2c9058e1014302828099ff05640e6811f03cd33f620d803704e933ee0c78c7d812e31f267cc0710bde194267bc42b19eb18943244cf380520062678c11b016d33be1078ce68d73152c35c4ced8bf603ea64ac133192933ae044801899d31a043494ce7846203ec672c5ff0c81333e04180a28dd7173c3754ca7994e063c11c8111022a333a612c5d1184930b609d8c2c99bb126c04086910d2e306c5ed86bb185e33740514ce38bde1ad2670c5130b51337e2a881fe831b12840c64cdd835613025f2c591039918165f2860480e7007c0394cdb88be068a1cbc54b072e15da66cc08109362fea66bc2130b6608c2659c12919aa08346594cd5871e16c41324cd38b8e08da653c18f0b1a1644100811b194d303e34b86bb17b61a4460d80810936303c35e8177014933460c38c2e999f329c666c5990401332e2e783ca9993115c0ce4673875a19ca663c5b3198533162e884dc998708c42b38cc18d8a18ea65fc357182d322e64584c0997701bc65d4c8f8b8a0e6c6474cbd97ba0ef265dc0810312028c6178c1b0be132e609c83c88c5f0e3c3174cb78aae0dea317c12d05d201bc613862f0d2e04245ed80a2890b12141f34cb589160a4a659c0e5071e315a658c135016132be1748c94995b031c0f24cab810232a61188c9b0145329e0c781ca994b180437145fd81f617f40514ca3805605aa60fcc1f04c93286208816a992f0e6c1e546dd81ce0e242a083668d730a141bc462f825a325a0fcc5430dba126c0c486b9183618bc0fc818c8aff0a14262c0ef0aae0de225fc4c50afe12fa64fc12b193b16f41184c9b8bee19020d9c2310366186e30d863e993316fc1184c97984e306407d4c958b7e08c4649cc0b04c9324635d84c28d83190c3604c8f827a0be41e54c8d96020c9457b4c8b99020ef20fcc10903f13226014804c990f039c2a08c8586060d92641c26519031a6435f4c7f8952072a63ec4b30395316e25081c098ab103c22045f98bf2130a2fecbdb0bf930fe1fd8c50986f177c3264c2b8a820d92614c11f01bd307e2b386c50d2500a6013802902492f7e1748bdf184d303608786a497f7028c26085f98bf21b025fbc3f518e52f4e25384d49793020c05246ed8b620e3c1dc46eb89162fba374c4a903911b9e2b283f10acd141e11185068bc70e842f146e5844e2fda01fc23f007d17862db85e08dbb16bc61546db8432303204fc129013d1b5e1d58c5a8dab0e8c62a46d1803a2f4a365c54917f5193e029864e8d7b087c61b469b844e30fa342c2191851096611f82588baf08fc60f4233822e175a0dfc2190465063610f81be8287050c0c6428384860a0a1ddc12f17a909961d083ba84bf090412f41dd848209920abc21d03b905060a081568383087c0e0427f848609fa0efc21d03bd07560a281d48c8b08645e4422f843208ba116c219045908ae10c822a84ab08fc12a4251847e0942183c245060d0986120826084c7090413142678482099a182c24506090c26122830886cf0e8c1b342c7874e0b1a301c6450c05190e32286428c67191431946218c8a18822fcc6450bf1043e34d810e8bff1a6c2ff46678d36199a31bc69b0d0917de34d85f68c6b18dc31a45ef8c6e17ba2f6c6370bd9189e31b86268d771af435d461b8d7a186a33ac6d10ce919e636886788d8b1b7436d46818dba1a02318c6dd0c61186636e86188d471b9c35145db8dce176a33fc6e70cfd19de37386768ccb1b9c332462f8dce18ba35bc6b70d891a3635b868c8d171b2c345466d8d9619b232fc6cb0cbd19f636b867c8cd71b5c335469f8daa1a7a2eac6d50ba919be36a866e8b171bb42c546a78dd2162a352c6eb0b151a8e372858a87a71a8c1e946a18d420f4a34fc69f07a5181e35383d28c0b1a941e9410f8c0a043a301c607021d176e301810e8023176c00845d58baa00420fbc21b03ed07e610d81f886cb0e8c1b2432f874a0cba199c3a506650cc61d2833085930e9c164427d848609f2140c243050109ee121827a87730e841dc43b587420ed21dbc3a1076d31a60998c6898a7088c6294c3b844630ea613c131184d30262df8c088c3b113c30e4be7805a2f9a5fac24117e915ee113857a98f70fe412d40078446001a0e4c2270391073e11381ce85bf0ebc16f437387560dca148c24b05210b661d782d885af0ebc16b42dd875e0b720f1c22503c5079e11281e683fb088c0fe41fb844607ea189c24d06250c36126830c84eb092413a4345875a0d121a1c3ad0685)) (q (ReplayFast.packedGroup 6 0x34be1268d2f0ead306608981e494df0e3c60c8a6e9c6b16642c88573056e15d2719c40b087d38c617b8d289c5f0bdc1e646d382620b941de46858256084c34286d31c2d38b615b82929c570f7c1f084b49c5307940f180cb02d5389e075819e9c4b0e3c3e64e23890e15c2710ce19030909160a282449c3f114424a4e1d8db2159270dc3a5190e1504340c6810d4d10f6205843c9c33102c21d44ab895e12aa70bc5ad09ea14aa70ac89b11460d2c44c4d07849a092419e42339a0e056411940e98a8a03a41b24e13819a0d0a708c2070a86383e27a85649c13120c7044e0d87320de2705c05d033d382617d8292994b15040738565194a03e2703c2130fa538162db83bc9c07120c700c2f7052537fe061833298af315c132477585d20b8c3ba4c1998320ee26fec395078937b62cf85910a69324e1c782131bd919162df8c930c8937ee2dd83bc8ab7156c35142678812099a6fcc0ef0621033e06781e69a330d5429d4d058256084c34241018d0218ea07fc0e71a0a346207ec0fd020203fa6fbc2730126071a6fac03302d9248602b807a8bd300dc0b540458bd2011248cc91905ca24826f9c6d30a5937c601a833904e937be1ab8d149bdb31a460586449bd7101c67b4de9873203c26d0cda10779379600e8de49bcf00b45d448ab85ca22aa6f2c0411bc717a42eb4de189ce2fda6efc01f1bbb35fc12a4ddb859e370a2f2c5e504a9376642b82150f85181e2cc85910ae50916122860699ef0fbc67b43e587ca00624dfc3ed137d33a61bf8ce89baf007c12a4a6f825a29ba0fcc20b03f132ae0978caa9bab0c946e64dbb825a36ea29ec2230a79374e00f825681330fcc04c462f842a18ba657c131195d321e1c38c868bc30e842f04dbf819636fa6e8c20f193d349e1068d26999f15346674cd78256335a66ac12d19a91ae61cc86b8997f04e465f46d1847e1b42322c5bf0c8936e61778db89b9f0fbc2eb4dcd87ea095a6e5c28901220b6268bc51b1a2d3726205840d0b51371e0c18c209b8b00d41384dc3882609ca6e0c031024936fe0ae81e69b7b092420d8c149b770e0c1dc46718d1619c24c3c3a1074a261a255c4ab07cd36e61ca82851a17342c1e58111022a0de42cc815499df04b42df8cee8db716fc36d42c981060b9c24c82c89b6f01640d04db58b8214ca36bc1350dae34aa6d9c5cd046d36c609e82fd016933a61a486d519d20eda4b1c12d01f11b3634e8643181119de33b86cc8f53258c4bd82e50f5136be0be804c99eb01640cf4c318ca62fd25efc13117bd181e05d84eb0c0d25de1c4838f12ed17be67a8c3080e319442f7807084c70b141314dad8ab20e726d5c457034136a609985bf037e302c6344da7900a0e0c4ab4cbd85ca020c0988cbd014936961fe825a9b47115c24a4263804a10241314da1989614b26cfc4e709fd367632d82589b370f84189497987520eac40a8979070625fa6ccc06508c20a426cbc01300f50636042818c9b2b121c17f4d939b1609926c8c48709ad19f633e86489b1f16f424c812f05ce32440df4d8d8b760ba46138d8b9902130a648cc910c7d330666085649b1319442f68d649b0f0eb41d5830c9b0b00b4138480f8702203a6c1c55701de0802661c5b30a82330a503c44b07e6281a6c0c5c90a7514f62e1853c9aff33d42144d7d8b3e13526bcc0511af135ee202802304c535e6225827e8d5710143554d77880a10aa6bac5970b1e15ca4b7c51b12dd2fce028844b17e609fa6b6c19501d607ea6b5c369062108be2dc822f0da614aa6aeccd70bb618e2673c12b19cd003e00781d49a7f113423946d38c861b4a303c1d50c4e181a639c5b90a561b4c32181be980316e40df45e58bca1942523c1b51a95284e2918888940f095c551847093a7147463948cb841a232a27ec31f09f926fe29184fc8d57008c1628262801326fc69f8a131aee284c004801d148e26fa004cd791aea11946b589bf1aba169c0918595022e35b400482a1053a0a641e58a0705ba135405b878e801326fc6ae89d713a635d4509800913b60aa44e74009858a002460086aa9af334fc4df4d75942635d44df8d3f1aef265c00d89a89aeb26fc6b9801d148d35ce4e782b513e1284e5098d719a9a273a6b7cc0104fd284e4df8d3f142535b66b589ec942735ac509899713da05e44e54a13932e26fc1278d6b142635742eb86510bda010c01189d29ad708944df822702fe30e26b4c179003a19442f68042948f34fc4cb4a139ad2284c1fa8a469ad30fbc4e74d3f82fa34fa472c1e911c9359e27386b709f9359601180429ac701640d14071809e01c26b0c46100ca068a350c6a10855357e227827e8cb3177c32c4d5d844a089c6adc41b006e05ba6accce501f1355e202825e9aab0cd46a9c02d04e93546310858a9a9f137415784d69a97088c1138d4a9a9b100412d4d4b80b2066a0eec405004607726a4c4051861351e19a830e9a8b0cd420782749a8713ac05d83069a83139c27e4d3f844a089c01581669a7b16f4654c12f19511e3e69e878f125e0b9c3cb478f85d20b8c3c74d3d8f3224c417289549a77174411b4d398b9210e426b45678a86159a681c01918da340a69bc5cf027a0bf41e54d3582320dea699c58f0b3e135a698c1370469094e010801d008617a41294d2f81de155c1bb4d2d8b9614da675c08719d5) (q (ReplayFast.packedGroup 6 0xc9429082510cfa0d42793c3d907d20e9c1d08f2704a219243358f2c8cdb0fa41d383a30742195c329866d0cbe191c17582550976000c13e8f229e4f0f641d383a11e4e3cb617584bb147229046a38a209e4f0f641f483a7074619a43358c070c920954001827d1e4e0a845128d4714353cae1ec83e9074e0e841ff89bd09760bac334866b0ca619246ab8251064a0c7c7944f1d874e0e8c78e4f29936a26bc6a389b693df0fec4f74f27864a0c9c51f8a331ad6289a792c3a307423c9261bc31f04ae30dc1824f23948a26f41508a2a860b0e8c1d284e506093bde1d383a105da3bdc128467187460e94272831d1e4619c41824f2387460e842ae831d072509661d183a5063e139479182589e4b15741c94f23986e0c1233dc66f0cf53c8602a805b02a93c7e1d383a3089609ea6abc3a7074a355a78ec05104f93c6e60386889e3312ec1754f1787420e9c4974f1580460982789c4eb03a53c461b68311061a144c68a4047808e2eaa787c44b050135a60108d689e1b0d647724f0b871e084c6574f098b760992322c1330c8936be0158dae890b089428885a888f311e42424f01806e3c02783c139078d3c16219842d07cd3c0e2e784a70796045416e4f01883609ca77fc51706853bee254857b1df6072277ec013011e05b42bd44ed89de13b42d44efb811e068277cc41102d93bde336864a9deb0bdc26e4ef38252085403780fa9de304bc777c211046134360948d0c9ddb17245f74eeb825e080c1184c5b810a316a731c3f708752df619180fc96ef143428583e68ba711f473144818b92120428585348983126417384c084732df45c2831f16ed04f609e85d304713ba617a84a70b9e1372773c5bb02620ba41de4ee58a1e0d0a771cb5d16c60c845964ee1911607bc4514edf88aa0a42709c26f1c26105c2d44edd9b9210ea76dcb03160e15745844ed999fa07342598e129daf172c1ad83c89dab0bbc6924ed3803231b401581cc9da304bc1184ecf870a0c0c5e24d51874e087c2508d510381326e64d80a29d9b0bbc16d4ecb9d820b5a384c70900313b261ef8e429d8f24a449f8791127a242442d84271b1d3b161ea83dd09293b0e0268027005a0b7269ec2e71a793b0613a803102a93afe016804c9be737cc0df4ebd8926062a75dc129042a01bc07f4eb98b32163426b4eb78b32163426d4eb5886610b460a4435885e10d460a4eb382720d6c2e583cc9d63172426e4eaf881e10fa3e0c2070f813ab642387c5040a213a72dc7c310ae0834422481f840e207a480c9011cb53a764ac890f042620026ebc3f31bad06560ca8e9c9d5714540f24dd5803a3752754c5151959033e28d80ce8bd3106c2f44ea38b32164474485729d0b3a8c74289570692252274bce971d4f3a9c0f681ef11a13a9e47081e912253a262638e8880e3007c03882549d4b39d4292852716cd3a16751834f1d093a8e49d893f069a24da308c6110c79370e0168dc29d430e0c4864e9f87261a2e345864a986330c43234e9d81d608026f0c01f1bc120f60f5883c882b10540b44e9b831e0802641c5bb1906130274cc837040a1efa74bc84f10ca07ac41d4e9594a62c140bb8aac993b102c1fd843e958730f44304a6791161b6c44f48ef94ce2b0c0bb8b70896b104c16784b48fa71f4c477485387fe0532360c6c1193920fe429883f03d621c273cc133025a1fb2360c6c11cf1357e0298d5e91271f544494883911e1f441028882940f00745034e93856615c2748c41502d53a3e00e8bf69d1b139427f4e8b884e255a744c40b1d0f0fdc21f4e85869625126c9c35d01920d125c0c5bb1b252b164328861069a2172534cac5170205dc5344e4190ca216c1a788608387070c7204e838b22167c29b4c1385a6304a6f2cbd701bd01162eb801d00892ace6f2802300422aca477c8ef0fe53a0644387ed111608244744bcb959e06ac58d4add834e2f2c56e4c918b7a324464f48ef91de08244484e7f92b607ac46f4887910e083c102887e910f1f3410187e08fab221c3ea82030fd139f62de81be9cf72a442918a949cf316f42604a1396222d345a48a1315f939de64084be9ceb2c045ac852316b9322e2dd8c8a9ce704cc442c5bf077a302c64c47e78bfe03d23e9c8850fce080c3e94e718b7a12f4737c6c11939221e1078205110d221610782051109389e6298e27187539b6281832e9203240410382130fcd24064808205103924162a080e707120d923f5c905040e084c3f54905904208144824e5f827216442cf83571cbd39ae17082929cd30b944834e6787360bdc1604025804a05023adc20704261d6a732c1330779398e24783e69cc312243034da18b6e140c1a68da09cab031c72a4e3b8b32167c71d81fe84cf00941334e5f9bde0b3c1e64e49898e392272ec2fb0579396e3f988ef041a248a72cc2070fc1395e04682d88113022401c4e55806605ba729cdbf0031384e209826e924b24943fa820d11e1341e6838e129ca316e42de895a9c9f242c489834b121123061a688c0816701e40594e4d837a07fc0d14e4b869a242a724c3f71c3137961f98de48b4b124c2b9416f8b4e16642d2859102dd391e2d385a51c8b015c02a81249c8700c41394e4188b6067a0b7c41902dd38fe1708d2899e304446784e3d987638ee08c81e49c73046c1004e37802609ca087c0e7021d) (ReplayFast.packedGroup 6 0x155e0db885288030ad426d43e999f2175a1cfc31f1ba631c4746433d989e137219dc40f04dd0bae1cc896881db03b400c42d583d61a12169c0ef0aae07fa14dc6e3051f190c118410582720f32001c2e105360bac0018dfd05d6000c1ca8f3305c20a6c1758003051e16344fb83a7078e04441bc810512510a3e0018db905d50416082832506460c64508836914150416507831f064e28cc1b48a3e811b170429b4003874e0e8449782eb0536000c1f489f70b120e7c082858107420b84169824d133e0c2c49d84ab05aa0cec134854f07ce0a3c16d81551186046c091808d0b521e5c19e89550d72256427a89570b9a243c74e8e711da2119431c84631836334219ec39f07421b2c2e4895909ea255a16ac4ab05ae0b74147811f1dfe0f9a169c2eb050a0e941d082d305d60a6c4fb82e113420b541bd811b02aa167c2c8897509ea14dc4c342d585c20bac1d283a105a61d4400183e913ee16642a782d7081e10044ba42d385d60a6c170833d05aa167c2cc82d31a6a0d0216ac2e105d60b5408f855285ab0b8414d833d05d60d042cb82d50aa70a140aa42d582360b541bd433d867e0cf408f859f05b90bae334829b13ee0e8c17082eb078a172c2a942eb85d619a414d83a3074a250c2878d2c85d719a41cd89f707460baa2a9c5c505d50a6e2a983a307420a6c4a64401946e0c7c200492b85ae0b642cf866b823e0d1214dc9830aa60a6c1f483a5074224ac4c2824d136a25143358988928b260c14d82e1128a0e644ce49458aa626141d283a1066a25124dac3a507420b840aa82d702360cd435c8988930b260c14d855312560b844c283a1073225624d0c2e1130a0e941d08399131124ae2a983a5074225144fb892b09ea154c1d0835912ad267e1d283a11289267616b82d90b3234024c2c37306ea16646844983874e0e842a9892e92e703bc65b493787320dca495c553074224ea335c30b0955154e2a982e11d65154e1ab89f70aa60e541d183a513060e6c4b984f51309154e1ab8f2b05360b846858357186d153e2a7855307cd0d56253815485370e941d38937050a24ac49b8285074e0a6c3358355126519ae1d383a1126e0a14497429b926e0a1414d800307d227dc1d3899d0cd624a24cec937050a3c5c49b828505360e9c49482e1073e0fa428e899d13ee0e9c27a8934933b325c2e2854b022e388c76e49379e560d5c334492d811a0b72335ca43064e100612d8a1485370e8c1d2829b12860e9c1d283a1072a0a144b3429b853627dc1d18401053619a61d183a1129910061aa839b05d724e44a984f512a10a6e4fb829b06d20e9c1d0829f072a0e64142896112da0c7c51c855f14010a6e4fb83a707420a6c14f839507320a1450b896d0abe27f213ec40d0a260f9a001cf3313ee000c4e884bb07da3c642008f2d0cd219ac32986491aae094461185d7063e007c4f7899f0496016c13e8a1d05d6268213ec5d704fa016c1258251064e175c15089a305d700b400c427d81b62672001c9f707da3ccc0018a171e5a29041758327063e291451c892d066a28846ab865304fa191c5158255003e3c8a496c3a507420c341ca894485d70fb450b8f2d14820e941d082e104a2191c329866f1aae0c145108a39066a3cac797839512e9000e799800313c6274415182b713b20e9c1d089f707da24dc12886490cd60bac25b864d0d1a191c60383e907460b84798827b0506111c4968495138e15641c9493787da0b84193831f145228d4798827d1aae287c6a383df07c2355449689a3138e175c176c65b050509f61d383a31e4d000e4f18f3313ee0fb41d383a305c20bb415d893713a226d44ea8d570cae194c32f864704aa000c00f827d136126d64fb83ed063e26d41a383a70742097419a89df096e0bac335864904aa175c00f89ee93bf27dc1f6831f136a0fa44ec8f311e363ca41f0830d073212524dac9b51e36289249bcf3313a20bb44f189f707da094432386530cde355c18289d513560e9478d8937144927564d78f1b14350bb64f18f3313ee0fb41768f3504a2191c3298d5713aa27dc4d583ed1dee026c4cc83ed04a2191c33783051b6e277a79acf3313a136de1d183a5066a3614142897285db0a7c4e883ed064e26e400f82550c9219ac06d82ec99eb0c9c51f49e393c63ccc4fb83ed1e5a2742513cf1b144d0bb64dc89a3074e0e841764937866a24da496c3a7074636dc67a84c505b624b2799c3e904b50bb604d82ec9e4709e47914f3183760fb44d58f1b803e3c7432d825493df26d479489af132a0f7c4f7499f933e036c5134283874e0e8c029844f050527be6aa89b68cdb3c7c78d8f2488030e9c1d08f1f05d619ac32e43e9880227444fb83e913de19b41ff8f33064e3cb412886471e6219bc1824f3387b20fa45228f191e5a19a43358a3f0ca619246ab8251143e0c7c6a38a349e630b8432386490ca619ac6ab8f191472288452083351e563cbe15c8285186d3c661d383a11e313cae1d183a5128530de1d383a5125519b64f789f707b20fa41d383a10cda007c7968c3704aa191c3248653180e19ac6ab8f1d05d612ec1ff8a39144228ac5208369066a0c4a336c9f707d219b418f83050bbe1934128466d93ee27bc79582b70cd93c9e32b86530cbe191c13e800304a919b64fb89ef1e560df41f4866d1aae3c9c796c3a50742)))) (q (q (ReplayFast.packedGroup 6 0x1806124824d17760c6c5de44f392561c9a1b0c49f05c21cdc12382490496093427986010d020d8427a87011a5e0e1c5d78ba506060b143a9892b0e890d86123824d176e2ec41b086fd072234ba340c0fb0e6e091c38f871909ea0e145db460181f61cdc1238249049609344b9899d0e3e1c5c27a8ba689e71cdc123824d09e60f4c5d844f385c203ec1238249049609342798ba7076a0e744b987170e361d5469a85e38de20ba438e43b581f60ed2279c0fb0e6e092c12684f50e3e25cc3ab839d06060cfc3a9449f84962d0424ec73707a713d439e43b5867e0bf639583031a010a3e1af8d00847b16dc1da413d8a0a07ac295410d848e093455040fb8df21a0439e80fb07221ca207dc75901f604b409581290e961c9409e86f481f704343a087590e7e1c4439b85ad01f61c2c67c85e30932127424f828f0eb21d3467c86ef041a1cdc2d6854301ca180c11e869d0dc60ee42b286e719a21d2c27983d305fa1acc37a861d08e10a3e106828e8bc716b42a1821b0e9d03ee106854301ca086c3018247049612842c586a50d4e180434c86c501f60ee466880691aaa1d2c23282bf077e0af2086c7590e221cdc2d6854301ca086c5e387551a6a1c2c37a874d0252020424d85e3021a1d3e2c5860116fd178e3018249049609342f1874b05de36e449582d70e9e125c60647598a861cdc2d6820d09ea159437085ff18be33e2340c9370e521d64552872d154e1cdc37c82f7070e0cfc2a283a304361cd439585b50932140c34086d4954f1c9c55282ef0eb12a966ac87588e231cdc124824d0e212a865508aa715493566123824b07360aec6ac82b88eb31cbc39486f90eb2180c6334d8d860637fa388c5030a0a1c426c5c1eb181130166028d76954f0c7c5534d7f87222c5a6acc017191e3176249807a8cd70924125824d0b2e166433546cd8d9a3992605c6f305ca0ba43938d350e692f862db8dba8ea304c43a846d38b623bc460586d28e8712643a1474f874a0e8c3a747558492092c3aa4b7f841a317256ec9730e3d19ee6aa8603868e18c45f083470c0619ec6bf872e8cf719ec39541038932040a33dcd590e6d0d4e56e8325062e2dfa0eac4eb03a90c1e1a9832d017613ac33d830697c3362c39546038c061cbc5f08d8b86921ca26c2c5bd0985180e5f083a507360e5439e87290df21cb4643834b01ce1a1c39b8c6b1d661c3c17c82ef043a030c37987270252020c3014b9997320c5c5c94d5986961ca25f0cbe10e5516962a685c10b49349e6ac8ed097c30d1c31840f98256039c07c46c98a8216cc2b246318492093467046278c62349a30ec06f19cd13f61fa84e70d52189c36484fc83ab02ec0fa81d517c21872607cdb30e49141e28382e9181d29be2d88a6e933f078c0f08597133d35fe2e58cb89aab2d741268b4f048e2c9418f87289a7b0fcc2eb4d3788e22a8c2eb40439bc6010a204c5970b1a14da012c409004919ae33582de9a6b0bc4685c24904961d22684c13105d2320a19fc0c9067d1d561798e5685fb12a417e46ff8dfe1d543804743884e36323a0c249049a0e841d283a70e861d041ab8ce0867f09241268357067d3406125824d0e2a25cc396475999a61c923aac7550eb133e669887248eab0e0c3ab46ff8dfe0e241c787548dff1bfc1c086fc8df71bec1c8838f0e951bee37d838b0dfd17562ea85e700853386064833e99bb04e476b4cd1841a159a49bc24b049a152c49b4bc789660924125809705bd2f06123824d17672f045d9831f178d1d2625382d68af3025c2bc439f87ea0e7a388c71112de1d22215c3d507be10b42154cbb8a82321c2d684f50cfe387265bc4ef0625327e1788f0098af0bc41494c378ade15b42d44c23882e146c6a94c1f825a0e0c62b4bf186b6172c29d4b7b871e04b460f4b7585e63612492c4170a1e354a481c4a71b85114e22884530b5122c6248847f07cd22ae25683e708ae072a40fc58d09e11fa6492881f0fd2084c481481f840a207a3bdc77b115622c256ecb7506322dea522c251080e35fa51fc457147d290e0be814c9483007c3b4c3ef080e37723b3c76903d61d9a0a1c58f0b3e1372007c1f5001e050a51fcdab033a01740e641b988ae06e424a4a39969a2d141928b20868303242878359068128de0988e049467170c63b4a2b818e37d2006c4e70019288656e8a7c8bdf17bc6e74a1d832e15541004a1b804205cc0214a0188662dda4f1c16d187200bc0e549df8ca635ea239c1590399043e041812b04320e9c73e8d8f0c82043c23944c18a22078a239c63f0d76190433385f70b7a04bc260849901060fac16380a3089601bc035847317e23c3a4eac205193d184e0d484730c26187207fc38901fd09ae253826b05b9271e1938dd2936b0eb467049a187be0f6422046c18b9e122c17b84da85fb022c6d885cf1a6e0bf415b84da82070b9c36040a7959a2b8c0fa8af48143028408180a6933f04640ff49898b66039c1c48ce6930f020c69e4985882a30e426e498385d239dc613497583de30224b4c49b128b16ec77382e91b151d462dd8ee705d23372365c12919751aa605d8f128d0b10c421b83e68cd30aec76f82c08c1313d446a45899a2e17a40674581844e173c25485a88857313c26b41d38596379a0a0c1e902a22ab2006c40703ae05d421586a90c1202e40a0800d03a5) (ReplayFast.packedGroup 6 0x369c4a84961865a2fd21f4c09b07d123961a6894a87a30f445ff46df8dbe201a442c1ef11c9203e4428960901335a46e743af8b26166c1be8809075e15c2404c809101e25e2404c3a907560ed4404837f070a2072404c3ab07520ed440c838b102d0ebe1d483ab12ee0ebc404897b076a0e34243898a92f70eac3ff480986fe0e141c3881d090e206a1d7c97707520eac1d78387071a25321d7c97712f60ea41d782e310010ebe1d483ab075e202c1bf880892f726246c3897a93130c7418d8a31054e28624bdca3d145a0c9c1538a0c92ef0df42cd8593101e15d44bc480f87520eac4bb880f102125de1d483ab12ed25ce041849908de2fea4b7c3a9075a3a1249bc013009924ae17b8eb28dc30d3c62446df9cb21fb21b0c6e10c6e1b7c33c8360916311dc24183e6915711ec246871a910b0b94173897a8d87170c2448e6109b5003e27383f10abe113427f86c3180602e4007475983ba05e4602475780de347a3aac50f0a6d1d4e09880a28e7b0e2439e474f8bf63bca3a6c3f7092900d601a8dc08e970e2475d474580de32a23a1c06508c2067a3a0c20f1929174e2e98d748e7f37e461d473d81ce30ac0808d048e6f1044207803900311cd621983db0a9e03c2397c54b0ae51cb66f684d68e570d247394015802a22aa394c0151161174e00a85d2885700542154727802a344a392c01514011a1600a86848a9f00542a7427d802a09f2076c01501d90cf600a833c8e3f00547694435802a10d238ec0151d69120600a84808e3700545bb4479802a11e238cc0151bc91c5e00a8e528957005425546d7802a1b5a38ac0151a551c4e00a8d028e23005467544ad802a12b2387c01519e51c3600a8c6e8e17005462746e5802a1b92311c0150c451c2600a8c148e0f00545ec4701802a2f5a066c0150199006600a801887cf00541f346ff8b32137237ec12d14dd02d610980b487a70c8c1e946fb8936361237cc21313111bde2df8e6484d702541354473895211ca37ac54b1c1903161fa89c6808f031402346f3825e39f22c0c3a90b011bc617a8f028ddf000c4ee46e780062822371c00313651b360018a228d4f000c51746a5802a31b2340c389194919ee2d98e108cd7121c733465f8a1634b2126c5bb049918c609c83ca872f17141cb40118d660042301c65f1abd180668e82648bf3032478645e58b7612642fc823a8bc70e3c64a456b82660b8c6414103825e040a05ac3890d91015e02b80b48ad315ac2be8568804b0fd400e81d70bca0092284c33519f913ce5f58254893f256440083891299127667e8c2303c50f8e2d98cc104590f6e00a85510aaa3c121e9c32506322eba18ac32306420c545d843b5870e0e441c6898c868b04b409581290f150cfe00a8091012a0062126c13105d23362123c5c918ed00563948015048e093457b8aff063e2c2217ec5bf0d990ae62848d8c84970efc15f40fb85be0bfa00bc13907363b5a00ac24b05fa005400b80fb028e1c2207dc0fb02761c943018d5506b61cbc15c872885fb33e437980fb0cf60d6c397813118161ca412683410e56180c00a8017110a0bf4384833f0e7a170449b84930e5a33a438a854d0ae50cfe10986f885fb180c15ccc650df1092e07d8707181e03ec0f48c6b0e1d09262e08534847b301c6af41b98b3215d2086c21901ce3572021c01d008503ee08686f90c061cdc11e872f01f634045f0869d0c8606e4124824d1aaa0d74616896f0e4a362c387410d8df208f4301810d06ba3552086c1b90492093406483450b1e165c15c810d055615ca086c2fd047a005c124824b049a24ac3c7833f00f6005400b87290de61c24037810c867f18c415c837d05fa051c11e873709e61cbc37987350e861c1a17ec249049a03241a285970b1e06e4243857303710ae6124824d01920d142cb858f03720ae471182fc8573005c123824b0572317415d42fd8492093406483450b3e163c11e824b05fe19ac16f811b05fa03ec38a42fd847a0bfc5e381b9002e0f8c61a85770926067a11ec33f047a03ec17e8728847b06e407d8015002e0934647839b0e5234043798715199e01ec37c8709070e01bc55441b98e7a06e4394838504790a3e0ac8c4c837306e4397867b067e1ca439b84f5076a0efc14743b58e5203ec12682fd178908f607d8d008373092412681b912de0ec41ae867a8373180c39b81b90e521cf41c5823d0d2a1b3c07d83b507a61c321dac6030e6e06e4394873d071608f434a86cf076a0f4e2828e1703d633e21dac24d049625cc301873703721ca439e838b047a1a4c36283b50b6e1c4c2a0856519f2084c37b43b58e6e0f4c394436186060ccc0838c2a851f1ca40dc80fb0e6e093439e82fd09ea2efa0dcc72906c20ed40dc80fb051e0e721b0c49d0372127c17080fb0492092c1268bbb058a0d841ce89730e361c5c6858e570bc50d8639b873d0b5a092424e824d1776127c1628a3b05c203ec125833f1a021c9c37c872b05ae140c24b8e1a83730d8424f82e107b603ec39b82470492092c30082c50d0213d438f874505760ae468582d905ae06e408d8ccc8d031a04353824d0d4a2f12353c0fb0496093437f86fb15b91a961708361093e180416286810c060c6c5e084f38492092c12684f306b91a0607d824d067e127439e8d011d9e1caa300c249049a1804193831f1771)) (q (ReplayFast.packedGroup 6 0x24240a088d8907b173c08247358b92132c39a85a88ac721b441e8850816702cc03c8562909b00240b989968c8b1c1c4308645109d02ce0598a2b0ac631d40de8c7b1cba019438a48458b921c9429b48378f8a219c109884e8fb71fdc0f687da8f872abc0ba8b188f831f0c3e047cb908a20dc0f5884a8f87396c109820510991f063e587c10f85339667280fc9317262c43044ed92260d3c484437389da0dca67cc6df042633c610288fc88c71c2c2314151909e22ec0a888d0996b1c7467c4ca38676022217dc8c702a22382059c2fb016531d6245856294570bec51540cd819a0cd401c40b38166158a515ccb50ac522ce451888b03d621f22b1c2fb0ac6012c651408798ea05ac0434435886a16a228bc5170b5110ae2e4842a82d7053c004802b19e200ca045ca2b026a00cc045816a912322cc4484d43913e0bf44454d3989521052043c087003134d6019816a9a5f229444f8e251a2534ae09581be916b226444f834f11451f5e3eb8213116922ce70388b29a3f229410987cc845b16e41164d1d911639cc44f472b9116227c44d872b11311206240850d04911066004841887c713d41f14d13911636a444f4d0b914a222c3e686f91139341e2c6859909a9341647682090fe131665dd8c5880a72b3c5888aaf161a014c5874b7f962e127e24f83818702201c1c189528e0f219c430838f0f890dd60768374823304745bf40678232019c3834085810a3542681c38f0ff51efe3e487bf03d61f0a40cc37f103134062c78d7c84c707f40784053889e014c1628d6f04c52f2e4278e7310c1217642e885b06922182516c8fd12b228b448a48579d2e2c02421c84310ae07ac43a41a9959a2c1c0d48af494fb2a0458381ad15e928865108bcb14f91c7e030819f09521c7a679cefd03392b4654281a715a1066e0ce819b07ba38da105ccf3122a082c4744cf98b8615ca679c211040623f2675c3ef07d62caa674ccdd05563aca66cc45502a9334660181e4999b300c6564cc18b9e04e4717446388c60f9a652c061034131b61fb8c6c99471c4463a452d8b6a14b22aac5b70b5a2642100c2010aa2155245bc1eb116d1c5e28d8716991f103c77f49b5844616a44b7c96f136932262d18121068531762cb8c5c98df170c6c84c6d88a6125262ec4631805313e03a80189893123423d8c02986f13b41874c2d85120552396c5c90e5930ae08b812301611bfe2c686fe85ab00d413a40af8a0a0b52054c0af01520492612cc030b51308e017816c983f004c38f4c158952089c2e4871b0b5126d62a883e68a2f26d428b83e6981f173c77a47598a461d622aac55507cd302e3cf82e30f4d30166928d989807146428a83e697fb153c076837888bb11742d44ba3947e072254fc405153d2e7621a857691e31c245eb47f58fea08244784b7196e22ff45d1852517392ff62918527173d2fee2ca85a709ad2fde3318cfc8a6b1c6c29a4be580de1fb25b9c0d301b2049211bc235046e04545f24b7196e62dc42908b6e801b148c0064beb840215544b04be797ae165c1244be38a9a2f5a5f0cded1a712f661ff8da2953b170c30384d6847b08f454e4bd78b8215ca4b0c14912c12f1e2cb858d0a692ec65e08bb10fd92f06108820f100d2efe5df8211041e20525dfc91f042a1fc25decdd9041e08443e54bbb8e36188a5dcc405175d2ec610a8914975f0fbc6ee4a9f87de377a2f3c2f104dd08f62918a9e80830074020823d0bcd03761798be681ab037406a81248ac705341fd8e0886cb15742b18b1c86631a5434886790cfe0cbc1988583020e0d925d3c90f11ba07ac4ab47818f021e6c0f58784827704ec612844296ef2ddc3b943738a9e0dca5d2c58f0b3e136a5bbcb77112d2dfe2ce837896ef0b9444f4add8b46165429b44a380c6017c307440b8882102c26d4477894611da39ac013085a1cd2554c4c1088210340f14613889a184a553c76b05ca2162552c78105ca235a0bdc1e902a205ea550ce690f0929be3ce893505ca256251ec54f06f1090e225824307e213945f18ad287b7088c1ed85a8947711341224a319146226c1a6889e87030e3c1c087fe81d703ac00c4a2f894e38ca516c2031ce5184611280c702490246048808705fd022e09a808b024905ee0bd8611181124b64968ec284fb09f46834a23833203ac66681ca94330fdc7574a0d8b8a0e6c1e44a0987221682019c033005e04921f4c01d07d100361f6800c9317089c112898b0011280628783590a6d0ea60308124806b0ea401a44538752114a4f5c3a9186d13661d484d893cb0ea476e49dd87523912276c3a909d9271e1d48e1293670ea4644448587521212307c3a90c1d26761d48dc88a7b0ea429e470f87521c3a014c3a9005110661d484188c470ea4311460b8752182a4b7c3a917f916a61d485a8824b0ea409245a18b5a383a2c9c3a909da0c4a1d6c71b0a6d0eae2928bf687530eac2c983a9075a0d744f243af803e2fda1d5c96f068e0ebc4f583a90b420eac046839c931b0f7c1ec843e931723740a888c2807f026c01f459b81ce307a2c9c3af13d6166c2c983a90b420eac29a8d8709e20e742b9847b09261a14610498983de1faa4b0ccdf07cd11de23b84da8eb71e143ad879c8cb307b46b2432d865a258432c8d4288030aa4200497b882210fa148cd9b052125e61ee8ca292ef) (q (ReplayFast.packedGroup 6 0x82c445887f040e2292503cbb11035102e2e7840a932302043a248f397ca1e12231c50d08c521d6436855f14ca05cc56048339ac22bdc5848aff063e20ca438cb1d1636157458b486d955e05cc52a484b955a054457a427380f6365c7908272905f2a0456681a715e9160674a84b7105e1602419caf714a62c1c5038afa905f2bdc5568a41160920b657b8a53155a2c1c57c8c311a7916062c08a9a8f6b2a8448747b195460952033c1e303c2300c08f845500cd1da608f80668b03292c54c801d14f6101c54d8baf153110a65bc8b8714d62b1c00e87688833065400c435386a610a40a780091a663ae430a84191a7616041a9861516022d6452e81790f6116061a98eb91a6610a40a780090c2a1ed420cc5cf0272160420c47b586a634cc6c0829308523a1464f8d148f63213c3e2885b10c2318c4c8868f98763ab2214c3531a66360469d81e31d2e04542bd83531a66054e0f18e95096e20c441d8af714a62ab4582815317160074010868f08511d4e3a9823b010220ca215c70918850d4e660842a84730d4c11c442b80b210ac208884b105e132c41647af979e1ec43d7834b0f69212e1fd884a90bb12a45b5484b98a210ae63d842b10da2f84635851d022a15ec69d884507c20c3c425885d15722d745768b25169e13f60eb84fc90972b2c4258141064a0c5c5aa442b90da10ac2198be11a76185442283e1061e21c442e8b0090e301645658353143a23c43db8af490db34ec4368c4d1d2d21b658083fb088210342078d151d09212e52b8173156120be2158eed174a322a416c5c9081214dc242872502d2064c4f1482b89521c9a414c90f03de255a412cec106751ec61a783490f61208e2a7839c8fd726d43e4c59703f9022e3f588f280b330843e48539022a185404581390c2204fc02c845d1d2e2c123e4c08b05ee20f40454059949e01623dec76b00de1f1220cc4191a6901664298059022a185404581390c2204fc74b8a7c80b3310402c81150c2a022c09c8611027e3a5c0d441e79e02079a045cc210a721f24045882d1a62209441586150f7a20a41c686e10d261a742fd864318be208c66b8c3b105d1f263e4884b022a310465847c99a6230840458caf0f92121c4254857841e34123e4cd3101161f245d580c701922b1442b47c99a6230840458bbd16e22ef443887c90ede215443a806f071e339464c484b984214e442547e78c8204243f3484b9842022c30a8bd9109620b4610880c909734c45108069101a07ec438886d10aa1f24425838d01ca33ba5eccc571842022c5ec8d69101a20b26b4cd31195f2034438876f10da21543e48873071a083c657405980b2137a62bcd691842315a553caa710c135be25380b300f60bc47904d699842022c1498d331b0234ec17080b3104e2184432876b10b21f1442785b701061d12614c40f05bd2f862e48a0088c7165c285846297b304546588059975601643804115822a30a23b3c7670edd022e0458a4f984214e2477c40f05a9166e2dd859a81171854698808b195a198c2cb81ff02db3a047428b14811718544268c211a6223bc0a683d50116311c0b68d97101a3a9c5f08bd891df308430a8a4f189a22d474b88ef1762328661d8e8095972c0452e8173157129d616e8095194129a65388afc83cf033c1378dc5082e079a527ca6914ea2b2c5274a7582ea05cc53a4acb82f205cc5654d658f2e01bc40049e38822278a019c01301e200ca6aecc0303c533e65958b0b035a2a12645ce2918712e2e1f783f3171531765eb85970119073e08d81ce8e9711bc2d7874a977f101c2f74b8d8a1e36025c2c49b191525c625582d6903307f40cc801882a333e40a847bb8f821fa43dd842711e50ed61da838b103123ce4b888f3041a249a48fc91f071e1fc2476c3e117091f96489842712211ede3db87e5123e0834476499190ce084c3e2473d86061cf247fc9091282084c3fd47bb8f821fa421387ea8f6f1f94109820511fd1e8e3dd87a30f6e0b9c4b647a385c60ba43d148af864a0c645c647d1977e22bc44782130fa125c63f587f681ff16b407f48938a721fd6406886487970acc1e540539d02014a1bdc0ed06f51f562cf8c5c8f771eec4c882e512e112963ea87f511251076252841c9ab3168c2ca853a88bb209c45184271141116622c845c86d30da41864d558b8214d2612c22518492b860c98ae09aa30f741eb843e997732ec0de4d27871a0e2c4034d1b805a376a299c5970b1a14ca65dcd6105a63662646cb15035a2a325e1c31b178531d62a88df903f505060a0885a96af084c47448159dc62054592832716ad2f866468b0897b32a045848af71bc22b8a40ac32506462c9a3f2c7e5102a081c3f84b8587b2125240dcd1f111520367528e75160a14845844765901a1d94172881a970712ac16e40f381e62c0a5b5cd1b0e2501c657b8a81160a2b341f7807095c3058c1f343db8b920f6a515c43917c11d16107874486c30e141b045e585c61792086c12b021904f62dc813c909b21344e545518aa207f2511c1b509bd15562da85548ddb04b43764997836e2f62047c08f14451b862db86e08dd70bdc3754419829e1062469c1291a4d043e173810e821b0e8c086456b893215aa30ec20f0c3922561c38cba910b1f5c44a400f97062e145b78b6b001e2b82428c88511a607b448e4141917e) (ReplayFast.packedGroup 6 0x3a42372c30f061a0f7c51e4277866a09da0e3cc7d1e021b9476481c68dd32c6452a8b0b177e2aba36fc5b117951b0e35281ca84a72abc52a8253161519ae35281c6862b1b7c18a8b5703e6083436f462392222574109880285c70b8c17487868c1b17a40b38415005e0b7a2d8c76b10c60ba4430455585ce245a027c3f5009d12d62aa85b10b76264a229c453096a16a20dcc59103711826171875e8bb320141a587fc8b271b6c27644818f121eb4109876086430c8424045818e1215d22b5c79d12ba0b9c49a404f809e0fa22b1c9410ff60e2449c431784020c5a18accf11229080618a8563064e08022b1c31517862ed2190c56306420c8c5c94563973e0c9c5c743d392362044109897e862f2ecc1e98bb7062e2f12240cb9b17420c945c840fb852e03ea238c3131c56164a214c7650ec60b9c40543b58b2e167c2d1851686a724744be89810ad62592100c31d1759054e3e48cac82831ec4238405386a6014c6d9814102a6120429c835b068e080405983b505e2061421443b580a605046f68eb08717206c395420184020d4e2458152840305c4429815380a61cb40a0c1410916158a0a0c05308720d4c2168563086610ac0a0820082a302cc3e3876d10d621bc65988488283014c21c83530a5e0d6c1ac8d3b086610b40a0884d02a2132c1ed84d90a9e32dc311839d10da24040a987b682a3054402985630b9217645f78cbb057905460298cb502a2014c21c835304030d6c1a38d3b0c110546029843906a614bc1ad83591a7610cc21681410b92213460e847510da054426583db0b5224043db854f196e0e740a9c3b50c1a05cc55d4151816605044368053086610e41a9842d0b9211d4374835b068e34ec2608eb70bb207f448087b70dbe054455b8abf0f6a21d463388fc8283054c2458141030a014c0a0853906b634ec0a98e9500b22184427834710b636a41c5848710cd05060a9848b02a634ec2638053086610b421c85c9098201644e583590a5e136422989b50a9e3bec65b8b0915ee2bfc18f814082a708040c28153040308040298439085a10cc1a9852f0ac634ec215882b0cd60f6c2c0884d0f8227e2335c4cb0d851606029843904020d4c1ac8563105606f40d2852f0b9212dc1ed8c371065158e029843908660532100c201030a08040a9c0530b92054a100cd3b00a610e4219842d11e20d4c1ad83470c12014c21c8353085a0d64260843311e2307437480d301b2172442689dd0032177413780390236080442544f790a2158a23bc35d0c29066e49981eb11ad004e0098daa80a734ec27b84770336014c33581850b01191640082e50ff1160624383531d2e033c1ae44f780a6061423b80530b86121c0a9cd3318ee054a23bc053030a34ec23b848b052634cc17082f703c63a5c74a88370c8911de02981851a76066c27b85cf05ee380c23b85810da7357474b44f780a613dc029818510a513de0c28059068e34ec05982931a660bc40f184291d2e3a52269c4d31121137e3ee81eb1009134e2698923042a1fca269c211041e2072217c1310ead082e4798c951ac906a63de88268337066c245819b00a606141578059016601ec06c80d31c8e28742ca84dc8337014c0d4819b0b86134a0cdc053030a0d4c69d834700d202cc51186e905263ae469982e103c60bdc178819b03fa1f6c217419b80a60a4c0c282f7033612dc74a820a89a7398426b442f90861efc3b3883f0ea62f7437641a980a602cc490807b00aa06140d480588853213c43388610ed6209c369885884171c1c21441a997f62dca0cdc053055a38b2029c0530336051c26789a106a6134c0d48c4303161cbc2cb83bf06220fec62a8d928353014c0cd84cb0d82014c2678d3b0336051c1a98347189a082c20781a906ba0cac41d87db105906a602984cf0336051c2658353081e10344d082d3062206a2105c19b028e0fec22041a98d82364a0cdc19b035234ec62688b28337082c029882b035234ec26784d319f20fec27b8171085e11d40cd8bb1161a2b9452a8aaf004a2c720cdc4d3099e11d4510819b197e0bd4137419b8e860afc1ce82f105a6066a105c05305ee133c26984cb1a760ab414c80b31b2e137c03483fb184210bc5fe820a89ef0fec6308440841710bc5ce87eb1a16127c1058b168353014c69d8c2103520bdc2678a7d1a76102e45a840a88eb1c242b9440b9132344c44f838d0f9906a626784d301660ab426f8b9d05ee06a437e40538816051c029840b02e231344158d3b016613dc05988b30f0209cc7408bb10f9611d471344f794d22c2457b8a530f361e4427b80448f97170c30384da84e72a0c588809b14a9014e205814701661f2c15184c7081610bc69d84df124209cc5f580528f973adc69d80b300f635bc26f8d9703fa016c5d480528dfb22d4697440b9842122c415840b18421b0e0de86c31d6e0af4160806508c2358465d8e4d01de17742e7839c88f31c0401c440b87f634ec0348c21188206d436184791d6e0d4c374834703fa212c3ed87c10f7e210c3e580e50dfa102c41f47db8fb621b2425cd3b109511e60f18515081a11e45d2483b909e219441d88670f8a02bc42d4609909e20dc3838ac283db1f043db808b03de07b430447db811626240f687db119623521d4c38d1b51017602e83a89483034c50ec9dd00f5143e2878d1890ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec228859f1a22089c23282370cd613c40c38ca5038a0c345b98a010ce6049c1a98a3908520b8c3b487a1041e16e4118861b035d0d4e262837306a506665908b4d0f922a2a066c3ff10a619ac0cc87270b3e16642568711038a13c461d881905a60c3402480cd0c291c462548e1e8e13371c02c44738d4a11ca17ac2f517a51b5e1778eb28c4f25546d48910887b3a0c21e45898c4e335a299c5c1115614da289c5c3031615cc1568eb688272f74050404d808e01321e6c3f71776398a1b2c17f0306014a15ac79b00de2012104c8a10ee60ba444f420392520b9c3c84195843a0864468417b927a242449481030f2104ee2e2839b091a160209ac58f103d048650387bf1d01037e6da853311562f5a06ec2b51d2502de487820f100102ae3eb8927042a1fda054c4131825023e402891312a21be44af4089811e006203cc7cf00f21f8c10187ee80f3082410788ea80eb15841b28b6880af2d842af8b6280970fc41f58b66808f02cc03a8057008e037c02580a8808f011c09a807500ae16541e689e10166037c01d804b1ab239040048225044e08844c582fb069e01e2043c93b117e23640bd890880af037c388860f008e04d402b871480f3216c48488bf0e1224ec0bd88d8808f01e40238dc7010d011e023822100ea021c0258d590111021e03a804702422eaa03cc075008e021c03c804b016602a656e8442810f01d402389e1044a08840598079009635640548d71064a08941108e9713f501e602380791855011e06f8087008e012c610404781be012c0598087131a110c1fd8eaf0bf20c3c03a8d510e3602340238019027631ec1708d2d0812065406886d7073a0c5c3db80b6810f02ac06f804b010e03740a640ab9a9a037c025851300ea04d40558673008e021c68d87130b12263c05680b3003214e403080a90f8606f2289c0df16ea021e06f8075010e144c06f80ab015a01d429c804b029a0f6418780470032214c307806300c2288470a81d48a27037c03a8717010f032468a8ce10a26021a38bc0df015601d402380191a9a02b4025898f0296034430786d700c20c340de87171d521eb43ef47178a7202cc05482ab062d1c065cf8b9514da2db45b78b8f004a2b2206fc075026a037c380882c864314e43f58b71064224fa2cdc14b0e3634b2296cc4b0a5902c657e8b4902ea2ada03ac0db026a01d403c80b085f305e457b41f989260afc6b081bc82d720dc5e540ef8f8a20142138802816f24ec49e87fb0b3624e2044c225011102a622184f710b61d7c58240899d2e272a03ac0db00e9021e36b831080eb04d40448087105a02cc03a8c21015101d6416808706b202dc0bf80d300ea0bcc6518018816f20b404380b301530b846d9835b06b20d1c5e382af17ae281c3958b1a810f04d404380898e2202da043c98f05f220b40438c4106ba198c156818b1d2e281c57a4087810e02cc1fd843b081e20b40bf80d30112313a043c185026a021c17c8185029e0024416813506ba03244ee80a902d60062054c135105a06140a7800906ba03244ee80a9055a0abc00c871702b634c40c581f901de281c5bf41f981660b841a3881b140e07e45168d7f0fb520b609a80b18e2202c2410c90911b207ac49f481d92be24540f588e29037226443e888b11461f3405788a490270a8c71a81549017062c6298de88e571cac407846f1015203e4888e7312a9202e4ac8e7312291f3e44687cf040a22020fcc8bf11ea24f40fc89408fb7200473987ec800f001c3ed47eb9d0230ec503470180ea1c022adce97062a2bd21b8c55b10c10a46031837105211f563ea8cac8fbf31344bc8cd087070e0c43047d78fae084410788208fb715441f3455b9d1625521c1c85f07061f1225cc4b90ab515560ac8d1084a30fbc12842e385c6246417485548f870aac40a431b864e0c6c5aa41c998fe308c0e447a987420e941d3896687672c0c58083b315f905960b280188edb1db45a3477b96a20c7c5b1447d88fa2eea2d7c5af0ef512d61d884b48a1f172c287445b8b663bba0e2c45b0389141e2dd85068e6b3a2462c45fd825217f208ec11d0e691dee17389728ef31f0c57a47759782347a262c7a90fb6302a146c4c50a960a346d547698ef61dd43bc82e711511d9660187688c1306e470f44298eca10a417487650c1210a20e6c1cd1746046c61d47db85d2203a3e5cec511da005211ec23d152d1f261cf8b42809f2bdc5408acd14a62c240278afc8ed31da40f247c78eee229c44788ad1106040a3dfcc530f7b115c71341c5838a382a3d8c159019d14561ef85151c511eb635284ad03951e3618f8e8c8c1b277c32343b58b1e0ed2257cb4d156e2c845988aeb14b62bf4012c17300490dce5a28afd0a4a2d3216cc7df102607ac3f8411987be04641b9427582aa0b6425782748af317d42bc860c85af0b6c2f482d68f171d7440182e70ff11e1e5a68561168d1db652f809b151d1d9e0ad8712865b2c345578b13065a2b920eacad7162a2cec57681d5169d1d8e19f82dc8ec3006419f8c2c85c70b8c3c6475f927a109c49f47579ab6071e63e81c681273b64049809704e1071e0e38f0107aa37da171c2e30f1511e623c80188ea704b41de472f838e17a2374c8af173105de52a8b19155e05dc3744709927e216c213893c8dfb2c8c596831d164d0b5e16c82d7012a) (ReplayFast.packedGroup 6 0x8944e689c903ea272c0eb88cc8803012400c43e58822322a1e5c99d0a750ece2de8d2a86eb148c0bc8d7686cb0b0415f82f11b310cb60238ebf1e2226ca190c12b18010c661f78a44862f139c5774307884e1e62154c3ef09ce158419382a885b30c941d742b398661d0c1698c04855313fc63886d08383126c0e042a1808e36ba14ec1470f810a36345853884a7007450d4127870e049a11ac4930469093e0988506848b0fdc39a423587320a3206ec0dd1439085e207882484030e6c75e41d583ce345a0e3c15d003106ee33984dc836b10e46f6417b80ba067a0b6c48d0a6627920a9c13902a505a65b882b5152d054e506899682930cdc049412394c2026c5a44113822616dc2dc890e8227255c2df89128197243c1748910814f0fec30d408f89b20162045cc1f009901e615a808e80ab047c0f28c22801f037400783e500a901d621c853108621604389405b8a4625da02bce19185210ea02acd4d001e01ec02a892101ba183c02c814902e2016c51181fb00d2015c0898139026e01d437a80a701163134065830d02460abc4098078824724843f58032819701640c280a7191e032c62e843a8197029c02c817108ca0adc15788130a6620541d987c705b2215c129408b80b205fc04540a7890e144a03ac00f00f6015c09b8055124203743078059144607ec034807502fe022c19082b7014d01d6007807b00ae04dc09c805512420374307805902e2288c0fd805300ea2c545858b1d064a094a03ac4a509a61f443ad82e9102a0ab451c405780ae003c03d8055124203743078c1700b6288c0fd823500ea283471a86f505be0c3403c8c5d02d901e623282b7090e0c5c740817a80eb08d402b800f00f6015449080dd0c1e305c50e80590292016c51181fb1b2e01d415b82af0dca3c1c1ba831516fd01d64908a2303f601a403a8cc100b205c4045831502fe00ca03ac05902e2248451181fb00d201d416f80a70116107c0bf8033094a134c3ad85e500f1022e29c808a814f01641b28293055a0c8203ac07500a631fc72a40759d06016403a817f0117203409140759c42016202bc00f00f6248402a861101ba183c60b80591446071c6ad88ef0309012e438807500ad010e06581e0801f051c0074033955e29540108a5516362c2c1f98042801f003c0198443001e06d4019804b07f6022c0dd8c6b1872029c30a8c5d03f60fec6988d4d131a354421f871b081e345418783150e022c7458983190659029e06e835b18f6034c06c843f13ba103c39b833f0f1e0bfc257404b993a1b0a019c08b001e06d40dd80330a722f1c1a3835b03fa2f5c698831514aa2bd458c81790dbd00ce03481bb036a003c698808b03aa06940a5803303e6314c003815318ea100c05384f702d22bcc56f8b6916aa1134025824482d308042af8169108629440bc8ada84032d4c18f831d16560acc5b041698096157c69f88430d6a18d410b81ef03d2239a053cae316122b345838aff07e228ea019c0dd02d2022c06c80d313ba00640a58069037606d40078d3103aa00cc74b8b09014e2b345838b0507e2157c30987bb15f60a840c540338faa3134666828b0065075652a8af516322c740bc852310e621543b78bcd0b7a32ac4c3883518fa21a20b4c08b001e06d40348d4d101a18540fd8d31024724fc47d895b100a244c40a80e5040a16f41be8ce6811736bc62680dd00ee035c06d803b1a62003c0da81bb00d226cc75f880b01160fec4c684431aa231ec13e851d0812166c0fe830f02462b9458e8b15161a2c4c4578306824724043db87e90eb608045ef408b8a722034091808b1b06023a091c77915ca2bd455781d71081003e0dd800f1d72051c621872d1a6632b40da81fd1a76156a007c3fb001e096c1b2400f87f606d400784110e1a31fc0b48c6b18a1003e1fd81b5037635340078ba5081a0a642318440801f014c25880db189a34ec0d28d15022e2684385830f0d823a140ea82a1038a13dc00741178b9214da06ec0dd022e0a8452389cf056e27344fa89c9138627c44eb83f503ea157c309411793ce16742ca85751396291c0048223044a27d44e489c3139a075c0fa8561119d0376023811708020a744fa824f0b3a169c091859501ba0aa41598d7313b605544f3855d0f45045e2ca811705520f2a200c5a70b2a353c2d3859508021d7c34584db05521c944f08009029e014c56e84b119121b04742475f8012053c06d872b98f6014a392cc210803169c2ca840106c91c660048223044a08844e489cd03ae3a6441c415f82be3572389c3f71d8a1c4c21d47178b9e31e238ac70f0e311c4e298852f18d90ece57a83b30fa50dfe0758c3486630d24181837f066231a2388c5b903de37ca1fec3fd17cd1bf61af8dac81ff245448680ff0fd91a2e339848b0e11182e26683f70c162674392844080273be400989e28ce735341b2461b82fe25ea262c44318a2014a258c0471d7d11d6015804c87cb03640238a408323052c0c883e515c111461f98d3682830fcc0a0442980c60352039c0510132338c03943fd8b8210c421b847486e71c7475c435385de366218dc68b04ad0b8e37e831b0ef508de15583f70a720ff411b8815127d08de1fb880c838b0c3c18b41af808e060c75f412781ce3212066c0cd174612a41ff8711095a16642c8857505560e64158837d0962)) (q (ReplayFast.packedGroup 6 0x8c00789ac8047008c0568181006a27dc193800f1371008e0c08023018a007408c825e804706043778035004627dc4d68a1703a62842062c1810dde00d401189f7018a26b450b8a11031a074e336829914090636062899b030228444fb832301b6283a08cc0ad001d0316056800f13ee02b40c086ef006a008c4de89b9132a0c9c3388f250d12194c6038f1f136236bc4d2826713de26bc1a881d3137502b606281190dde02b44cc40c5830227444fb80c5031a0c9c4f4418d803a1bbc4fb825f031a096414c8a2884b30fd412c425f93ee0fd401a8023137a26e412cc31b1e4906366ce8f1e83031bbc01a82ad135504664d580358dde00d41d383a112760bbc494403593ee046401a81810b3a35345084181806a03144fb8181054a063414a8a04831b0e9c2258d79180e1ac40c689fc83030fc41928295144d00d66a689d1006a06044fb80c507e2007c12c8261077e097c14183a707460e8414a82f3073228943d9881700de2fca141c3bf07422562133c3a7074a099a130c03503020efc12f83bf07460e8419f84d506da253212fc3a707460e84175896c830304644f440359a9a04644fb80c507e201a401181811422007c12c8a3514220afc01a8a1f01b6268c2798428830327dc0628d4d052a157c1f889fd1e3627fa08cc9f7064e35344e840c5804627ca01ac335059609c43d48291078600d2011cda50ae61b9c4fb82ed0b0203141418567135a0aac5088f1d0cc219742ef86550046282c18e830480470ffc373811914060e9c1d28d5704c2097c5fa8a150046100c4e084cf087e06044cd41199a8e0cd41c983df07c20f64137830d059e046426983c106b915ce06289f707ea3c6c2b389aa850703146d282ed0ace27dc2ca82370b3627441fa859d0ae626dc4dc83511376133c1418dd51b8e26521a8c3a5074214841a8867d04a116761928cf48b3727dc2b38da5018a0aac2cac6e30dce1a9c1fa83250ae503166d285810ace27dc4d886cd140a03141558a28818b03142b089fe8727351c19a83df0bce23b2141c6470c9a301c34682830726269c2ac8da28b030a5c37740c587460e8406283271d3d15ce78e865b1ba50bb62b389f7036e26ac37789c5054e27441768327055627a2176c3f50dde0bb414b89d885db0bb46e9439387460e841c94567855e1bba214c3a7074a3c5202fc05f0851159606d84c48ac704bc388455d825e326a2adc5cf09ad02360468c5d0812310c2868e868a673aa42e98cac8947128c00c41c7933e35b40e3451f8ce62a7228bc46f19050f2e1e5825a8a271f3409581290ee10f2e246839b0315002600483ca82db00240b6450780121c52280c0090e2501d60048074894700242514429801210a202ec00900b913fe004860a879b00241e64471801211c223ec00908f9114e004845289ef002461b44598012116226cc0090a2d0916004824485ab002416a44d580122dca06ac00901a9134e0048bba806b002401a44b9801227aa25ac00909b112c600489e4894b00244e3448980122672226c0090e1d00a600480288873002453b4435801216a2092c00902490f262e782f7072a18c2196c791113201bc3fd430783d61f7210dc0470b621dac183886510c6219c1b884b5074203bc383862f19aa1a4434986c5065a211c10d8543041a159c2b2851f09710cb641387050e06329c1278830860f011c427886310ce0dc43b58f0b01dd0bee451880511f6256c3cd86cb118d090e450806f1005089e3be806f0fb108963f2884e811f002404742238b2e25ba110c5d10375087e004805d0031085e3b38726840709747364175891234cc0ba41ad9ada00620bac0090912170c21a84d6816306b46888175105602c20bac1ad105605d46a680db001205d40b881ad0116167c5f881e30b22011c09c813f1a220f241968ea704723b1a0d6c17501b634c429c880d189a0bec7538aac8357011c00740b1808e0bfc3c780b082eb05d474a817902e62af20baca4d14c205d474a418d835a2ffa0bdc4a71a4a29d205ac00902f5000e1708d2912821fec110813905c2080c665839506fa011c00186eb0f2224240c68938800704e4170820319960e5449c87fb044204e4170820319960df441e83570b9e3acc6948047016a1f4400181ab031b16cc0c641ab844224220c6c0e70c3a2262001c541043e000c17087ab0efe1e943bb87890b5a140c0958cd70df2331c32086390356119431b8c1b0d461b740c6849704f21e7c10b84d4816b0b84110821f0ff604e41018ccb06fa20f41ab84b71d66011c00181a50d82125c11187ab0f1204ac05a4223800604a4484893f016b16b42a0821319ae331c32086390c7618dc35186c50dba24142818501016a1d1c1214217842e1d22110cd3b0407080c103421f8432087c45e420385c23acc694804712821fec49f893d0b5a080c6dc85631272039c09f890911fe234a103c0470f2107d622e80ef00de06a418382b481d7012407541ed82b619aa039cb49080a2cc2004cd4d13ea272c0398009001a2722039c1f5139e0024111822713da27344e18d6113ae07b46648d4b13e226a44e4807303ae272a039c1ad04460894110887910f60814103807283db272c0f6884d028e1c620f6c9cb139a16741118595044a168c11080db087205c42ab89f50ae614dc0f6443983061c620fac0090446) (q (ReplayFast.packedGroup 6 0x2e5a013c04d01b609147418026848b011c0e4c1c905fe0012120c28705bd082e2e088ab086907c615d82bd00420e72031c33f0032018c0aa41cf825e0672031c0630249070e74d818f039d06762d9829b0d9106662f4841505b90506153800481732bd42938b1880e706746ea4027805a0e8a012c2ff05120b7a006c0c907860d0a002c00d168a00945a48b4d0a4200145a583eb16222bac2af84e709f61b1c30b8d4d004a2d240068b2114720942012c00d168a011c63d8b4d15fa003c590852515160b645754005801a00940028183004d00160068b45004a2bf452d868b014e2adc5a68aeb02e614940eb81f10c5618b405c85eb000a286a012c1ab169a2bac273800d168a2d242908a8b1a9a2c8451c83ae801b06640e18d4d004a00c4006824480630cd4186836d1a8a00c426a40259a9a2c845a68afd0282036c52d8b3100e605fc55b802515d501ce5a68d4d1642036c52d8afd028205c45a480730a4617ba0e1cb47038635345908245064e2d320e1c1410ce62d1c0538b4d156e31ec59080db14b60c9c0e14141848231ec0cc824104ae082c2fc8253164206641208b4d064e2d1c06d8a5b003a268422183dd062235ac25b836b166e13fc5a5844b02820694610420b8332090406d830f09de26844c684b518f6082a12bc40f066a09bc18783d909de268451784b48483094c57e800d04822baa006cb4d169206646a68b21064e00345a34241969a139c0a28b490a46036c1ef83ed0332296c598807304821d641ba86a106561ab435b84fb16221e1c2af836916962cdc2ab844f15a9094e1298d4d0489094e06d8a5b18f62c8400e82570a3a2d341fa82530c9a359c575425798f60fec2b242539b9a2c820cccb4d01b635345a18b21063e06645a48afd14b6007427282531662373474786470ca202e42f686590d522baa129c3fb07ea007420789d30589091606d81991691070e5a68afd003a37340cec6510bda094a0cccb2114b600740cc400d866a0c341b68aeb169a2bf40068ab704ee0cfc26a419996420fbc12b864d0d6e2bac5a684e7137e2bf20b6c3fb0277103c162411f86220b8a05bc0fb05b9013e2c78c1880830fdc1624021891a11ec2b6856f004230941cd849300823a246aa866306ba01645218d5c808300843318559008e121c1cc839b053e0adc15882ab0042123423d856f008231246df804f04ea047c668404f8f1e11c40cc40418aaa1ec43c781c28043334c15582b1056e0e64243848d0ade15b42ac816d009e12c41ac81c3053e0aac249839b02760b6c161847b0ade15b4244824502e2121c1e6848d07ce0ac415b817f030602dc0ce8e81159e2c3c5858273155e2954010804083872a2c5a68b21073e0c345a1404f892615bc23d848d0ada05b41cd8d5506ba136466982ab05620adc2ac804f14262a2c5a68b21073e2d0c05b873e809f124c2b7847b091a15b40b6839b1aaa0d7426c8cd305560adc2438047009e1e3c25580b70f023a0406d827282db334c15582b10736121c246847b008e013c2b7856d02da0eb40e1880d1a421e020e1ca39104105a62dd83b9190212f205bc47b0926011c2a88cdf00c2389c0e180cc809f124c023856f009e11ec246853505560adc14f839b090e15b41be846519a605a41a3835d0c4e136424b8af508be02dc44f445f9b5234243c241698a6a2c0445a8169116a048405b82db0f1e164a22ece79068a1fca027c2ab009d04ee24381c8809f15bc2b6848907ee0b14455813b090e12e402784b303922bf2027c56d090e15bc0b682b708f6124c15880db01b2034c05a882f009d06460b0819088833acc3c7443d828e110a1eec3dd07ae0b1221dc4b509120b1217ac5cf05e902ae0558884810f021c2e4843b1d061a2c26d443b81b6021c6a68052810f10ec6d983fb1d662aa40238e33083e00ec63d8ec301161e3c06d8a39010e216a21dceb307f6011c21f840f1c6631ec3b1878f095d0b16220867308750a36023856a8393011c3c741938ce60fec0478c511055023e0478511022d023e1468433085a19cc25481c9081230540c9808b011d0a362e4828d18ed088e10985e282bf0f541ee815e83431aac16286030cad023e2e48433085a023c0e4822308be068216cc4e705b110a60b88c4700a5104e245840c82bb2da42918b6480870574021440d8ce60a4a0d7c71d0969009e6e383fb1a62011c0d7868b1d0e155c21e840d088601340468d2d0812009c0fe80fb1d861e3c08c8315162e0aac58844038b8a32e21f8c4570f7a0672091c12315210f7e5a4817914b50f0e0238ebf182d0f062098a3682a3021c0a843a78166003a1d2c6730a71068667981a08747009c16f429191860a443cb435181a20d421d0c2f10ec10e4e2c785dc86a3035c10f432399fa014a18dc5cf0c610c16318835c85e704e430841bb8b9e06ea176c25b0ac90bae34586071aea0fec2e180b30a7a10d4339854b04b6014c06b893701e2141a14cc6450eb90a46040855c850711741048b488047008c60642678046176a130c0230b15097e01186a2802b0ffc00a425986e61212105c4a90a2a105402941d3868a082c3a089150f0a33542178693021233b20c6c9590f2e2004487889f0b6606063a281090c390466062895910020e4449d40c59a4e340c4a040ad8c2a0de201ac64319ad008e6a68035015a) (ReplayFast.packedGroup 6 0xdf414f874905322ddc53782151a761ed41a2845b187a190431d892f0f2e17dc30c808300de027c05280e0817334ec07581b5017103ae04982e10026088475880b9816a004c1a380b902be3aa445840b9890e024c1708065057605c425b80b9093e03aa04eca07013a0b6403782de81d72c9c5478b5f153e2cca05cc4870126281c05982850532074c5bb8a6f0f6a11140f58c930f2e01bc11e40af92a624343ff80af11b502d6241825a8027120c26384cd0876036c63d85970ce6131c2418053098a0f6c635801281270a2c049800480cf019c22b8d5c81270aac245809310a605c40be82a709a202d434580b3096e32e46ca8119164e20545af8319157502d606d80938282001404984cf02e2132403284b7090e303c155811916be2c9c52f801d16662ee459340938916214a032c48b01263c040328053054e0ac40598429016a001418d8aa6816b19cc0c2406581b60192049c06501b6024c3398185006e0712049c0930bd23694029409380ca05240498d11067207942fa4065891602cc0328ebf00b101960328cfd04e10196331848b016a3c046ad8757012e0bc41aa8d0f00ca0bc434586ff03fe100430a40b59a76122c34580b3030a0ffc066890304e22e3406480eb08ae28fc38f80b5076a14f44b0813904d20dec26882ab17f202e45038b148173281c05c8977162d0dee059837a81d71a2c0c2848b016603341bf82f701d50dfe345827101662e340c2802d107a07141bd42718d16061401681c504e10dee12b800483db02c40c280530b61063e3ae87850f3a04043ca4089831e07b4044437591d223ec0f588cc86e73a141ae8b008687155446142fb85c21102162ce6f097d094652a8b1902f22bd2027c3c5009e0f1a015c04712ae20143cd891312b607e4451400981b600ac06d8539081217040048e8717ad00ae026802b088607c20fec5c1068507c629c825081e72bd40798a8081d707f402380490032128c06880d701ba03ac74185370eaa14e420483a518f6249427b837b03e2024401240eb858a34c40688d4d054207841ba80eb03f50b16023804906fe371c1b982fb05c20b121b9c4870a3d07f6023804901a2035c2c8837303fa0dfc2e181c900c60b8417dcdc7101a0bea0fec3730b1a163c6988d4d195a07f41bac87f162a2bd45858b1d064a20821b9cdc70a710dae48882e70f0903c607884d486d3255c48988fb18ce20121b1c49b0b6a130a12cc537011f144461c400d899e132c2e18673074e0dcc12c81af011e00342b88c39054a014a1b0ccfb03910d0e74185370812082c6224329886e14e2191c1310c010c7601085748433335c31c812b0432162407281d904cd0c462be858509850bce58c8a5516162c343068dce816b115c05a42df91162294661889c85b31fb44038cc30ffd074e55288dc82770fe409d41998a92151c3428bc6831b314461c85c90a2a1c2c2424167940e04640c68a6703a61b6c3f6402f82ce00bc0cc42d59aa6185416a40fb895603ec5c142cb808e0bfa163c047058b14e4002880d1a45009e01384428573163c288830482a30e3c0a8429b858e13a41b1860485170bc400241758ce639840ba41f985d216f4097806f1ba2083c3f38744839f0f2c1cd8ccf03f104f628584f0824f244c1098804806b04fc15b8eb3008e00d43ce8915129623f44af88070b72140c1a580e7070e1874452813d039e257409383b303de07ac43381c711c5049e181863d0c8218e433c863718360ae4199812711c6042c05e853f03c21a6c0a781c11191073e759895f0a06245410c80470f3a04bc209848b0dd620dc46481ef0ac6073c600413d922a3acc4af8807008e04f43ce41cf810218e420f82671a0232b406188e2827b16e4042c38701ce234a01ac2b71d66011c1c280851c9e176410980350f26252427a81ce806b321c01a8686810b150414587ed100a1ff43f085b309ea140c1b085a10eea02143ee82b90cee04f2042c0c7195a078471d85970d36053c3ec80850ec61fe2145c0470516321c14d868712261e6c32185b304263b4215bc3571bde163c082429b990e1a0c33a830309ea0ca2145c90b129204ac10984f503390a1e4a3894f112a256a13bc3d707c211544b8417b8ce617a40bd4275881e0102137c5c11401098e30a811505e5040666b81010db9095e406844484a70f7462886d284a302c43fa4239801a110a108c2cb057d071625383a082f719cc0bd40098a1a00220e1c06f0252304203ac3f700e906ce19283aa8363123c23e41a19cf62a020cbcd53064505462178cd502121d3c349412d9c7a1464299411d842a04b41c7846f0a2e16145bd4107863a03d4083833281c3083c03781b0814b2a2454881a1150d023610881b2804f3acc006c029008e02342e582ff0a6217342e085910b1a163c2d5898d126e31ec170803b01ae113400c8027001a03840158295050a071424f80f1023a39e413286930d2e17ec5ed815109021f4405281c3010222fa0a8cc9512c61fc208ec7a71022246c1e988d2811b036c0148d5107f60eb2014c0470ce624dc02680d70052023406d8845081211841458262811b011c339892b009a00ac26080db1d7e034477280d700521a2c63d84330076107c28e82bd05c2132c6d9808b023a142c38d8463061e1c24046819702a208e418a86e916da2e7c5648b8f09fa)))) (q (q (ReplayFast.packedGroup 6 0x13c03f879a809f000471f8089009e021618a81c7140d013e1708003009e16e40468807012602144a94093808e0f246dc856a811b000c09c804705c202341be8391070a332c3ff8db90f15023600184f50b7204bc118863b0d8a18f436782e10b4206742b4858308ca32b42c7851b0c6204141ca83470a52107c25d87ff1a020a1a027c0470f3a1d74109839109ea04ac0ce804f0f2902260238e3f000201e403f81ef10ce20dc3e28cd70c761b1417080031412150442f804f995a198c1ca82b9009d01fe097895f024e20142d982310c8217fc001839100fe03e44a8407f808e0f246dc87b880f31dac0f7879a80bf0b84009840c80033a5c02387810002017c03c82e100fe34a45d3407f85c20ba41728e7f0336004c33985c317a501e600084df00f2011c3c080011d2e01fc044839b00bd02260008e9700be137c02387810112050c694819b05ee020c7288745013902260008e9709be01e4023878100ff044c04940798002137c1be805f0002011c3c08e9700f20204041808900fa39fc0cd80b5028622cc0fc8ba680f301e407a8ba680f3017c00080470f0234a441082f7070e39443a288b309260e5c065405f8002207426f805f0722208202fc81d013e0b8402387810002017c044808100fe2e9c26f8e97000602e40468e7f002619cc1e4883d1a0e173c20982f5068e0d5c45984a500f200d4057408d8002137c023878100be0224040807f174e027c00180b906ea335c31c8c1b0b6604bc1738c2f01c622cc037846f0119038e0c381a50c9e360c08080cb91b607ac4a840b999ae18ec36282190cf6238204fc0470f02000426f85b31d2e024e0c0809c811322dc463407f8002137c66b86410bfe084c02387811d2e0e3c7858c951cfe0b8420988b300de03f202fc00100fe39fc0238781025e017c17482e7174e000c04481eb09ea1f7446b8213072236e40ce88da81131ee404f880480bf000403f8e7f008e1e047538089174e017c0938805012624cc04fcecd1b7209e40808950812716cc09782310c82199c2fb8499130e040c5e482c919220196036846b0d5d017e00080470f023a5c032805f0139022600080470f023c2c183802280ff000474b80130ce612a4149855b05c22e9c01181eb04461f72011c1270bc62012000c0470f023a5c04f88bb000220740118911002619cc254855b174e1fb448880130ce60a4c17081510221008e000881d013e22ec48980470f023a5c25b87ed00fe243c011836b120e36e40018ecd121a13d41c8827901ce15043a58367111619fc04486d9062a25aa011ce97008e1e0404f88bb0002207407087ed00fe243c4898005004602244598a0700be11bc2d780ff1b72241a011ce97008e1e04000881d01c21fb403f890f122616b44688505032a0dd418a80e50a860bbc48384990106008c13081d90c6607da03fc2e9023a0442000c09f11763a5c000891100fb004c3398a328003024c4598e97008e027c45d81411226234428287811d4e065425b85b50172038c688814f02862e9c06584ed0fda038428287210e4628dc1e086950d261a5c31485fb17b6028c084810b00fa01fc00081df0baa074447480f70afe3a820a1c5c505de18c2071c4b70fda03843908723008e07244838139141a12641b58083068e0d5c0518d0d121617cc2f885f708d211b406186790cca097c35f826706660c44071829a828323cc088c147111502e625b804707362e9c0e480470f023a5c04f88bb016a22cc1be87ed05d2309c34986970bf62f6c0e140b58966085a052c0130169027e74b80a5122219cc02387810102244c3f6809f0b8605d4459805f0172044c5d380eb064603d61c6882081d7004c1708bd3154102e605289111c62027e3f680470f02038474b80a5122219cc009891311a214140ca881d0b5a02e448782f5120e128404f83c9121902e63f6881d1d2e051c02387811d2e02944888673002622cc7358150816b0bc420640a5814a024c445409f8a82039c04f40a58fda011c3c080e11226017c052881d0b5e1d2c3178907121a36e448740a5808e1e04040849b122616d405288e90fda153405a8ba709da1d4205ac5c51a520e6c170857708ca3432052c7ed008e1e04070849b122616d425b88d10a0a0654072809f0a86245404988b30d960b8469480ca813f020413080230c42076c35e4093828e3a5a032ce9703d60194049809d828e22ca049c20f0fb901960f585b9008e1e0409782311952190408485ff01ea1f7202fc8f300de0c1a009c09305c2019402f874905460a7c009868b01260b8402f8065094e3ba43a4848b09ba170c13c8cc501661194142849f031e0274547405f8026024c170883d00261a2c04982e10286360405982568027122c1d38013016a0d1c02f80db1a76014c04982e100ca121c2418a07014a027c16182f2814b173c38b833d0a2a261204fc0930166119414c8b7714de1ed41a285b319ae190434c86ed0f2e01bc046405f8026120c04982e1013e173c0528ccb0222017c37f81bb067a0ddc1858ded0609017e04f809305c2029405a82bb04f201943788487027e281c0598669031e017c13940a5890e024c04f813f140e02cc232837d072a02e404e80a481c304a409787ec81731d743c2879d0f2a04ac66140a5827e281c541409f8026024c1708065090e0d1c05984650172) (q (ReplayFast.packedGroup 6 0x2562034c5cf05ee01a41be863080d30bdc002812f002e08a401181bf0c8218dc31e867912be000c41e834706ae252c36a8303040600d2027c4f50a060d2c11740178ce6024c17b867301260b840098eb9002e01a4114804f00fa1b6c1be8bed00d2005c114804f0ce6024c17080b3013901f603480170452013c059880100fa02760a3816680fb01a400b82290226013c059879700fa0a440378147113d022e116822b025e1e6a034cd3b022201a469d8017009e19cc0d28093010702cc17082f702cd01b6595855f165901a66698147111638c403e88bb01661e1404080171226170c339890f01d604c427680af146d005e0098a2a802301b40348cdd127a005c4ae86d7072a004200bc06d002e01a2036c0691b66255449e8803071a011c3cc813100d224442df80a505c21e3c0368c3d04620d1c1a48641128e18dc0348341067e0c041378e8312ba154c482894e80db244440180b500d324f44ad88031a6224440348955069e31941d48c6318ce228404f800080d3200c69889110256256c49e8083011a022c46280a100d2073c4ae862309ea0e4466b819d0c76253c36282d300d9020e4018d31122204ac4ad85b9127a020c1cd839512ba188c4a784f50d01020e401895b127a020c4ae84f507222e22041c95b100634c448883210c8217dc0238799025634a40a182e11262020c0518201048501b604e88f880d70a5c0564011929e200c1c4854101ce24c42ac87310e66011c17d8c6b0f32237c094808301ca17f4035806f00da36cc4888101033a043466384f9018202fc0088ad281cb36cc31140e38af20a5c01740dd80263b5405b40cf866a0c341b684d48197092c17f40c790c2213c3838837192902e617b80db107902961148803014a02d610782050c4622842d288f8814b2554114880f192a0d1c1be838f03fa2572050c0470f3202041148e510002010c3a28cab1142081404fc623025a23e204ec5431411023600080c700023aac045804f0cc607840538047001e0c3c6a6808d1132228c44582e3101a010c1ae83bf00090236046891311e60682046c04f00863944002808d101a06841ae83bf05c60cb2046c79b118e2644402408b8002027402380c701161a9404f813904c61354050808d01ba05344298cad189a0f5c510859702c2206465240a180023aa40a584ad16d5027e050809d013e022c023804f088602940468059005631f41a38a23016a2a4447981ef035102d602780ef044a083c0218e72814b02840008c7d03223442050c047009e0722045c09d008e000449b808b02c2006204fc82910c1022e04e800103c6167c045409d851e000202fc05f000205641d8804f010b011c68881c880bf000445d88c70086017c739834f117d017e45d80850fb2083c1028877025a22e2027c0010026008c0278095013a017c05280b91176010c00980b9016a22ec05986f71ce61a5c04f8bdb00760284042822702ea21da05cc67319fe31da05ac8c1118d029602f80950046000423988c280bf027404a8113009e02cc04080a500be02d40978745017200ec5ea8bdb0d2e20143fe8801069a1bda05cc09d012a044c052805f010202cc0278001016a1d1401188050ffa20041a6809f1ce502d608989131216243c1a68131077a02be34b8bdb11e6028a02fc05f004502960118013014a0b8420640a5813a02540898001009e008c3398013015e244c485890f069a04c41de8d330d22078c60d814f18b6029448340af813a0254000804f004602bc0a38a311a3902be04f803b07762f6c34b80af1d0a1bda057c89f02ea3a7204fc14708ee3284042409d812a013c01180b30f0a1e5c3d78043013a051c3b9409d9ce6083c3ae4095804619cc044c0131c0101e63c280cf029e2a8448381d518b60d1c30f8699146d013e33180008047000433180230076027c08980b3013a01e404a8e85009e255c65e82f11265013e04f8e85004600ec08980b3013a01e404a81ef10c232f417888588047027c04e809505c211dc742802303de013c347816a8047255c04480231876257a04fc2f70129027604a82f7109e244c04a82e10002044c48782f103ce241c04e83471a2e392a04ec0b30f0a020c09883bd197a1a4434b817318362f6c62d80a3117623cc25486a51116072c0c8857a812b004c0598001000a010c489809304a6025404e87b502f60e4c0f1409d8126094c1ea83f9000a010c489883d06ae065c41e8357121624243f681390792325c4868915006a083444a4095812a04e441e83570fda242448583c9192e24343758915140e225204ac3d507f202cc3da8d2505b6065c144826b0031024e0098292811b3b84413408986d224fa027cac51795010e170804f008e010c03f808912ae1114253808d04d602543b1894917a209744a88331127d023602381c5088902260278047008601fc00082e103de2a9c044826b038902260098089093a33f402981e302763402044c4a70ec501fe69181ef0b61010e00080c7008e013c170815f00be1e3c03f8cad0cc607842cb859f19fa010c0ac8ecb05ba06b43a18e3880ff013c023805f1a460004089807f01121e0c02387990eba275432086990dc21e42044c2e911f20224768820510050226320869905d224f4370880280ff011c089814712aa23dc3cb878f04123bac31c8c1b03120d0a027c0471c7e) (ReplayFast.packedGroup 6 0x16e00985dc80a3004c26b40378026265a017c013132e06dc1f8402b96fa041a012c1530029008e0098364804333a400a401f8122009200cc13f002b00640098021002a0fdc122801f05c20cfc01b401f803200846d28013002a140400282ab102a1d3422b824518fa34c420f801308ca24f449d88bf0fa239e424d82c5123e2e0200ac0150032004c0108ec5003e390c04b802f0045005600f80190042014407f8f01002a016c015803680b7004c11b87cb005d00de00984951c3e336200ac013003e014407f8cfd066e00640108ec51be200dc47680150871014600c8021002623b47628015004500ae0098237058d008e00c80210026007c2f480b1017e008c433401f8032004c1228da5003e0abc6e5807a803f004c12280190042007c13b83ff0929007e009824501ba0b0c00c802105560a5c0158b5f151e2cf45998b2700a20fbc00f82550c8e194c6038d7b1abe09fc52f8ad9088e368c0cf8e0b046e018406a402b82320086009824500ba0084724827502010086009824500560374010847b091a017400c860919a602dc08d8e0b0d7230d47408b1915ea2c7402d8b1680830484082402b8026091402080ff08f6123402e801919fa106c6de83b507ce01d421a85c7026a1424406802a80eb03fc01b8cfd0cc602ba02ec05d091a11ec6aa405d80820064010807503f9010600c8013091a008402085c1115609240fe8e8901b625ec21d8db30a9a152c7408af5162e21b41c140418026110c02080b100320914008805d000a03ac16b80f70546109c5828a9100fe334c059405d8026110c00c805d160a027e669808c80bb004c00c82af052e00440208021048a11941b8842701a20124547824d12ee231c11a8c7c8083004c2218019017e219400282af016a068200cc1b7028e0064020866b0a2a078c28c87288083006400983ff028e06dc397824518fa145419f80ee8033051c0db80190026091463e80e28033124c0098147003210f4058886300820d1c042883110c2086c4b480a4805f03fc02e8d5a8033004c0a382450032327450c8100803314740a38013005e0a9c02080db013e05dc05881b7052e0aac6d9824509262f1c00c80c704da1ca42a887c0818f106414e409f8026051c12281b718fa00bc14b82ab0bd20062017c013028e091402080db000a36940db8c7d00d603e416b802f0512059428a872880d7029c04340199b6606dc009824509262f1c6f680b702360de400c8b7e8083002404f85390026027c08a8493048a36cc741804102aa154c24f8279053e0a8c3b680fa8083027c204841f002635342498465055601ac40a893b127a127c58189830081027e04f8013028e110c2498013021202c405f8d31018d042600985f5048a0374071410580022bd2080c33f016d02be259816e813f124423f8ccc80bb2fdc07f4041808201246358041009236cc1fb841f00ba004c057841112f63a0c73c81b1042e356c2fc801308ca004404f8119040e013424d834902d102be6d9841f00ba004c23280af015a004404f81330936124c73880ab0426009a057ce830e4d0106009851d0082110c698815f015d03fe004818481bb12cc04b80dc81fb0f9c255824080d3084c0274047808e01a2045c0470115037602380dc8197011c06540fb808e063a03fc04700fd03e602381ec81ef011c69140b7808e02da07ac04706c103be02380fa804b011c01240eb808e0a0a072c0470a25035e023820881a3011c0fa40cd808e0332060c047056902fe02385b0816b011c0d440b3808e23ca057c0470f0101ee023807a815b011c3c240ab808e1e72052c0470ed5028e02387728143011c3ca409f808e1df202ec0470f2d013602387928093011c3cd4027808e1d7200cc1fb0629003e0a3808c801300240238049028e3afc0a580db001e00640138e33047224b40e440098542011c06881e10092051c49b8ebf1a9a052c00480db1a62003c00980b9003220ac0de802907ba268413e81a306e60b4c410839d023d002600480499b8e0062004c0db0542011c0a3814b1d7e0024215801305d635d420e4019854202c406d88930306036c29c880d0092035c698804d01a200640a3805d0156314c44440278172011c00782a1004e07c2026cd4d1616011c0078a83003e036c1508aaf009a05c40c18b1916e237aa047c0510896191c3258c070d660a0437e809880f3023c1f2400d800a0bdc0064023808e1dac3e2886102a2209a006c00d002e34ec6358022801b34ec04f890f0fda00345ed869718d6044c050400d808e027c22e87ed121e0014009828b120e01e42e485110982045c0a7834712120e341db86911836316c45d84a902c6091c2428b030866003441140798516027c3f680470f0a243c483823b00de222c22e8913014601e442e88ba8147027c48980131216368420f8d33195902862768752813f32b400b82290a22008c28d800505ee0dca034c0690f3901f638e801317ad01a600980b300d2172403e80051d661774537407d85c2005c43382f105ee2564034807d013e07a463588e2813f252c17e8349128101f62fc89411e02130447181e91a4e1b6a034c12f0452005c01181bf0c821a6403e8068813b0d3c4a0407d900e257c1e489590dc22502034c12f002e08a401181bf0c821a644af895300d2256403e85e1128101f64a980690702))) (q (ReplayFast.packedGroup 6 0x11e2016c01b004900ae1df80db000d0096025800280470b8420f804500610086108802280370e6c00d8d290b8a0f2c2498ccf072e15dc2a4840300420d4c15f8d6300ee1a940784021835606f200dc18b1a520abc09f807b002e1f3404680f2802f006c0d5801714f9006e00b80250036004a00bc1ab0042069400b80150356008400781a5077e04fc06d8da500d601e200dc1a5013e006a012c07b005500866a680210012185429c880d1a6206943f580c1150500860d28dc70e1205fc0168021191a2c5400981a7019a00bc56b4021834a371c384817f02e234c430a8c4d006a00ec19280251042008403d87d10065009653e8025105d00ee0d287eb163900d60d28cf916162b44066802e805b2a1454a8a8d150229240398a788057004c00dc00308de0042007c0db00360112001c011015601444ac880700be24542de80030056003c6358cdd11c60df40f4818110ce051c452400f80be2454001895f03de003c433402b85c23acc021400380be24540288959100e02ac00886f30c7a19e401582e100823acc4af80031b72254c1c3802d12960d2c1818503065e097401a402d8272032472f8cbf056e00b4031402b80be245405580110de618fc35d86410c6e01444ac88070056363c37d8311126a23246dc8ecd12a609e44a080e7070e0d9a015c41f00be24540288959100e02ac008802b12be31ac28786d711c6252c49a80c3021d00ae02f89150156004437986410bfe18f433c85bd00a225644038129084e219c052803b1282051c65f88a5140e252c03781810a060d2c0158c7280bf014409f895880a30314055813100220ba4784869717b61a4c2fd8051100e070c6d988a5002216ec05582e902620ec439d8739122a325418a806100ea2322028c95f00be0274028405f80be34c4000405f91c6257c055801105d204c402f8427013a01f202fc95f0762219c02f88c900e2245400e806718fa056c09b8081010602f410f4081868e23941a88c1680e3257c00880ab05d2027417e405f92be0274008849b0a0a08742dd80ab05d204c439d8739146e01f43a88b850d2a1a4421084230d9e097c295844909c62b9a028c0ab00220ba44af8a370d3a190c3488c1b0262017c604807d122a107c21388670466232404080510381017e055801105d2257c51b869d0c86017c4ba8d311229017e055801105d2257c51b86970d761a4460d886700be02040e0807106c5017e464823300bd020e28280ab00220ba451b86950c520ec40ab814f00cd01c620f8051829e03fa022c015027e00146d280451882214c0d281b700a201c404180ac80a300541ad8045000a31045388051002901160028015027e06ac0228a71001e0d6c00a404582e2369400a813f015a0114041c35b008501165298b0515ee0fbc0224051827e00140418c410086014409180ac810704fc007407994a62c1457b8b0315c62bd41548b0880d70084046406980620042006c00d00d50046006801080cf00340424061801a03d202dc00d1141007e006801e80af003406b4055801a029a029c00d00ad01460068224809b00346a84047801a10fa020c00d051900c625d8012805300340548061059e032a013c00d0885008e00682ca803b0034122400798f6006c0d583fb003a34c46108171004601ec21880070a5e14c416082bd006209e422c8685027a281c2a7827301f5001e15e82b31442001c051887f04e5008e0068d31014e05b4009808d14a62bdc5348ab2803b0254006814700d5006e00b800d014e025a00bc00d014e06ac00a813f07ee01741cd81b900f6073403380408027004c0048a628027005c009815d160d005e5788b691a9a004c5b28b2b1b9e19243128b0702f2352459a81ab1526006c67b83cf10122afc32686b719d635040d9831f16b614245a94013801a31ec58380a7157e05cc0098b3502da0fec207843f002e2bc426081d7028e21f200bcb1b1a6201ec5d84013965600745b483f51b120952006cd4d0012008c00b8053187e024c170800d004e06940048053002e34e463780931a76008c0098001008e02bc05840278012014c00b8d3918de024c69d8023011a020a011c5c9004601446f680238046005c26584a90b3210cc0c680868047008c63d804c804706ac014872b18f6005c216852f035e10cc25a854f00aa01e40d5802718fe0e74011404d835600a402985c9002e064c12c40278b9e016c2e782f70c620df41e48017125602244d0883d06ae0c4c19d80b91c6200140018d3b035602440238027009a01a427a8913006a2542034ca7301362aaa023c95f122a16e40234035806a07cc07483150d0e190c045404d809a2434181890a809b009c070804d12a2250c3ff806912a5013601a830303e615144a4894b062a0f8a013c0ad004e02ac050873d009902c600984b714a62bec57b8b0708961142057c2951db502960048a52812f10f40a38086812b052c0a382ec812334ec04a407f85aa103c20b853a80fb25146fd85870a5901ee03d85c107fa066418e407b80f62f1c6f6820b17cd01ee1fd807d00fe062c75185c100f614bc21a854d12f63abc1cd808501220014156801f19b606f46104091848a0b843b1407f9d4601ec29780150972337203dc5c101be01f46a88c5d07ee0eb203ac24f04c901860098452808708a402140258026009202ec0130a01) (q (ReplayFast.packedGroup 5 0x45400b802b005e006c0b8851d065210c432f85cb000601fc00e801f001a03f40038022800300940bf8c4d001e0004005400f802e00ac00a802d00260074010800f071a32545f18026804b001400b8539101a009200cc0170031003e00b802f003a007c0098f0b0005002e005800e805f002c02d402d8016015a015c00b0f9900a60058058804f002c44340258016228a011c00b112d00860058898803f002c051401d8016222a009c00b113d004600b801100360d6c1ab80188023004c03d80108033002c072808d1116228c00188991136281c02740138016005c02b8347011a350a008c00b002e0d6c02b835907150036503800b8016051c01380051a9a07c4406800d003a21940248b2916ce2c145308b59007a0c5c0d9400d800a00440058147004e35340f8880d003a21941288425001a06ac00f8013002a006400d81270005004e0d280130052193432586b70d66157c1e884fa803f0084584401d828e11d2006cb2905f2295a005c005028e14e4741804d0012052c02a800d008e1c6c2078d2d003e002c00e402182f22992007c0170815002e19f8478800f16f4768863f0d76190433385f7025e0b9c081898705922f24032849917d10016012801b005604fc6a681ab0012003c00580070022008c002802100f20ffc01b8001011a0a5c23f876480570d6c012c00b002a00860c58024801f036c005800716be003c00a801b00062c642b08b66801f001c0058d4d165206ac00983f30052193435b8aef00260fcc5af804b16ce0c9c6cf400b800e00841df802b001e004c0058004805700841df8005001e01a2010c009004200140158023002100ae00a8021000a001c009800b80163534594400b83562a440048a61002e0fcc1f4800b007d008615281ab001200540098007002e00845948a9107e600a40478295167d008615281ab001200540098ceb003a0a54161802d047e00a43238653005e0084015402f802a004c00481ab054a33ac14a802d0052192c359864d0d6e191c11f801d0586005c16880cf005e0e742ac809916821e3459c402f8cde301c008835f0732000c233827b15d22ce40a284eb01761a7c1848407065633f455a402d803a0b0c00a8ceb0356004c00b8b1f150a2fcc0368b0a805729646bd8b2e8053375c2eb8a4880430054009844b0356002400b86470ca6023c5248a7f150e051420281dd0d3e0cac27084e709d60c3c5554007804200ac06d8007052a0ab400e805507f6019c06c80d301b631ec19f8053024a14bc298807b073a0dbc07684b5005200e2010c021002a006c02e835b0129008663d800900aa001c0d5802d003a008415f82cd0512) (ReplayFast.packedGroup 1 0x1a620044000800900510006000801b001232fc00c8009004a00140008139197e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20930 : (runProg 6 (evenMask 217) (s20930,get4 s20930 0) p20930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h92 h100 h102
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u122 := (R u90 (R u82 (R u74 Z1334 74) 82) 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1497 u94 94),(R Z6511 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 (R u82 Z2577 82) 113),Z3458⟩,⟨⟨(R u15 Z308 15),Z5355,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2790,Z3735⟩,⟨⟨(R u15 Z726 15),Z5704,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2083,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2083,Z2083⟩,(R u63 Z3023 63),(R Z4188 u78 78)⟩,⟨⟨Z1006,(R Z5850 u106 106),Z1006,Z1006⟩,⟨Z2351,(R Z7679 u92 92),Z2351,Z2351⟩,(R u63 Z3235 63),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5192 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6595,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2652,Z3543⟩,⟨⟨(R Z376 u24 24),(R (R Z5379 u36 36) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u102 Z1959 102),Z6994,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z2826 63),Z3767⟩,⟨⟨(R u79 Z752 79),Z5747,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2147,(R (R Z7524 u24 24) u88 88),Z2147,Z2147⟩,Z3085,(R (R Z4513 u36 36) u100 100)⟩,⟨⟨(R Z1074 u81 81),Z6011,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7729 u94 94) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3258 127),Z4881⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5245,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2697 u100 100),Z3618⟩,⟨⟨(R u15 Z529 15),(R (R Z5467 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u102 Z1976 102),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2883 u24 24),Z3832⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2238,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2238,Z2238⟩,(R u63 Z3127 63),Z4628⟩,⟨⟨(R Z1154 u24 24),Z6255,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2497,Z7833,Z2497,Z2497⟩,(R u127 Z3291 127),(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5273 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1787 u36 36),(R (R Z6803 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2745 113),Z3666⟩,⟨⟨Z618,(R (R Z5615 u36 36) u100 100),Z618,Z618⟩,⟨Z2030,(R Z7429 u92 92),Z2030,Z2030⟩,Z2912,Z3878⟩,⟨⟨Z960,(R Z5819 u106 106),Z960,Z960⟩,⟨Z2300,(R (R Z7562 u24 24) u88 88),Z2300,Z2300⟩,Z3196,(R (R Z4761 u78 78) u106 106)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),(R (R Z6382 u24 24) u88 88),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u113 Z2534 113),Z3325,(R (R (R Z5128 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5167 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1508,Z6543,Z1508,Z1508⟩,(R u49 Z2610 49),Z3498⟩,⟨⟨(R u79 Z331 79),Z5361,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u102 Z1901 102),(R (R Z6951 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2794,Z3742⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2109,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),Z2109,Z2109⟩,(R u63 Z3037 63),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨Z1025,Z5859,Z1025,Z1025⟩,⟨Z2358,(R (R Z7684 u92 92) u122 122),Z2358,Z2358⟩,(R u63 Z3244 63),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5201 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1606,Z6615,Z1606,Z1606⟩,(R Z2670 u36 36),Z3575⟩,⟨⟨Z383,Z5393,Z383,Z383⟩,⟨(R u102 Z1963 102),Z7023,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z2841 127),Z3793⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2159 u10 10),(R (R Z7528 u24 24) u88 88),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3092,(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨Z1085,(R (R Z6046 u24 24) u88 88),Z1085,Z1085⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7747 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3263 127),(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5251 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6717 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2705 49),Z3633⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5472 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z2002,(R Z7348 u94 94),Z2002,Z2002⟩,Z2888,Z3849⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R Z5777 u36 36) u100 100),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2243,(R (R Z7549 u24 24) u88 88),Z2243,Z2243⟩,(R u127 Z3152 127),(R Z4652 u106 106)⟩,⟨⟨(R Z1177 u88 88),(R (R (R Z6350 u24 24) u88 88) u89 89),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2503,(R u127 Z3295 127),(R Z5071 u78 78)⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨Z1808,(R Z6824 u92 92),Z1808,Z1808⟩,Z2757,Z3689⟩,⟨⟨(R u15 Z634 15),(R (R Z5653 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2050,(R (R (R Z7493 u24 24) u88 88) u89 89),Z2050,Z2050⟩,(R u49 Z2929 49),Z3882⟩,⟨⟨(R Z965 u81 81),Z5828,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2326,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2326,Z2326⟩,Z3202,Z4773⟩,⟨⟨Z1399,(R (R Z6387 u24 24) u88 88),Z1399,Z1399⟩,Z2541,Z3352,(R Z5135 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5174 u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1515,Z6555,Z1515,Z1515⟩,(R u113 Z2624 113),Z3510⟩,⟨⟨(R u79 Z341 79),Z5369,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1923,(R (R Z6956 u24 24) u88 88),Z1923,Z1923⟩,(R u102 Z2798 102),Z3758⟩,⟨⟨(R u79 Z742 79),(R (R Z5714 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2134 u73 73) u106 106),(R (R (R Z7515 u24 24) u88 88) u94 94),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,(R u127 Z3051 127),(R Z4444 u106 106)⟩,⟨⟨Z1052,Z5870,Z1052,Z1052⟩,⟨Z2367,(R Z7693 u94 94),Z2367,Z2367⟩,(R u127 Z3250 127),(R (R (R Z4861 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5212 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1630 u24 24),(R Z6652 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2682,Z3591⟩,⟨⟨(R Z400 u88 88),Z5412,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u102 Z1967 102),(R (R Z7310 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z2850 127),Z3810⟩,⟨⟨(R u15 Z767 15),(R (R Z5765 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2211,(R (R Z7532 u24 24) u88 88),Z2211,Z2211⟩,Z3114,(R (R Z4577 u36 36) u100 100)⟩,⟨⟨(R Z1100 u24 24),Z6071,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2454,(R Z7758 u122 122),Z2454,Z2454⟩,(R u63 Z3267 63),Z4892⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5261 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6779 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2727 113),Z3641⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z5598 u36 36) u100 100),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z2010,(R (R Z7401 u24 24) u88 88),Z2010,Z2010⟩,Z2899,Z3861⟩,⟨⟨Z922,(R (R Z5781 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2263 u36 36),(R (R Z7553 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3163 127),Z4680⟩,⟨⟨Z1247,(R (R Z6363 u24 24) u88 88),Z1247,Z1247⟩,(R u49 Z2518 49),(R u127 Z3299 127),(R (R Z5081 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5308,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1813 u100 100),Z6870,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2776 u38 38),Z3701⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z5660,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u102 Z2059 102),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z2961 u89 89) u122 122),Z4004⟩,⟨⟨Z970,Z5836,Z970,Z970⟩,⟨Z2339,(R (R Z7640 u92 92) u94 94),Z2339,Z2339⟩,(R Z3224 u122 122),Z4788⟩,⟨⟨(R (R Z1418 u12 12) u26 26),(R (R Z6394 u24 24) u88 88),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,(R u49 Z2546 49),Z3392,(R (R Z5141 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R Z5186 u78 78),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6568 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2635 113),Z3528⟩,⟨⟨Z360,(R (R (R Z5375 u36 36) u100 100) u106 106),Z360,Z360⟩,⟨(R u102 Z1954 102),(R Z6972 u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z2814 63),Z3762⟩,⟨⟨(R u79 Z747 79),Z5729,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2139,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2139,Z2139⟩,(R u127 Z3062 127),Z4496⟩,⟨⟨Z1063,(R (R Z5975 u24 24) u88 88),Z1063,Z1063⟩,⟨(R u102 Z2382 102),(R (R Z7722 u94 94) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3254 127),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z5236,Z139,Z139⟩,⟨(R (R Z1656 u88 88) u94 94),Z6667,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2691,Z3614⟩,⟨⟨(R Z405 u88 88),(R (R Z5444 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u102 Z1971 102),(R (R Z7315 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2860,Z3826⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2224,(R (R Z7540 u24 24) u88 88),Z2224,Z2224⟩,(R (R Z3121 u92 92) u122 122),(R (R Z4585 u36 36) u100 100)⟩,⟨⟨Z1112,Z6087,Z1112,Z1112⟩,⟨Z2477,Z7783,Z2477,Z2477⟩,(R u63 Z3271 63),Z4901⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5269 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1737 u38 38),(R (R Z6798 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2738 113),Z3647⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z2025,(R (R Z7407 u24 24) u88 88),Z2025,Z2025⟩,(R Z2908 u88 88),Z3873⟩,⟨⟨Z948,(R (R Z5785 u36 36) u100 100),Z948,Z948⟩,⟨(R u76 Z2278 76),(R (R Z7558 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3177,Z4720⟩,⟨⟨Z1344,(R (R Z6371 u24 24) u88 88),Z1344,Z1344⟩,(R u113 Z2527 113),Z3320,(R (R (R Z5092 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5340,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1871,(R (R Z6918 u24 24) u88 88),Z1871,Z1871⟩,Z2783,Z3719⟩,⟨⟨(R Z694 u10 10),(R (R Z5669 u36 36) u100 100),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u102 Z2071 102),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2982,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨Z990,(R Z5846 u106 106),Z990,Z990⟩,⟨Z2345,(R Z7648 u92 92),Z2345,Z2345⟩,(R (R Z3228 u94 94) u122 122),Z4795⟩,⟨⟨Z1471,(R (R Z6450 u92 92) u94 94),Z1471,Z1471⟩,(R u113 Z2570 113),Z3399,(R (R (R Z5149 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1502,Z6535,Z1502,Z1502⟩,Z2594,Z3460⟩,⟨⟨(R u15 Z309 15),(R Z5356 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1897,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1897,Z1897⟩,(R u102 Z2791 102),Z3737⟩,⟨⟨(R u15 Z728 15),Z5706,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2084,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2084,Z2084⟩,(R u63 Z3024 63),(R (R Z4213 u36 36) u100 100)⟩,⟨⟨(R u82 Z1012 82),Z5855,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2352,(R Z7680 u92 92),Z2352,Z2352⟩,(R u63 Z3237 63),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5196,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6603,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2658,Z3553⟩,⟨⟨(R Z377 u24 24),(R (R Z5380 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u102 Z1960 102),Z6998,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2834 127),Z3769⟩,⟨⟨(R u79 Z754 79),Z5749,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2148,(R (R Z7525 u24 24) u88 88),Z2148,Z2148⟩,Z3086,(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R Z1075 u81 81),Z6015,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7731 u94 94) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3259 127),Z4882⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5246,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6691,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2698 u100 100),Z3619⟩,⟨⟨(R u15 Z531 15),(R (R Z5469 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1977,(R (R Z7332 u92 92) u94 94),Z1977,Z1977⟩,(R Z2884 u24 24),Z3842⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5774 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2240,(R (R Z7546 u24 24) u88 88),Z2240,Z2240⟩,(R u63 Z3128 63),Z4636⟩,⟨⟨Z1168,(R (R Z6294 u24 24) u88 88),Z1168,Z1168⟩,⟨Z2498,(R Z7836 u122 122),Z2498,Z2498⟩,(R u127 Z3292 127),(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5274 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1788 u36 36),(R (R Z6804 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2750,Z3668⟩,⟨⟨(R u15 Z620 15),(R (R Z5616 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2038,(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),Z2038,Z2038⟩,(R u49 Z2917 49),Z3879⟩,⟨⟨Z961,(R Z5820 u106 106),Z961,Z961⟩,⟨Z2312,(R (R (R Z7563 u24 24) u88 88) u122 122),Z2312,Z2312⟩,Z3197,(R Z4764 u78 78)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R (R Z6383 u24 24) u88 88),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u113 Z2535 113),Z3326,(R Z5130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5168 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1509,Z6547,Z1509,Z1509⟩,(R u113 Z2621 113),Z3500⟩,⟨⟨(R u79 Z334 79),(R (R Z5363 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u102 Z1905 102),(R (R Z6952 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u102 Z2795 102),Z3745⟩,⟨⟨(R u15 Z735 15),(R (R Z5711 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2121,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2121,Z2121⟩,(R u127 Z3045 127),(R Z4344 u106 106)⟩,⟨⟨Z1046,Z5863,Z1046,Z1046⟩,⟨Z2360,(R Z7685 u92 92),Z2360,Z2360⟩,(R u63 Z3247 63),Z4855⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1627 u24 24),Z6623,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2671 u36 36),Z3581⟩,⟨⟨Z386,Z5394,Z386,Z386⟩,⟨(R u102 Z1964 102),(R Z7026 u122 122),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z2846 127),Z3794⟩,⟨⟨(R u15 Z761 15),(R (R Z5762 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2189,(R (R Z7529 u24 24) u88 88),Z2189,Z2189⟩,Z3094,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z1086,(R (R Z6047 u24 24) u88 88),Z1086,Z1086⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7753 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3264,(R Z4887 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5256,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6719 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2706 49),Z3635⟩,⟨⟨(R u79 Z555 79),Z5587,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2004,Z7389,Z2004,Z2004⟩,Z2891,Z3854⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5778 u36 36) u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2245,(R (R Z7550 u24 24) u88 88),Z2245,Z2245⟩,(R u127 Z3153 127),(R Z4660 u106 106)⟩,⟨⟨(R Z1179 u88 88),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2504,(R u127 Z3296 127),(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z249,(R Z5294 u106 106),Z249,Z249⟩,⟨Z1809,(R Z6825 u92 92),Z1809,Z1809⟩,Z2764,Z3690⟩,⟨⟨(R u79 Z658 79),Z5655,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z7494 u24 24) u88 88) u89 89),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u49 Z2932 49),Z3885⟩,⟨⟨(R Z966 u81 81),Z5833,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2327,(R (R Z7573 u89 89) u92 92),Z2327,Z2327⟩,Z3203,(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z1401,(R (R Z6388 u24 24) u88 88),Z1401,Z1401⟩,(R u49 Z2542 49),Z3357,(R Z5136 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5176 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1516,Z6558,Z1516,Z1516⟩,(R u113 Z2632 113),Z3517⟩,⟨⟨(R u79 Z343 79),Z5370,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u102 Z1951 102),(R (R Z6957 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u102 Z2799 102),Z3759⟩,⟨⟨(R u79 Z743 79),(R (R Z5715 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2135 u73 73),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u127 Z3056 127),Z4452⟩,⟨⟨Z1053,Z5872,Z1053,Z1053⟩,⟨(R Z2369 u38 38),(R (R Z7696 u94 94) u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3251 127),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5214,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1631 u24 24),Z6655,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2684,Z3596⟩,⟨⟨(R Z402 u88 88),Z5414,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u102 Z1968 102),(R (R Z7311 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z2852 127),Z3813⟩,⟨⟨(R u15 Z768 15),(R (R Z5766 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2212,(R (R Z7535 u24 24) u88 88),Z2212,Z2212⟩,(R Z3118 u122 122),(R (R Z4579 u36 36) u100 100)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),Z6075,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2465,Z7759,Z2465,Z2465⟩,(R u63 Z3268 63),Z4894⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5264,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2731 113),Z3642⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R Z5601 u106 106),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z2015,(R (R Z7403 u24 24) u88 88),Z2015,Z2015⟩,Z2902,Z3864⟩,⟨⟨Z935,(R (R Z5782 u36 36) u100 100),Z935,Z935⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7555 u24 24) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3164 127),Z4692⟩,⟨⟨(R Z1259 u26 26),(R (R Z6366 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2524 49),(R u127 Z3300 127),(R Z5084 u78 78)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5310,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1814 u100 100),(R Z6873 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2778 u38 38),Z3703⟩,⟨⟨Z691,Z5661,Z691,Z691⟩,⟨(R u102 Z2060 102),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2966,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z978,(R Z5838 u106 106),Z978,Z978⟩,⟨Z2342,(R (R (R Z7642 u92 92) u94 94) u122 122),Z2342,Z2342⟩,(R (R Z3225 u94 94) u122 122),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨Z1447,(R (R Z6395 u24 24) u88 88),Z1447,Z1447⟩,(R u49 Z2547 49),Z3394,(R Z5144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5187 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6571,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2636 113),Z3531⟩,⟨⟨Z366,(R (R Z5376 u36 36) u100 100),Z366,Z366⟩,⟨(R u102 Z1955 102),(R Z6979 u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z2815 63),Z3763⟩,⟨⟨(R u79 Z748 79),(R Z5734 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2141,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2141,Z2141⟩,(R u127 Z3063 127),Z4500⟩,⟨⟨(R Z1070 u81 81),Z5991,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z2388 102),(R Z7723 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3255 127),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5237 u36 36) u100 100),Z141,Z141⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6669 u122 122),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R Z2694 u100 100),Z3615⟩,⟨⟨(R u1 Z426 1),(R (R Z5454 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1972 102),(R (R Z7316 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2871,Z3829⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2229,(R (R Z7541 u24 24) u88 88),Z2229,Z2229⟩,(R Z3122 u92 92),(R (R Z4587 u36 36) u100 100)⟩,⟨⟨(R u82 Z1121 82),Z6091,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2478,(R Z7786 u122 122),Z2478,Z2478⟩,(R u63 Z3272 63),Z4902⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R Z6799 u24 24) u88 88),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z5612 u36 36) u100 100),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z2027,(R (R Z7408 u24 24) u88 88),Z2027,Z2027⟩,(R Z2909 u88 88),Z3874⟩,⟨⟨Z949,(R (R Z5786 u36 36) u100 100),Z949,Z949⟩,⟨(R u76 Z2287 76),(R (R Z7559 u24 24) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3182,(R Z4756 u78 78)⟩,⟨⟨Z1349,(R (R Z6374 u24 24) u88 88),Z1349,Z1349⟩,(R u113 Z2528 113),Z3321,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5341,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R Z1892 u38 38),(R Z6920 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2787 102),Z3725⟩,⟨⟨Z695,(R (R Z5670 u36 36) u100 100),Z695,Z695⟩,⟨(R u102 Z2072 102),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z2987 u26 26),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R Z995 u24 24),(R Z5847 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2347,(R (R Z7651 u92 92) u122 122),Z2347,Z2347⟩,(R (R Z3229 u94 94) u122 122),Z4796⟩,⟨⟨(R (R Z1494 u89 89) u94 94),(R (R Z6490 u92 92) u122 122),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u113 (R u82 Z2571 82) 113),Z3452,(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1503,Z6539,Z1503,Z1503⟩,(R u49 Z2597 49),Z3465⟩,⟨⟨(R u15 Z320 15),Z5359,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u102 Z1899 102),(R (R Z6949 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2792,Z3739⟩,⟨⟨(R u15 Z730 15),Z5707,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2104,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2104,Z2104⟩,(R u63 Z3025 63),(R (R Z4215 u36 36) u100 100)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5856,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2354,(R (R Z7681 u92 92) u122 122),Z2354,Z2354⟩,(R u63 Z3238 63),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5197,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2660,Z3557⟩,⟨⟨(R Z378 u24 24),(R (R Z5381 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u102 Z1961 102),Z7016,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u127 Z2837 127),Z3773⟩,⟨⟨(R u79 Z757 79),Z5751,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2150,(R (R Z7526 u24 24) u88 88),Z2150,Z2150⟩,Z3087,(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z1076,Z6039,Z1076,Z1076⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3260 127),(R Z4883 u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5247,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6695,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2699 u100 100),Z3620⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5470 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1978,(R Z7338 u92 92),Z1978,Z1978⟩,(R Z2885 u24 24),Z3847⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2241,(R (R Z7547 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3140 63),Z4648⟩,⟨⟨Z1171,(R (R Z6295 u24 24) u88 88),Z1171,Z1171⟩,⟨Z2501,(R Z7839 u122 122),Z2501,Z2501⟩,(R u127 Z3293 127),(R (R (R Z5063 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5275 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1789 u36 36),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2753,Z3680⟩,⟨⟨(R u15 Z621 15),(R Z5636 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2039,(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),Z2039,Z2039⟩,(R u49 Z2920 49),Z3880⟩,⟨⟨Z963,(R Z5821 u106 106),Z963,Z963⟩,⟨Z2318,(R (R Z7564 u24 24) u88 88),Z2318,Z2318⟩,Z3200,(R Z4765 u78 78)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R (R Z6384 u24 24) u88 88),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u113 Z2537 113),Z3328,(R (R Z5131 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5169 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1510,Z6548,Z1510,Z1510⟩,(R u113 Z2622 113),Z3501⟩,⟨⟨(R u79 Z335 79),Z5365,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u102 Z1906 102),(R (R Z6954 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u102 Z2796 102),Z3746⟩,⟨⟨(R u15 Z737 15),(R (R Z5712 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R (R Z7513 u24 24) u88 88) u94 94),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,(R u127 Z3049 127),Z4424⟩,⟨⟨Z1048,Z5865,Z1048,Z1048⟩,⟨Z2361,(R Z7691 u94 94),Z2361,Z2361⟩,(R u127 Z3248 127),Z4856⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5206,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1628 u24 24),Z6632,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2678,Z3586⟩,⟨⟨Z392,(R Z5400 u106 106),Z392,Z392⟩,⟨(R u102 Z1965 102),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 Z2847 127),Z3797⟩,⟨⟨(R u15 Z762 15),(R (R Z5763 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2191,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2191,Z2191⟩,Z3096,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨Z1096,Z6063,Z1096,Z1096⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7754,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63),(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z5257,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6765 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2707 49),Z3637⟩,⟨⟨(R u79 Z556 79),(R (R Z5588 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2007,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2007,Z2007⟩,Z2896,Z3858⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5779 u36 36) u100 100),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z2248,(R (R (R Z7551 u24 24) u88 88) u122 122),Z2248,Z2248⟩,(R u127 Z3154 127),(R Z4664 u106 106)⟩,⟨⟨(R Z1180 u88 88),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2505,(R u127 Z3297 127),(R (R (R Z5078 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨Z258,(R Z5296 u106 106),Z258,Z258⟩,⟨Z1810,(R Z6834 u94 94),Z1810,Z1810⟩,Z2766,Z3691⟩,⟨⟨(R u79 Z659 79),(R Z5656 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z7496 u24 24) u88 88) u89 89),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u113 Z2952 113),Z3886⟩,⟨⟨(R Z967 u81 81),Z5834,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2328,(R (R Z7583 u89 89) u94 94),Z2328,Z2328⟩,Z3211,(R Z4777 u106 106)⟩,⟨⟨Z1403,(R (R Z6390 u24 24) u88 88),Z1403,Z1403⟩,(R u49 Z2543 49),Z3359,(R (R (R Z5138 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5177 u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1520,Z6559,Z1520,Z1520⟩,(R u113 Z2633 113),Z3521⟩,⟨⟨(R u79 Z344 79),Z5371,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u102 Z1952 102),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2801,Z3760⟩,⟨⟨(R u79 Z744 79),(R (R Z5716 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2137,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2137,Z2137⟩,(R u127 Z3057 127),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z1057,Z5955,Z1057,Z1057⟩,⟨(R u102 Z2376 102),(R Z7700 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3252 127),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6659,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,Z2686,Z3604⟩,⟨⟨(R Z403 u88 88),Z5417,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z7312 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2855,Z3817⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5767 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2217,(R (R Z7537 u24 24) u88 88),Z2217,Z2217⟩,(R (R Z3119 u92 92) u122 122),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u82 Z1108 82),Z6079,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2475,(R Z7762 u122 122),Z2475,Z2475⟩,(R u63 Z3269 63),Z4899⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2732 113),Z3644⟩,⟨⟨(R u76 Z600 76),Z5607,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z2016,(R (R Z7404 u24 24) u88 88),Z2016,Z2016⟩,Z2906,Z3866⟩,⟨⟨Z938,(R (R Z5783 u36 36) u100 100),Z938,Z938⟩,⟨Z2274,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2274,Z2274⟩,(R u127 Z3165 127),Z4696⟩,⟨⟨(R Z1260 u26 26),(R (R Z6367 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2525 113),Z3317,(R Z5085 u78 78)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z5312,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1815 u100 100),Z6875,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2781,Z3710⟩,⟨⟨(R Z692 u10 10),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z2064,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2064,Z2064⟩,Z2977,(R Z4024 u106 106)⟩,⟨⟨Z979,(R Z5839 u106 106),Z979,Z979⟩,⟨Z2343,(R Z7646 u92 92),Z2343,Z2343⟩,(R (R Z3226 u94 94) u122 122),Z4791⟩,⟨⟨Z1452,(R (R (R Z6398 u24 24) u88 88) u122 122),Z1452,Z1452⟩,(R u49 Z2549 49),Z3395,(R Z5145 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5189 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6583,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2645,Z3536⟩,⟨⟨Z368,(R (R Z5377 u36 36) u100 100),Z368,Z368⟩,⟨(R u102 Z1957 102),(R Z6989 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z2820 63),Z3764⟩,⟨⟨(R u79 Z749 79),(R Z5736 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2142,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z2142,Z2142⟩,Z3071,Z4504⟩,⟨⟨(R Z1071 u81 81),Z5995,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7724 u94 94),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R u127 Z3256 127),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨Z153,(R Z5240 u106 106),Z153,Z153⟩,⟨Z1659,(R Z6672 u122 122),Z1659,Z1659⟩,Z2695,Z3616⟩,⟨⟨Z512,(R Z5457 u106 106),Z512,Z512⟩,⟨(R u102 Z1973 102),(R (R Z7317 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2881 u24 24),Z3830⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2236,(R (R Z7542 u24 24) u88 88),Z2236,Z2236⟩,(R (R Z3123 u92 92) u122 122),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z6095,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2479,(R Z7793 u122 122),Z2479,Z2479⟩,(R u63 Z3273 63),(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5271 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1765,(R (R Z6801 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2743 113),Z3663⟩,⟨⟨(R u76 Z609 76),(R (R Z5613 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z2028,(R (R Z7409 u24 24) u88 88),Z2028,Z2028⟩,(R Z2910 u88 88),Z3875⟩,⟨⟨Z951,(R (R Z5787 u36 36) u100 100),Z951,Z951⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R (R Z7560 u24 24) u88 88) u122 122),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3194,(R (R (R Z4758 u36 36) u78 78) u100 100)⟩,⟨⟨Z1366,(R (R Z6375 u24 24) u88 88),Z1366,Z1366⟩,(R u113 Z2530 113),Z3322,(R (R (R Z5117 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z5342 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1893 u38 38),(R (R Z6932 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2788,Z3726⟩,⟨⟨(R Z696 u10 10),(R (R Z5671 u36 36) u100 100),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z2076,(R (R (R Z7505 u24 24) u88 88) u92 92),Z2076,Z2076⟩,(R Z2989 u26 26),(R Z4172 u78 78)⟩,⟨⟨(R u82 Z999 82),(R Z5848 u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2348,(R Z7673 u92 92),Z2348,Z2348⟩,(R u63 Z3232 63),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R (R Z1495 u89 89) u94 94),(R Z6495 u94 94),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u113 Z2573 113),Z3455,(R (R (R Z5151 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5156 u36 36) u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1504,Z6542,Z1504,Z1504⟩,(R u49 Z2598 49),Z3467⟩,⟨⟨(R u79 Z328 79),Z5360,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u102 Z1900 102),(R (R Z6950 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u102 Z2793 102),Z3741⟩,⟨⟨(R u15 Z731 15),(R (R Z5709 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2107,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2107,Z2107⟩,(R u63 Z3031 63),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨Z1023,Z5858,Z1023,Z1023⟩,⟨Z2355,(R Z7682 u92 92),Z2355,Z2355⟩,(R u63 Z3241 63),Z4851⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5198 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6611,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2665,Z3561⟩,⟨⟨(R Z379 u24 24),(R Z5390 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u102 Z1962 102),(R Z7021 u122 122),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z2840 127),Z3774⟩,⟨⟨Z758,Z5752,Z758,Z758⟩,⟨Z2153,(R (R Z7527 u24 24) u88 88),Z2153,Z2153⟩,Z3091,(R (R Z4560 u36 36) u100 100)⟩,⟨⟨Z1084,Z6043,Z1084,Z1084⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7740 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127),(R Z4885 u106 106)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5248 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6706 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2700,Z3632⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5471 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z2001,(R Z7339 u92 92),Z2001,Z2001⟩,Z2886,Z3848⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R (R Z5776 u36 36) u100 100),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2242,(R (R Z7548 u24 24) u88 88),Z2242,Z2242⟩,(R u127 Z3151 127),(R Z4649 u106 106)⟩,⟨⟨(R Z1176 u88 88),Z6335,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2502,(R Z7845 u122 122),Z2502,Z2502⟩,(R u127 Z3294 127),(R (R Z5066 u78 78) u106 106)⟩⟩,⟨⟨⟨Z244,(R (R Z5276 u36 36) u100 100),Z244,Z244⟩,⟨Z1791,(R (R Z6818 u92 92) u94 94),Z1791,Z1791⟩,Z2755,Z3686⟩,⟨⟨(R u15 Z622 15),Z5652,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2040,(R (R (R Z7491 u24 24) u88 88) u89 89),Z2040,Z2040⟩,(R u49 Z2921 49),Z3881⟩,⟨⟨(R Z964 u81 81),Z5824,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2319,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2319,Z2319⟩,Z3201,Z4771⟩,⟨⟨(R Z1392 u92 92),(R (R Z6386 u24 24) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 (R Z2540 u81 81) 113),Z3351,(R Z5134 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5173 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1514,Z6551,Z1514,Z1514⟩,(R u113 Z2623 113),Z3506⟩,⟨⟨(R u79 Z340 79),(R Z5366 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1911,(R (R Z6955 u24 24) u88 88),Z1911,Z1911⟩,Z2797,Z3756⟩,⟨⟨(R u15 Z741 15),(R (R Z5713 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R (R Z7514 u24 24) u88 88) u94 94),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,(R u127 Z3050 127),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z1051,Z5869,Z1051,Z1051⟩,⟨Z2364,(R Z7692 u94 94),Z2364,Z2364⟩,(R u127 Z3249 127),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5207,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1629,Z6635,Z1629,Z1629⟩,Z2680,Z3589⟩,⟨⟨Z394,(R Z5402 u106 106),Z394,Z394⟩,⟨(R u102 Z1966 102),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z2849 127),Z3799⟩,⟨⟨(R u15 Z766 15),(R (R Z5764 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2210,(R (R Z7531 u24 24) u88 88),Z2210,Z2210⟩,Z3105,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R (R Z1098 u18 18) u24 24),Z6067,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7755,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3266 63),Z4890⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5258 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1712,Z6774,Z1712,Z1712⟩,(R u49 Z2719 49),Z3639⟩,⟨⟨(R u79 Z557 79),Z5597,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2009,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2009,Z2009⟩,Z2897,Z3860⟩,⟨⟨Z917,(R (R Z5780 u36 36) u100 100),Z917,Z917⟩,⟨Z2254,(R (R Z7552 u24 24) u88 88),Z2254,Z2254⟩,(R u127 Z3162 127),Z4676⟩,⟨⟨Z1181,(R (R Z6362 u24 24) u88 88),Z1181,Z1181⟩,(R u49 Z2515 49),(R u127 Z3298 127),(R Z5080 u78 78)⟩⟩,⟨⟨⟨Z261,(R Z5297 u106 106),Z261,Z261⟩,⟨(R Z1812 u100 100),Z6844,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2768,Z3697⟩,⟨⟨(R u79 Z660 79),Z5659,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z2058 102),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u113 Z2955 113),(R Z3946 u106 106)⟩,⟨⟨(R Z969 u81 81),Z5835,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2331,(R (R Z7638 u92 92) u94 94),Z2331,Z2331⟩,Z3217,Z4782⟩,⟨⟨Z1412,(R (R Z6391 u24 24) u88 88),Z1412,Z1412⟩,(R u49 Z2544 49),Z3380,(R Z5140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5183 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1522 u26 26),Z6563,(R Z1522 u26 26),(R Z1522 u26 26)⟩,(R u113 Z2634 113),Z3524⟩,⟨⟨(R u79 Z346 79),(R (R Z5374 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1953 102),(R (R Z6971 u92 92) u94 94),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2806,Z3761⟩,⟨⟨(R u79 Z745 79),Z5728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2138,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2138,Z2138⟩,(R u127 Z3061 127),Z4484⟩,⟨⟨Z1058,(R (R Z5974 u24 24) u88 88),Z1058,Z1058⟩,⟨Z2377,(R Z7718 u94 94),Z2377,Z2377⟩,(R u127 Z3253 127),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5235,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6663,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,Z2688,Z3613⟩,⟨⟨(R Z404 u88 88),(R (R Z5433 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u102 Z1970 102),(R (R Z7313 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2859,Z3823⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2223,(R (R Z7539 u24 24) u88 88),Z2223,Z2223⟩,(R (R Z3120 u92 92) u122 122),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u82 Z1109 82),Z6083,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2476,(R Z7765 u122 122),Z2476,Z2476⟩,(R u63 Z3270 63),Z4900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5267,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1736 u36 36),(R (R Z6796 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2733 113),Z3645⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5609 u36 36) u100 100),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z2024,(R (R Z7406 u24 24) u88 88),Z2024,Z2024⟩,(R Z2907 u88 88),Z3868⟩,⟨⟨Z941,(R (R Z5784 u36 36) u100 100),Z941,Z941⟩,⟨(R u76 Z2275 76),(R (R Z7557 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3166 127),Z4708⟩,⟨⟨Z1343,(R (R Z6370 u24 24) u88 88),Z1343,Z1343⟩,(R u113 Z2526 113),Z3318,(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u102 Z283 102),(R (R Z5317 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1817,(R Z6880 u122 122),Z1817,Z1817⟩,(R u102 Z2782 102),Z3716⟩,⟨⟨(R Z693 u10 10),(R (R Z5668 u36 36) u100 100),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u102 Z2070 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2979,(R Z4140 u78 78)⟩,⟨⟨Z980,(R Z5843 u106 106),Z980,Z980⟩,⟨Z2344,(R Z7647 u92 92),Z2344,Z2344⟩,(R Z3227 u94 94),(R Z4792 u106 106)⟩,⟨⟨Z1470,(R (R (R Z6399 u24 24) u88 88) u122 122),Z1470,Z1470⟩,(R u113 Z2568 113),Z3397,(R Z5146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5191 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6587,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2647,Z3542⟩,⟨⟨(R Z374 u24 24),(R (R Z5378 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u102 Z1958 102),(R (R Z6991 u94 94) u122 122),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z2823 63),Z3765⟩,⟨⟨(R u79 Z751 79),(R Z5737 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2144,(R (R Z7523 u24 24) u88 88),Z2144,Z2144⟩,Z3073,Z4512⟩,⟨⟨(R Z1072 u81 81),Z5999,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2401,(R (R Z7726 u94 94) u122 122),Z2401,Z2401⟩,(R u127 Z3257 127),(R Z4876 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5243,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6675,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2696 u100 100),Z3617⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1975 102),(R (R Z7318 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2882 u24 24),Z3831⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2237,(R (R Z7543 u24 24) u88 88),Z2237,Z2237⟩,Z3124,(R Z4624 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6238 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2491,(R Z7822 u122 122),Z2491,Z2491⟩,(R u63 Z3274 63),(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5272 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1786 u36 36),(R (R Z6802 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2744 113),Z3665⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z5614 u36 36) u100 100),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z2029,(R (R (R Z7410 u24 24) u88 88) u122 122),Z2029,Z2029⟩,(R Z2911 u88 88),Z3876⟩,⟨⟨Z952,(R (R Z5788 u36 36) u100 100),Z952,Z952⟩,⟨Z2295,(R (R Z7561 u24 24) u88 88),Z2295,Z2295⟩,Z3195,(R Z4760 u78 78)⟩,⟨⟨Z1367,(R (R Z6379 u24 24) u88 88),Z1367,Z1367⟩,(R u113 Z2531 113),Z3324,(R (R Z5120 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5353 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z6946 u24 24) u88 88) u89 89),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u102 Z2789 102),Z3733⟩,⟨⟨(R Z697 u10 10),(R Z5692 u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z2081 u100 100),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2990 u26 26),(R Z4176 u78 78)⟩,⟨⟨(R u82 Z1000 82),(R Z5849 u106 106),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2349,(R (R Z7677 u92 92) u122 122),Z2349,Z2349⟩,(R u63 Z3234 63),(R Z4806 u106 106)⟩,⟨⟨(R (R Z1496 u89 89) u94 94),(R Z6503 u94 94),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u113 (R u82 Z2574 82) 113),Z3456,(R (R (R Z5152 u36 36) u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20930 ok20930)
