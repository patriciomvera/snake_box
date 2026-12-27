import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599005) (lf 8560199054298754662412) (lf 57349)) (node (lf 1826977) (lf 113260637044780) (lf 1826977) (lf 1826977)) (node (lf 1423205656064000028) (lf 109958679560236) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 51132995575837) (lf 1004418176631062564) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 2885787659) (lf 3178765) (lf 101166076067876) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 756683905188560912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 116560715481146) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1004413780195098684) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3260743) (lf 7748542331546732412970) (lf 1204243)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 1008916275210747976) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 15570821224) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278484) (lf 3342701) (lf 7674737355146901635140) (lf 828750302635278484)) (node (lf 1351829) (lf 11274649640) (lf 1351829) (lf 1351829)) (node (lf 51132995624981) (lf 115461539381256) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990869) (lf 1062963868517138440) (lf 1990869) (lf 1990869)))) (node (node (node (lf 1204363) (lf 1056863) (lf 8707601874500905631764) (lf 1204363)) (node (lf 6509830169) (lf 927843788759089210) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 1135023662652096556) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 1004400584847409194) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 24740957921293) (lf 3359007) (lf 7674737337554715590692) (lf 24740957921293)) (node (lf 3825541129) (lf 9664299024) (lf 3825541129) (lf 3825541129)) (node (lf 50033081294923) (lf 14362001484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 13154902084) (lf 1876165) (lf 1876165))) (node (node (lf 46731190542357) (lf 3440975) (lf 103366441533496) (lf 46731190542357)) (node (lf 3154485289) (lf 9298167903037351002136) (lf 3154485289) (lf 3154485289)) (node (lf 44535523123217) (lf 119854284357708) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930605) (lf 9395339272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12550627475) (lf 3391869) (lf 127556503011396) (lf 12550627475)) (node (lf 135801968320663) (lf 116559507521576) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 882810539720867852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 7231862344203410636812) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 108861583835156) (lf 4630814725)) (node (lf 1351717) (lf 1597552) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 11677564974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095471648) (lf 1004423674591936554) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 85771370446980) (lf 3244331) (lf 129753378816036) (lf 85771370446980)) (node (lf 32438747488267) (lf 954842291477512208) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132727140427) (lf 119861129461846) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 1004423676470984774) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295474325) (lf 3490133) (lf 114361557975096) (lf 14295474325)) (node (lf 63225878437907) (lf 109961632350236) (lf 63225878437907) (lf 63225878437907)) (node (lf 114912858284177) (lf 8265123247394833252438) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040943823) (lf 882798990016725000) (lf 16040943823) (lf 16040943823))) (node (node (lf 86322065875085) (lf 89619861962768) (lf 8117504252211544850506) (lf 86322065875085)) (node (lf 101717107875993) (lf 837765192095219756) (lf 101717107875993) (lf 101717107875993)) (node (lf 104576584825608357357961242) (lf 1004396185324437524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988264484920) (lf 8117333081340843999244) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13355835527) (lf 141304157634784) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 56628540137479) (lf 113260637323342) (lf 56628540137479) (lf 56628540137479)) (node (lf 127008023109831) (lf 116560447045686) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 1062972119552196658) (lf 942187) (lf 942187))) (node (node (lf 13892968591) (lf 3277113) (lf 6936804527508742930474) (lf 13892968591)) (node (lf 3020251149) (lf 8043483061248158040088) (lf 3020251149) (lf 3020251149)) (node (lf 51132458639373) (lf 1008916274136842312) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 13959422032) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282159239) (lf 3440993) (lf 8707746011679214305340) (lf 12282159239)) (node (lf 1515699) (lf 981870486714155036) (lf 1515699) (lf 1515699)) (node (lf 102158438020456222074355730) (lf 105013292728328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 1062952873400696840) (lf 8255332403) (lf 8255332403))) (node (node (lf 8117414155484147122316) (lf 963859940924637212) (lf 129757136912476) (lf 8117414155484147122316)) (node (lf 138001394393259) (lf 13422362668) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817037) (lf 990873288258060308) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 103363488743436) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 90119) (lf 139105067049149) (lf 8707800028486463782924) (lf 90119)) (node (lf 1826971) (lf 10939662380) (lf 1826971) (lf 1826971)) (node (lf 16980091037) (lf 116553870311468) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 990896932388569124) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9597722763) (lf 3178773) (lf 7305757420083579682852) (lf 9597722763)) (node (lf 22542605918217) (lf 900799095143497744) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 138550948364346) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258181) (lf 990895278490615868) (lf 7047258181) (lf 7047258181))) (node (node (lf 5570453523) (lf 3457353) (lf 8560226092389193351210) (lf 5570453523)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 981897974504865868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 15838576735) (lf 16040943819) (lf 16040943819))) (node (node (lf 101165808427158) (lf 3457393) (lf 7674755369545411149892) (lf 101165808427158)) (node (lf 65424767508531) (lf 954855485616783400) (lf 65424767508531) (lf 65424767508531)) (node (lf 1531274456545771540) (lf 1826824) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16711983317) (lf 15570108424) (lf 16711983317) (lf 16711983317)))) (node (node (node (lf 1597587) (lf 974943) (lf 8560054943508725055508) (lf 1597587)) (node (lf 15100813469) (lf 1335372) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 119854284357676) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 882798991828877354) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3178789) (lf 7748542328248197529636) (lf 42334217805837)) (node (lf 101716168335525) (lf 119856431841296) (lf 101716168335525) (lf 101716168335525)) (node (lf 99739700883462732043010058) (lf 16643981388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986815079) (lf 1004423676336767044) (lf 7986815079) (lf 7986815079))) (node (node (lf 10182981046450943836164) (lf 3178833) (lf 7748515317645549535288) (lf 10182981046450943836164)) (node (lf 7583686673) (lf 7822176177757792567324) (lf 7583686673) (lf 7583686673)) (node (lf 53331750395977) (lf 1135030259721961548) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 1044916484389896200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14698373275) (lf 3539325) (lf 111063962566726) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 11275206696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 909832137485139980) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 90169349013516) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 1958079) (lf 8117504222524730900500) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 109962102145096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834058006599) (lf 123156980039726) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474209) (lf 1004406082942500914) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 3154239499) (lf 3359023) (lf 8707628905994274553894) (lf 3154239499)) (node (lf 90068884532266470469812234) (lf 8265069165716397735952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 123159932829786) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500755017) (lf 1004417079669555274) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1677910035) (lf 3473751) (lf 115461069619256) (lf 1677910035)) (node (lf 11289920815357025861650) (lf 123155772080156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322158224) (lf 1117010363386036310) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040714415) (lf 1044928579017981960) (lf 16040714415) (lf 16040714415))) (node (node (lf 88521223348365) (lf 1008895936393117712) (lf 127556905664586) (lf 88521223348365)) (node (lf 16711622825) (lf 1008901980485435436) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 1004410478975811604) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130745) (lf 6936804511016068513804) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 891803995751956615) (lf 3219847) (lf 7231889378995314442276) (lf 891803995751956615)) (node (lf 88859811120682653817520134) (lf 117658683834454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 136351656640566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 909832140437930040) (lf 1925349) (lf 1925349))) (node (node (lf 1140957193) (lf 3309885) (lf 7453331375972059414570) (lf 1140957193)) (node (lf 59926403964965) (lf 92369177608216) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 8043708267617806041160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 14094426194) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1253401) (lf 3539297) (lf 111063291478076) (lf 1253401)) (node (lf 12013838485) (lf 8043735265026314502172) (lf 12013838485) (lf 12013838485)) (node (lf 133605361361107) (lf 90166329114632) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990867) (lf 1044942872669356040) (lf 1990867) (lf 1990867))) (node (node (lf 270351) (lf 13087604776) (lf 270351) (lf 270351)) (node (lf 9224227824150620029098) (lf 14362001452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 860280998322323492) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 7453367388276404027404) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 1106053) (lf 141304224653501) (lf 8707854071681992327180) (lf 1106053)) (node (lf 1564815) (lf 1008901984982138926) (lf 1564815) (lf 1564815)) (node (lf 516151) (lf 136347495530540) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 1044925280483532836) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 11476787339) (lf 3375385) (lf 8560136017098110894116) (lf 11476787339)) (node (lf 31338833174537) (lf 1008885487811002384) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 117661166649416) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 891820491177246788) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3260747) (lf 8707908131370195288106) (lf 14161191059)) (node (lf 131403384971431) (lf 138548666662936) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 981901273039798348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1062977068226936936) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959660571) (lf 3375481) (lf 8707773037675025088580) (lf 3959660571)) (node (lf 93696104730989123407757334) (lf 1134999473395957800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 127550328922120) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072805) (lf 1062977062656868360) (lf 2072805) (lf 2072805)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 103364025614356) (lf 1409359877)) (node (lf 303139) (lf 14228676692) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 136347495825452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 1004413778987139114) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136196747268) (lf 3309861) (lf 114360215797796) (lf 81000834017453136196747268)) (node (lf 101166412513444) (lf 138548129792016) (lf 101166412513444) (lf 101166412513444)) (node (lf 129207314800843) (lf 119860592590926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927463) (lf 1062957271447494724) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 3162451) (lf 8707746009480191049784) (lf 117108525670547)) (node (lf 7583637521) (lf 95667980976156) (lf 7583637521) (lf 7583637521)) (node (lf 53331750395921) (lf 8265105228598277226574) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906717924) (lf 846766893925957640) (lf 15906717924) (lf 15906717924))) (node (node (lf 51129237020685) (lf 3441023) (lf 8707800060372300988486) (lf 51129237020685)) (node (lf 66524279136297) (lf 954855485617045544) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 12818939916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 8117315066942334484492) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 8658067569) (lf 120956211920916) (lf 1105927)) (node (lf 15369281669) (lf 116559171977292) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 900815590502498350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746397716005126304) (lf 909832140035276850) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9731956875) (lf 3195187) (lf 8117414160427787976742) (lf 9731956875)) (node (lf 129205167022219) (lf 8265105194513416765456) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 136354475212896) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 13556768842) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838659603) (lf 3391835) (lf 129754720993336) (lf 5838659603)) (node (lf 12550824083) (lf 900805692481929244) (lf 12550824083) (lf 12550824083)) (node (lf 123159329702032) (lf 1117012562409291866) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584194665) (lf 12348489736) (lf 7584194665) (lf 7584194665))) (node (node (lf 103914386137229) (lf 10939990040) (lf 120960238452816) (lf 103914386137229)) (node (lf 1531963) (lf 900819985864507436) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 909808494965243924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016057) (lf 7674674273965792755724) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 93469494558756) (lf 22541666230281)) (node (lf 100616656707719) (lf 684626311150501904) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 981884780365316150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 990896933730746424) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3195205) (lf 8707709972986590625834) (lf 114908697059469)) (node (lf 4094009381) (lf 927825091356885016) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465414) (lf 8265096218100487585864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117020816129196200) (lf 1004423677276291154) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 31337759285257) (lf 3309923) (lf 8117504244514963456060) (lf 31337759285257)) (node (lf 12685090965) (lf 8265105201110486532124) (lf 12685090965) (lf 12685090965)) (node (lf 133605092909203) (lf 105015977410568) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1044943972181000200) (lf 16846315731) (lf 16846315731))) (node (node (lf 778267) (lf 107214597963820) (lf 778267) (lf 778267)) (node (lf 1548349) (lf 16643981356) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 882810541331480612) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1597573) (lf 16980353213) (lf 7748371182666264117268) (lf 1597573)) (node (lf 2214830105) (lf 927841589735833654) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 1135020364117164076) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 882796792805621798) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13624500363) (lf 3391773) (lf 7748515306650433257508) (lf 13624500363)) (node (lf 7046766629) (lf 95667175669776) (lf 7046766629) (lf 7046766629)) (node (lf 127556839325892) (lf 136352864600136) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241445) (lf 936856481008582724) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161240211) (lf 3457357) (lf 7231970454783723536440) (lf 14161240211)) (node (lf 1071961176664260774) (lf 981868287690899480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 981902372551442508) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722712141) (lf 828739301008310280) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10537361555) (lf 3506553) (lf 8707800059272789360708) (lf 10537361555)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 860280996711710732) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 7674728321559367811092) (lf 2483134469)) (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 819750794793762862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 11409285162) (lf 1843297) (lf 1843297))) (node (node (lf 702640716170477700) (lf 3227943) (lf 8117513238520078680100) (lf 702640716170477700)) (node (lf 127555698237606) (lf 8043681215233716191248) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 123159530176596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 13289119814) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3293523) (lf 7674755362948341383224) (lf 10268876933)) (node (lf 1369155862459121680) (lf 819740899189112860) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 62127843385361) (lf 1117005965339525198) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 1062939679260966920) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736280084) (lf 9663963152) (lf 129755660517446) (lf 85837127663781805736280084)) (node (lf 1405189058262908968) (lf 8265123222106065813544) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9076798001593970114710) (lf 1062926485121916940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 6936741460621285212172) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2617368583) (lf 8657969249) (lf 8707854076080038838292) (lf 2617368583)) (node (lf 25841275035655) (lf 10939662412) (lf 25841275035655) (lf 25841275035655)) (node (lf 127007486189767) (lf 7822257256844736544822) (lf 127007486189767) (lf 127007486189767)) (node (lf 942181) (lf 14966734898) (lf 942181) (lf 942181))) (node (node (lf 11745222795) (lf 3359031) (lf 8707755006783841157158) (lf 11745222795)) (node (lf 1053944578863022218) (lf 9150566924451595370512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625501773) (lf 138555109113976) (lf 59929625501773) (lf 59929625501773)) (node (lf 108807751456828358694338600) (lf 1044946171204460618) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282175639) (lf 3277149) (lf 7674728343549600366652) (lf 12282175639)) (node (lf 133603213598867) (lf 8265042150715703230492) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618214931) (lf 1826879) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 909830483788398600) (lf 1990771) (lf 1990771))) (node (node (lf 6936696433977169445004) (lf 13087506460) (lf 8707908152260916215888) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 1135007169977434156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 12819005460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 8707691942095406694412) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 7231952429390097743908) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 85771570872336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 1116992771199991862) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 882810542942093372) (lf 1990891) (lf 1990891))) (node (node (lf 114358941237388) (lf 3342661) (lf 8707746001783609655338) (lf 114358941237388)) (node (lf 7315365933) (lf 95667712540696) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967755) (lf 8265123239698251857992) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330428900450345598984) (lf 3309929) (lf 127555966140476) (lf 10330428900450345598984)) (node (lf 1515669) (lf 9150593952646429409308) (lf 1515669) (lf 1515669)) (node (lf 8929206032956583854226) (lf 108864469516296) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712098005) (lf 1062960569982205960) (lf 16712098005) (lf 16712098005))) (node (node (lf 1319067) (lf 1597484) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 954873077803057196) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057741) (lf 909832139095752740) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227422780) (lf 7674755338759085572108) (lf 14020102025499227422780) (lf 14020102025499227422780)))))) (node (node (node (node (node (lf 90117) (lf 16980598973) (lf 8707773006888699510796) (lf 90117)) (node (lf 1269911) (lf 113262784528428) (lf 1269911) (lf 1269911)) (node (lf 12685107357) (lf 1117002666804314156) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 12819136548) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 5033271307) (lf 3260685) (lf 8560118002699601379364) (lf 5033271307)) (node (lf 1384489) (lf 92368640737296) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023300) (lf 123157785346106) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8929278100447367282850) (lf 1004418178241675324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422724115) (lf 3293511) (lf 111062083518506) (lf 3422724115)) (node (lf 59927477723149) (lf 10201169944) (lf 59927477723149) (lf 59927477723149)) (node (lf 113813078204559) (lf 1117002666804641864) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 15570108511) (lf 16846266603) (lf 16846266603))) (node (node (lf 87971199107220) (lf 3285391) (lf 108864805060676) (lf 87971199107220)) (node (lf 846777896962130068) (lf 900812289283031080) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 46734814781461) (lf 115455096930312) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582629) (lf 14093533192) (lf 16980582629) (lf 16980582629)))) (node (node (node (lf 1335435) (lf 1007735) (lf 8117315071340380995604) (lf 1335435)) (node (lf 6509830161) (lf 963872585778118714) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 1008923970718318636) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 860288695306485802) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 42333143965709) (lf 3408159) (lf 108862657576996) (lf 42333143965709)) (node (lf 7046897705) (lf 113259361976336) (lf 7046897705) (lf 7046897705)) (node (lf 43435877294091) (lf 14630469708) (lf 43435877294091) (lf 43435877294091)) (node (lf 1876133) (lf 13154115652) (lf 1876133) (lf 1876133))) (node (node (lf 46730922074117) (lf 3457359) (lf 8707709980683172020280) (lf 46730922074117)) (node (lf 3154485265) (lf 756690502258327580) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192783) (lf 1117012562409111628) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 1044912086343319560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14698111123) (lf 3416479) (lf 129755526299716) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 117659019165736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7305649320498383061004) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000375941) (lf 2023647) (lf 7674755343157132083220) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 16644333688) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670170696942895236) (lf 113261375242286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12987084341976450596896) (lf 1044940128319766570) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 85771571798148) (lf 3260715) (lf 8707854084876131860516) (lf 85771571798148)) (node (lf 90067113590792198824411146) (lf 981863889644388368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162635) (lf 123159664394326) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266164902) (lf 1044943972181205062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3359063) (lf 8117504242315940200504) (lf 14295408773)) (node (lf 11289668611578869858322) (lf 10469605404) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573265) (lf 9150566962934502342742) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 936842186350477320) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506572230805) (lf 927831143100301328) (lf 8560226109981379395658) (lf 121506572230805)) (node (lf 136901614297257) (lf 11677319212) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 8560054939110678544396) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 8707610890496253411364) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 1008922875703066708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093634) (lf 119858981978166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942115) (lf 882810542673657912) (lf 942115) (lf 942115))) (node (node (lf 7600842263877932630150) (lf 3359035) (lf 101166478721066) (lf 7600842263877932630150)) (node (lf 7315234859) (lf 8264843990133075312664) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 109958679593032) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 14966980688) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3473761) (lf 108864268189756) (lf 14429642887)) (node (lf 12685041829) (lf 1008892084881031196) (lf 12685041829) (lf 12685041829)) (node (lf 120410953392339) (lf 81370235961352) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 891820483057057800) (lf 7718199347) (lf 7718199347))) (node (node (lf 8117414157133615890572) (lf 1008895937198424092) (lf 129757942218856) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 622636) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 1044940126843371540) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 8117414146134136815628) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155659) (lf 17249050861) (lf 120955675049996) (lf 155659)) (node (lf 1237135) (lf 7516741676) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 119852807847980) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218715) (lf 990882084351082532) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 10403029131) (lf 3277077) (lf 7453331372673524531236) (lf 10403029131)) (node (lf 3825541159) (lf 79169937834000) (lf 3825541159) (lf 3825541159)) (node (lf 114912455614661) (lf 13422395464) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1004423675799896124) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3162443) (lf 8707800044979138199594) (lf 10134659219)) (node (lf 3154468879) (lf 123155503644696) (lf 3154468879) (lf 3154468879)) (node (lf 8191291231262545068174) (lf 1008919572671742028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 15839518828) (lf 16040943787) (lf 16040943787))) (node (node (lf 101165808427156) (lf 3482023) (lf 111063828348996) (lf 101165808427156)) (node (lf 31339772698647) (lf 963862685005742120) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531274456545656852) (lf 120959097602056) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2040037) (lf 15838576648) (lf 2040037) (lf 2040037)))) (node (node (node (lf 7158066364012550996100) (lf 909407) (lf 8707628896098669903892) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 1597516) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 1135026961187029036) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 1004410480452206634) (lf 778331) (lf 778331))) (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 111061680865316) (lf 80999653353768227677749252)) (node (lf 128104447402149) (lf 123154966773776) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 16912449612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 1044942878508122180) (lf 7047274567) (lf 7047274567))) (node (node (lf 10182981046451145187332) (lf 3211601) (lf 107764488110136) (lf 10182981046451145187332)) (node (lf 3020234769) (lf 10469343260) (lf 3020234769) (lf 3020234769)) (node (lf 62127843418185) (lf 136347495825484) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824868412175078228012) (lf 1062930883167813640) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 8707773038774536716358) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 136350717116456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1004417075508805644) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8560027917512914272268) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 9445859000902036996286) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 981894680869027912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 11677859886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564942032) (lf 882810542271004722) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5301723147) (lf 3178801) (lf 101166210285606) (lf 5301723147)) (node (lf 102816082649227) (lf 927820695592353808) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 14630649946) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 945866978798223434) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677910023) (lf 3490135) (lf 8117513249515194957880) (lf 1677910023)) (node (lf 12550856883) (lf 10469900316) (lf 12550856883) (lf 12550856883)) (node (lf 114912791167120) (lf 1135024762163953750) (lf 114912791167120) (lf 114912791167120)) (node (lf 1076488969238724782) (lf 1062942977795899400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506840682645) (lf 89619862257680) (lf 129755928952906) (lf 121506840682645)) (node (lf 16711622809) (lf 95665028186156) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 891817739512496148) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 7231952416195958210572) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 7305676355290286866468) (lf 13745036271623)) (node (lf 100617059377319) (lf 1008926174237950042) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 138550679928886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990885) (lf 12819300408) (lf 1990885) (lf 1990885))) (node (node (lf 44531361882121) (lf 3350935) (lf 7674692304856976687146) (lf 44531361882121)) (node (lf 33538124898317) (lf 756688307798474776) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114897932) (lf 8265069196502723313736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425576) (lf 14093639762) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 31337759301653) (lf 3162467) (lf 8117477222917199183932) (lf 31337759301653)) (node (lf 1466533) (lf 8265096193911231774748) (lf 1466533) (lf 1466533)) (node (lf 120410819158163) (lf 105014769303560) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990835) (lf 1062957271447273480) (lf 1990835) (lf 1990835))) (node (node (lf 778273) (lf 92369916100648) (lf 778273) (lf 778273)) (node (lf 9224227824150620029082) (lf 14630469676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 860285396368900132) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 7674728317161321299980) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 141304224522429) (lf 8707908114877520871436) (lf 1138821)) (node (lf 1826959) (lf 12215148598) (lf 1826959) (lf 1826959)) (node (lf 516143) (lf 138546787221548) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 1062954526426628132) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 13624270987) (lf 3424537) (lf 8707709969688055742500) (lf 13624270987)) (node (lf 57727112241161) (lf 79172353753104) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 119860189937736) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906709733) (lf 891820484734795844) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3342667) (lf 7305757427780161077298) (lf 12013723795)) (node (lf 131403384971407) (lf 900803493458673688) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1008922871206674508) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1062977062656868447) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6107144219) (lf 3408249) (lf 114362363281476) (lf 6107144219)) (node (lf 93696104730988573316399126) (lf 95668786282536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916741) (lf 860268902083624972) (lf 14295916741) (lf 14295916741)) (node (lf 2072789) (lf 6272559594774731063308) (lf 2072789) (lf 2072789)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 8560136008302017871892) (lf 2483101701)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 138546787516460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827035) (lf 945849386612178986) (lf 1827035) (lf 1827035))) (node (node (lf 81000834017453136398098436) (lf 3326245) (lf 8560226089090658467876) (lf 81000834017453136398098436)) (node (lf 1044936279962468516) (lf 900799095412162576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410416439435) (lf 123159127523406) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375))) (node (node (lf 14295408787) (lf 3195219) (lf 7674737348549831868472) (lf 14295408787)) (node (lf 1369119578441187344) (lf 783712102170083356) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 62127843418129) (lf 8265123242996786741326) (lf 62127843418129) (lf 62127843418129)) (node (lf 16913375466) (lf 936838887815544840) (lf 16913375466) (lf 16913375466))) (node (node (lf 51131384569877) (lf 3473791) (lf 115462009143366) (lf 51131384569877)) (node (lf 66524279136281) (lf 92366493548584) (lf 66524279136281) (lf 66524279136281)) (node (lf 999917328870719638) (lf 9396019212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 8560036924712169029644) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1006706695) (lf 8658067553) (lf 127553281785876) (lf 1006706695)) (node (lf 1026913085091496068) (lf 117658683621452) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 9298140893534214635566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564843680) (lf 945860937054306354) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9731956871) (lf 3227955) (lf 8707709970787567370278) (lf 9731956871)) (node (lf 837765199679471754) (lf 9298122862643030704144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 138553498501216) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129453998121) (lf 14966931530) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5838921751) (lf 3490139) (lf 8707854095871248138296) (lf 5838921751)) (node (lf 16308986035) (lf 7600959364060951412764) (lf 16308986035) (lf 16308986035)) (node (lf 1728595) (lf 1135030259722092640) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 1044936275599491080) (lf 7584194641) (lf 7584194641))) (node (node (lf 121506572181645) (lf 13087473688) (lf 127557308317776) (lf 121506572181645)) (node (lf 33539064487979) (lf 954863182198259756) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 936853735786283028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 101164465455116) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 40133852274697) (lf 3326211) (lf 8560054952304818077732) (lf 40133852274697)) (node (lf 127005875314855) (lf 83572547584016) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1044940129259290680) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817677) (lf 3227973) (lf 7674728333653995716650) (lf 114909770817677)) (node (lf 3020201997) (lf 954846689523761176) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465358) (lf 954873079682203720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020815994978472) (lf 1044950575089516626) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10330320810210796666888) (lf 3342691) (lf 8560226102284798001212) (lf 10330320810210796666888)) (node (lf 1548473) (lf 963856089681149980) (lf 1548473) (lf 1548473)) (node (lf 8929206034056162730178) (lf 107764957872136) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 1062958370958917640) (lf 16846315699) (lf 16846315699))) (node (node (lf 188431) (lf 360483) (lf 188431) (lf 188431)) (node (lf 33539064438813) (lf 16912449580) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767885) (lf 882795693293994020) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 8707745985290935238668) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 139104127525053) (lf 90169885884436) (lf 1138823)) (node (lf 2214830097) (lf 954863187500105782) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 1008922871206674476) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 12819152934) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 7453250302387237781643) (lf 3473693) (lf 107763145932836) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 100065222246416) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112518) (lf 138551887888456) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941733) (lf 1004417079266902084) (lf 1941733) (lf 1941733))) (node (node (lf 14161436819) (lf 3490125) (lf 7305757431078695960632) (lf 14161436819)) (node (lf 1071961176664260750) (lf 8265069170114444247064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523155985) (lf 1008923970718318668) (lf 44535523155985) (lf 44535523155985)) (node (lf 59930564993069) (lf 846753699786227720) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10537361547) (lf 3187075) (lf 8117513256112264724548) (lf 10537361547)) (node (lf 135802102669479) (lf 109962437656616) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 860285394758287372) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 6272631652368769122316) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 107762072190996) (lf 4630618117)) (node (lf 1368227) (lf 917539) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 7822239238048180518958) (lf 117111478853765) (lf 117111478853765)) (node (lf 12987084341976450695248) (lf 14966669354) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 702640716170477700) (lf 3309863) (lf 8707809048879858073636) (lf 702640716170477700)) (node (lf 127555698237604) (lf 8265042144118633463824) (lf 127555698237604) (lf 127555698237604)) (node (lf 1053962173196812426) (lf 14227996756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 13288333382) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295441557) (lf 3342675) (lf 111063023042616) (lf 14295441557)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 963886876006727764) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 11140382728) (lf 7584211023) (lf 7584211023))) (node (node (lf 85837127663781805736280076) (lf 10939924496) (lf 8707854103567829532742) (lf 85837127663781805736280076)) (node (lf 12416639145) (lf 981877085260431400) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 860277698713649172) (lf 1794139) (lf 1794139)) (node (lf 1693423836756623464) (lf 7305676342096147333132) (lf 1693423836756623464) (lf 1693423836756623464)))) (node (node (node (lf 2617434119) (lf 17249050873) (lf 8707908119275567382548) (lf 2617434119)) (node (lf 30239724199943) (lf 954876381639639118) (lf 30239724199943) (lf 30239724199943)) (node (lf 113812943986823) (lf 109963377180726) (lf 113812943986823) (lf 113812943986823)) (node (lf 827427) (lf 990896933328093234) (lf 827427) (lf 827427))) (node (node (lf 13892706443) (lf 3424567) (lf 7748542329347709157414) (lf 13892706443)) (node (lf 8633913991695749628042) (lf 1008885488885170192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 927851479636213832) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915977) (lf 1062960569982378058) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429659287) (lf 3318163) (lf 107764756545596) (lf 14429659287)) (node (lf 8929061901273685835922) (lf 927827290380402716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 1564767) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 936852081955274760) (lf 7986896979) (lf 7986896979))) (node (node (lf 8117288054694580748428) (lf 89620667269148) (lf 127557442535506) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 12482723884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 9932890132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79791760605869319544422404) (lf 3260681) (lf 7305739405685070168100) (lf 79791760605869319544422404)) (node (lf 8486322024707362447522) (lf 7895909104260166680592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 109963645616186) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1004410481660166204) (lf 1925315) (lf 1925315))) (node (node (lf 936836693155233932) (lf 3162439) (lf 7674737340853250474026) (lf 936836693155233932)) (node (lf 7315234829) (lf 100065759117336) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 981894677446475848) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 14765514844) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330428900450345582600) (lf 3342697) (lf 129754989428796) (lf 10330428900450345582600)) (node (lf 12684927125) (lf 1116978477548830748) (lf 12684927125) (lf 12684927125)) (node (lf 8929206034056095482002) (lf 108858027065352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2040051) (lf 13959299080) (lf 2040051) (lf 2040051))) (node (node (lf 1319063) (lf 109964249595948) (lf 1319063) (lf 1319063)) (node (lf 1423171021246398492) (lf 963880277192015916) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 53332555702301) (lf 909817291058266148) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672121417788) (lf 7748542315054057996300) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 155653) (lf 139105067180253) (lf 114358605185036) (lf 155653)) (node (lf 1269903) (lf 117660831105068) (lf 1269903) (lf 1269903)) (node (lf 16980091067) (lf 1135017065582231596) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 11006631972) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 2885902347) (lf 3293453) (lf 8707691955289546227748) (lf 2885902347)) (node (lf 2751782949) (lf 756683909751963664) (lf 2751782949) (lf 2751782949)) (node (lf 12101424440460528091144) (lf 12483166266) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1876069) (lf 12819333180) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 3342663) (lf 8560199070791429079082) (lf 5570207763)) (node (lf 90673421238057828838834188) (lf 113259898847256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532717199) (lf 1135017065582559304) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 15571083368) (lf 15906726091) (lf 15906726091))) (node (node (lf 828750302635278484) (lf 3375473) (lf 8560181070686570725444) (lf 828750302635278484)) (node (lf 1499191) (lf 92364077367336) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1564680) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582613) (lf 990907372917112840) (lf 16980582613) (lf 16980582613)))) (node (node (node (lf 1597579) (lf 1007711) (lf 6936741465019331723284) (lf 1597579)) (node (lf 10805813401) (lf 13423108168) (lf 10805813401) (lf 10805813401)) (node (lf 1630403) (lf 117655261069356) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 860290894329774122) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 42334217707533) (lf 3490079) (lf 8560181053094384680996) (lf 42334217707533)) (node (lf 7046766601) (lf 116557896908816) (lf 7046766601) (lf 7046766601)) (node (lf 50033081278475) (lf 15033172044) (lf 50033081278475) (lf 50033081278475)) (node (lf 15369543845) (lf 14966882372) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182728842672787832836) (lf 3490127) (lf 7453367412465659838520) (lf 10182728842672787832836)) (node (lf 7583686701) (lf 92369446043676) (lf 7583686701) (lf 7583686701)) (node (lf 53331750412305) (lf 1135026961187029068) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792233005) (lf 1062926485121237000) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627467) (lf 3473789) (lf 8707854102468317904964) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 119858042454056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 891817738975625228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 7453223273088327909388) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 11074117765) (lf 2023615) (lf 111060607123476) (lf 11074117765)) (node (lf 10773348923201055662114) (lf 16644595832) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1026937276495052932) (lf 116559910174766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345474257) (lf 860288695843356722) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3391789) (lf 8707908128071660404772) (lf 1171471)) (node (lf 90068884532267570048622626) (lf 1008885487811264528) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535388921869) (lf 14362214486) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 1062958370958917695) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 3408215) (lf 8560226100085774745656) (lf 7822122132367603810436)) (node (lf 11289920815357227327522) (lf 113260167282716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085524113) (lf 1008923971792142422) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 11408850952) (lf 16040911055) (lf 16040911055))) (node (node (lf 103914386186381) (lf 954852740864573456) (lf 8707800062571324244042) (lf 103914386186381)) (node (lf 136901614297241) (lf 900815587817930796) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 860290892853379092) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693423836756508728) (lf 8707628891700623392780) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 6789167521225479897124) (lf 13355901063)) (node (lf 88859811120685952419553314) (lf 1008923975214694486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7896134315035445444742) (lf 123157516910646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 106994141370981130044981282) (lf 1004410481391730744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3506491) (lf 8707691958588081111082) (lf 1187857)) (node (lf 33538124898341) (lf 9297861658262689251352) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625468941) (lf 1117002666804346952) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108474212521) (lf 1062963868517261392) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429905047) (lf 3490145) (lf 8707755018878469062716) (lf 14429905047)) (node (lf 12685041813) (lf 1134992876326453276) (lf 12685041813) (lf 12685041813)) (node (lf 133605092925651) (lf 122605478772744) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023667) (lf 936856480001851400) (lf 2023667) (lf 2023667))) (node (node (lf 270363) (lf 92369915838504) (lf 270363) (lf 270363)) (node (lf 138001260044443) (lf 13825065004) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 1062954525352886292) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8560136003903971360780) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 548875) (lf 17249050845) (lf 127552744914956) (lf 548875)) (node (lf 1564823) (lf 11678277678) (lf 1564823) (lf 1564823)) (node (lf 1564735) (lf 123151745384492) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 1004423674189283364) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 11476770955) (lf 3293461) (lf 7674692301558441803812) (lf 11476770955)) (node (lf 2751782921) (lf 927820693310373904) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 113263120072776) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1044940129527726140) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3195211) (lf 127554758180906) (lf 10403094675)) (node (lf 91277957943849737030778894) (lf 10201464856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 113257214492748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250187) (lf 1062970465587028060) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269787) (lf 3506545) (lf 8117477227315245695044) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 1008898681950535720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 120952655151112) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040021) (lf 1044956066809085960) (lf 2040021) (lf 2040021)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 101165002326036) (lf 1089541)) (node (lf 15100813465) (lf 13825761358) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 123152819290156) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 891817740988891178) (lf 778327) (lf 778327))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 8117477209723059650596) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 9664593936) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233316286277107722) (lf 116562057658446) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 3244369) (lf 8117450199120411656248) (lf 10268876947)) (node (lf 7583670313) (lf 1008892084880769052) (lf 7583670313) (lf 7583670313)) (node (lf 44535388905489) (lf 8265096221399022469198) (lf 44535388905489) (lf 44535388905489)) (node (lf 138554371817700) (lf 765702099425329160) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1286173) (lf 3383707) (lf 114362497499206) (lf 1286173)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 945860934504169484) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 8707601870102859120652) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 2105473) (lf 8707800032884510294036) (lf 13221798021)) (node (lf 11342749829) (lf 1008916278633300040) (lf 11342749829) (lf 11342749829)) (node (lf 47834057990151) (lf 136351119769646) (lf 47834057990151) (lf 47834057990151)) (node (lf 1013431976714698912) (lf 1004410480989077554) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5301723143) (lf 3244337) (lf 8707691956389057855526) (lf 5301723143)) (node (lf 129205167055019) (lf 7896161305839299887120) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 136354072559706) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500738633) (lf 1004418179181199434) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3691192343) (lf 3539287) (lf 120958627840056) (lf 3691192343)) (node (lf 12282388627) (lf 136349911810076) (lf 12282388627) (lf 12282388627)) (node (lf 123159329751184) (lf 1008926170815397978) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211049) (lf 909828284765110280) (lf 7584211049) (lf 7584211049))) (node (node (lf 103914654638221) (lf 89620398571544) (lf 8707854105766852788298) (lf 103914654638221)) (node (lf 136901614182553) (lf 1116988373152940076) (lf 136901614182553) (lf 136901614182553)) (node (lf 121510733373595) (lf 1004411578487455764) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 7305739392490930634764) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 7453250307880231714852) (lf 40133852209159)) (node (lf 96218610196615) (lf 1008926176385433690) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 900819986133090358) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 12348809272) (lf 1876163) (lf 1876163))) (node (node (lf 5435957261) (lf 3547567) (lf 103365502009386) (lf 5435957261)) (node (lf 59927477723179) (lf 10200907800) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 927851481917931592) (lf 1695823) (lf 1695823)) (node (lf 1049465172316979368) (lf 14966997074) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759301641) (lf 3195235) (lf 8707773033276978577468) (lf 31337759301641)) (node (lf 1466517) (lf 9298113862040845713436) (lf 1466517) (lf 1466517)) (node (lf 133605361377491) (lf 105015306240008) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 936857579513495560) (lf 16577880275) (lf 16577880275))) (node (node (lf 221207) (lf 100059182366755) (lf 221207) (lf 221207)) (node (lf 9224227824150619963546) (lf 15033172012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1004400584444756004) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 107761535320076) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 6936714443421567451156) (lf 1204357)) (node (lf 8191210140627507527822) (lf 13087719478) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 1008919572671741996) (lf 1564859) (lf 1564859)) (node (lf 123709890928797) (lf 1062939679261450276) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 11476885643) (lf 3490073) (lf 7453367401470543560740) (lf 11476885643)) (node (lf 3825541157) (lf 1116971880478507024) (lf 3825541157) (lf 3825541157)) (node (lf 114362699792580) (lf 123158724870216) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908965) (lf 909834883244310596) (lf 1908965) (lf 1908965))) (node (node (lf 14161207443) (lf 3375437) (lf 114361155321906) (lf 14161207443)) (node (lf 131403384938639) (lf 7822320290746845429784) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 116555749425228) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 738667307118723080) (lf 1941613) (lf 1941613))) (node (node (lf 3959644179) (lf 3424633) (lf 8117504248913009967172) (lf 3959644179)) (node (lf 101717107957927) (lf 7379481348182792060968) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 860277698176778252) (lf 117112149942421) (lf 117112149942421)) (node (lf 1876181) (lf 81373255860236) (lf 1876181) (lf 1876181)))) (node (node (node (lf 4630585349) (lf 2105567) (lf 8707709960891962720276) (lf 4630585349)) (node (lf 352291) (lf 14631329882) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1135043453861691436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1004418177033715754) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720907) (lf 3162407) (lf 8707800041680603316260) (lf 86321394720907)) (node (lf 127554691580068) (lf 7600959357463881646096) (lf 127554691580068) (lf 127554691580068)) (node (lf 1053962173398212802) (lf 13825343566) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 909835989198389318) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537345173) (lf 3227987) (lf 108863999754296) (lf 10537345173)) (node (lf 1369155862459154472) (lf 9297942725255005323292) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 62128917192777) (lf 981897975981359182) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554371817700) (lf 11006148616) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 51131384569869) (lf 3506559) (lf 120959567364166) (lf 51131384569869)) (node (lf 66524279021593) (lf 1134999473396219944) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108007568553951382) (lf 14966423564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 8707610877302113878028) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 8658034801) (lf 129752305074196) (lf 2617319431)) (node (lf 1368103) (lf 119857706909772) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 102266795671606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 12819251250) (lf 843877) (lf 843877))) (node (node (lf 11745239183) (lf 3277107) (lf 107763280150566) (lf 11745239183)) (node (lf 1053944579064422562) (lf 8265123208911926280208) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162629) (lf 16643981424) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 990902975072010314) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268893331) (lf 3539291) (lf 8707908139066776682552) (lf 10268893331)) (node (lf 102816619585683) (lf 7896107269240841109532) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 105014367084580) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 1062950674377408520) (lf 7584161873) (lf 7584161873))) (node (node (lf 121508719730837) (lf 10469269532) (lf 129756331606096) (lf 121508719730837)) (node (lf 67624059232307) (lf 100063074762796) (lf 67624059232307) (lf 67624059232307)) (node (lf 8191345281055680184474) (lf 1004417076045676564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 8117396131735627300876) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 8707628904894762926116) (lf 40134926082057)) (node (lf 100617059360903) (lf 8043465042451602014224) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 963870383332311094) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1062954527768805432) (lf 1892547) (lf 1892547))) (node (node (lf 87970662170764) (lf 3260741) (lf 107763548586026) (lf 87970662170764)) (node (lf 7315234853) (lf 83570400264216) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 8043744296414825070664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 1062964973599031378) (lf 1925227) (lf 1925227))) (node (node (lf 10330428900450345598996) (lf 3178857) (lf 8707800054874742849596) (lf 10330428900450345598996)) (node (lf 12416491669) (lf 8265123215508996046876) (lf 12416491669) (lf 12416491669)) (node (lf 8043744303020015894674) (lf 107758515421192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 13556596744) (lf 16309182643) (lf 16309182643))) (node (node (lf 778263) (lf 1335340) (lf 778263) (lf 778263)) (node (lf 68723570860077) (lf 109956263641132) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 1004410480049553444) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 108861046964236) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 8117306064141126238228) (lf 1204359)) (node (lf 6509830173) (lf 13087752250) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 116555749425196) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 14966636582) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1155085) (lf 3490077) (lf 8117450188125295378468) (lf 1155085)) (node (lf 57728185999397) (lf 102264245534736) (lf 57728185999397) (lf 57728185999397)) (node (lf 127557309112516) (lf 13825065036) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 7453331383668640809016) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 8265123213309972791320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 1135024762163740748) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 882782497342062600) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12550643867) (lf 3219847) (lf 8707809066472044118084) (lf 12550643867)) (node (lf 100617327796375) (lf 11274911784) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 1004400582834143244) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 6789140486433576091660) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 8117450179329202356244) (lf 2483200005)) (node (lf 1400995) (lf 1335408) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 102266258800686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 12986944728738600452128) (lf 990896932791222314) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 79174300680324) (lf 3162411) (lf 120957285662756) (lf 79174300680324)) (node (lf 1400875) (lf 900799097828081680) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 136353669906516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 14966898758) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312389) (lf 3391829) (lf 8117477220718175928376) (lf 10537312389)) (node (lf 32439284424723) (lf 9297978754052024352796) (lf 32439284424723) (lf 32439284424723)) (node (lf 101553901350691461298487368) (lf 8265123246295321624660) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584210991) (lf 1062940778772611080) (lf 7584210991) (lf 7584210991))) (node (node (lf 85837127663780156267462668) (lf 9664225296) (lf 8707908146763358076998) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 1008898683024703528) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 1004393986301149204) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 7674611223571009454092) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4765048839) (lf 17249050849) (lf 6936723459416915230756) (lf 4765048839)) (node (lf 56628540203047) (lf 963883580894396494) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 12214435894) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647))) (node (node (lf 11745222791) (lf 3506487) (lf 114360350015526) (lf 11745222791)) (node (lf 3020251173) (lf 6862891440528599253016) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162573) (lf 954873077803089992) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 1062972121162809418) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282159251) (lf 3375457) (lf 8117450201319434911804) (lf 12282159251)) (node (lf 12685090995) (lf 954848888547278876) (lf 12685090995) (lf 12685090995)) (node (lf 102158438002440724053245970) (lf 129755190755423) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 12616957960) (lf 7986896947) (lf 7986896947))) (node (node (lf 8117414157133615939732) (lf 927831143905607708) (lf 129756465823826) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 900822184887795756) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 14966489108) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 7305757406889440149516) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 79791760605869320014209028) (lf 3293449) (lf 7453313358275015016484) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 8264843985735028801552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 12482871354) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 891817742196850748) (lf 1925283) (lf 1925283))) (node (node (lf 114359947894926) (lf 3211591) (lf 108863060230186) (lf 114359947894926)) (node (lf 33538124849165) (lf 7822239225953552613400) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 9150566955237920948296) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255266859) (lf 14764728412) (lf 8255266859) (lf 8255266859))) (node (node (lf 101715094462613) (lf 3178861) (lf 8707854098070271393852) (lf 101715094462613)) (node (lf 1548453) (lf 783718697226567720) (lf 1548453) (lf 1548453)) (node (lf 1744981) (lf 111063492804616) (lf 1744981) (lf 1744981)) (node (lf 16980533461) (lf 990906273405468680) (lf 16980533461) (lf 16980533461))) (node (node (lf 1319055) (lf 10939367468) (lf 1319055) (lf 1319055)) (node (lf 1423205656064114716) (lf 981894675969933356) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057693) (lf 1004413778584485924) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498287898684) (lf 111060070252556) (lf 14020102025498287898684) (lf 14020102025498287898684)))))) (node (node (node (node (node (lf 548869) (lf 139105067180221) (lf 8560226075896518934540) (lf 548869)) (node (lf 1564827) (lf 119857706909740) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 113254932774956) (lf 139100906021021) (lf 139100906021021)) (node (lf 105180088500219139439820828) (lf 14966620196) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 5033517067) (lf 3326221) (lf 7231970443788607258660) (lf 5033517067)) (node (lf 31338833174565) (lf 9664036880) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023240) (lf 136351925076026) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315726437) (lf 990896933999181884) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422773267) (lf 3424585) (lf 8707773023381373927466) (lf 3422773267)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 963883575726948428) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 15839256684) (lf 15906726059) (lf 15906726059))) (node (node (lf 101165338640532) (lf 3441009) (lf 8707755023276515573828) (lf 101165338640532)) (node (lf 31339772796967) (lf 927833887449907240) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531274456545771588) (lf 778248) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2072825) (lf 14764703752) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1335443) (lf 974959) (lf 8117333085738890510356) (lf 1335443)) (node (lf 10805813393) (lf 13423370312) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 1008926169741606956) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 882810541734133802) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932933) (lf 3522847) (lf 8707755005684329529380) (lf 42333143932933)) (node (lf 57728185999369) (lf 117657408552976) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385855918146) (lf 917580) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892455) (lf 990899676537126980) (lf 1892455) (lf 1892455))) (node (node (lf 10182981044251920580612) (lf 3539279) (lf 7674728341350577111096) (lf 10182981044251920580612)) (node (lf 7583686697) (lf 756690504405811228) (lf 7583686697) (lf 7583686697)) (node (lf 62127843434513) (lf 123152819290188) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630630956) (lf 9932275720) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14698111115) (lf 3506557) (lf 7748542346939895201862) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 909804095509356556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 7674584201973245181964) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221601413) (lf 1958111) (lf 114359142055956) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 16913031292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 119858445107246) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 860290894866645042) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5301739535) (lf 3506477) (lf 6936741474914936373286) (lf 5301739535)) (node (lf 90068884478223274941366282) (lf 79172354015248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 136353804124246) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642343) (lf 1062958376529264710) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 3424599) (lf 8707800052675719594040) (lf 1237015)) (node (lf 11289920813158002606098) (lf 116558702215196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123159329751240) (lf 9298167937122211463254) (lf 123159329751240) (lf 123159329751240)) (node (lf 16040911023) (lf 990885382684229640) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506572230797) (lf 954870333050617872) (lf 120959835799626) (lf 121506572230797)) (node (lf 12416524441) (lf 954858784151683116) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139091) (lf 882810540257738772) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130793) (lf 8707664920497642422284) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 6936741473815424745508) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 1008923977362178134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 12214730806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 891817741928415288) (lf 1892581) (lf 1892581))) (node (node (lf 1140973577) (lf 3277117) (lf 7231970447087142141994) (lf 1140973577)) (node (lf 24741897609229) (lf 756688303235072024) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1135017065582264392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 1062972121565462608) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7674755365147364638780) (lf 7896026202252887867526)) (node (lf 1548467) (lf 8265069172313467502620) (lf 1548467) (lf 1548467)) (node (lf 118211795902611) (lf 105014366601224) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056435) (lf 13153894408) (lf 2056435) (lf 2056435))) (node (node (lf 270359) (lf 11275624488) (lf 270359) (lf 270359)) (node (lf 7010609527555859234970) (lf 14227767340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 1062972117538930708) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 8707709956493916209164) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653533) (lf 129751768203276) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 13087653934) (lf 1826967) (lf 1826967)) (node (lf 516155) (lf 7516815404) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 1044940127917113380) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 13624254603) (lf 3326229) (lf 103365099356196) (lf 13624254603)) (node (lf 7046766631) (lf 954842291477250064) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035271) (lf 116561655005256) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1062954528037240892) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3244363) (lf 129753781469226) (lf 12013707411)) (node (lf 96218744414351) (lf 136349643374616) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 963886874261880908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 1062972122370768988) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946378251) (lf 3252619) (lf 8560199085085080240196) (lf 1946378251)) (node (lf 93696104730989123407855638) (lf 92366493286440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804051) (lf 127556167467016) (lf 14832804051) (lf 14832804051)) (node (lf 16980418773) (lf 1062970465587003400) (lf 16980418773) (lf 16980418773)))) (node (node (node (lf 872488965) (lf 2105595) (lf 8117396136133673811988) (lf 872488965)) (node (lf 15100813457) (lf 13826023502) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1135030259721961516) (lf 55531042086981) (lf 55531042086981)) (node (lf 778319) (lf 909832139498405930) (lf 778319) (lf 778319))) (node (node (lf 81000834017453136398098442) (lf 3260709) (lf 8707773020082839044132) (lf 81000834017453136398098442)) (node (lf 128105521160357) (lf 136349106503696) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233317385788735498) (lf 117661569302606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 1062957277017636932) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537312403) (lf 3293521) (lf 8560172056890246201400) (lf 10537312403)) (node (lf 7583670289) (lf 6862972507520915324956) (lf 7583670289) (lf 7583670289)) (node (lf 62128917192781) (lf 8043744299713359953998) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554371817700) (lf 828752495148040200) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 33537050976269) (lf 3408255) (lf 8560226107782356140102) (lf 33537050976269)) (node (lf 31339772715033) (lf 900812291967615016) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 1004418175020449804) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 882795696851353733) (lf 8658067577) (lf 115458653700116) (lf 882795696851353733)) (node (lf 15369314469) (lf 113260637044812) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821735768226848834) (lf 138550143057966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564941984) (lf 891817741525762098) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5301985295) (lf 3162419) (lf 103365233573926) (lf 5301985295)) (node (lf 129204361715851) (lf 8043735258429244735504) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 15033303136) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642313) (lf 13557555274) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5838675991) (lf 3359067) (lf 127555697705016) (lf 5838675991)) (node (lf 16308953267) (lf 138548935098396) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722695761) (lf 936849882931986440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506840682637) (lf 107212584615960) (lf 8707908148962381332554) (lf 121506840682637)) (node (lf 1116994424628641944) (lf 12214255660) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138003407855819) (lf 909832138022010900) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 7453313345080875483148) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 40133852209157) (lf 3293443) (lf 7674611236765148987428) (lf 40133852209157)) (node (lf 127005338443943) (lf 123156241973344) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 8043681236124437119030) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 14966784056) (lf 1876131) (lf 1876131))) (node (node (lf 5435957257) (lf 3178821) (lf 8560136020396645777450) (lf 5435957257)) (node (lf 59926403964941) (lf 900803493190008856) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 7896161336625625464904) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150634525732254580904) (lf 990907373118521426) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 31338296188949) (lf 3228003) (lf 114361826410556) (lf 31338296188949)) (node (lf 12685090981) (lf 8043744272225569259548) (lf 12685090981) (lf 12685090981)) (node (lf 120410953375891) (lf 105015708942344) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 13288128520) (lf 16577880243) (lf 16577880243))) (node (node (lf 221199) (lf 100060054863916) (lf 221199) (lf 221199)) (node (lf 9224227823600260169882) (lf 917548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 860290893927120932) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 8117450174931155845132) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 16980484285) (lf 7231862348601457147924) (lf 1335429)) (node (lf 1318945) (lf 100066497495094) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 113257214492716) (lf 1564855) (lf 1564855)) (node (lf 139103322218653) (lf 1062972118612672548) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 13624369291) (lf 3375389) (lf 7674728330355460833316) (lf 13624369291)) (node (lf 2751766537) (lf 1134986279256424464) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249747652) (lf 13422690376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241477) (lf 1004413780731969604) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013756563) (lf 3391821) (lf 129754318340146) (lf 12013756563)) (node (lf 855780147877691534) (lf 8043681219631762702360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 1135023662652096588) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930667) (lf 765688905285599240) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6107389979) (lf 3449251) (lf 8560226106682844512324) (lf 6107389979)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916693) (lf 1004392886252634124) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461781422292) (lf 8559955859918876213260) (lf 1135043461781422292) (lf 1135043461781422292)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 7305793440084505690132) (lf 1409392645)) (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 12819185706) (lf 1827023) (lf 1827023))) (node (node (lf 86321394720901) (lf 3211559) (lf 115459727441956) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 7822320286348798918672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 981897982089117834) (lf 136353267253326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 945864786217418822) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525703317) (lf 3277139) (lf 8707755016679445807160) (lf 117108525703317)) (node (lf 11216124825265393434640) (lf 100066027552796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53331750363153) (lf 1008919573745631310) (lf 53331750363153) (lf 53331750363153)) (node (lf 16913375460) (lf 1044925280483049480) (lf 16913375460) (lf 16913375460))) (node (node (lf 85837127537679366701088780) (lf 3539327) (lf 127556637229126) (lf 85837127537679366701088780)) (node (lf 1405154423445192728) (lf 927833889731887144) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440295481) (lf 6789167508031340363788) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4764803079) (lf 8658034785) (lf 8560280123490093989908) (lf 4764803079)) (node (lf 30239724216359) (lf 123156241842252) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 837769591349788726) (lf 118211393167559) (lf 118211393167559)) (node (lf 876645) (lf 11946156082) (lf 876645) (lf 876645))) (node (node (lf 13892722831) (lf 3326259) (lf 8707745999584586399782) (lf 13892722831)) (node (lf 1053937981793255562) (lf 981863891120898064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 16912449648) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 1004423676739420234) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3178845) (lf 7453367414664683094076) (lf 10268893319)) (node (lf 133603213631667) (lf 8043681221830785957916) (lf 133603213631667) (lf 133603213631667)) (node (lf 63227757764691) (lf 107764958093380) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991999184976) (lf 882808885621522440) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 121508719730829) (lf 10469531676) (lf 8707854109065387671632) (lf 121508719730829)) (node (lf 67623924949019) (lf 1116992771199516716) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675162) (lf 945860935041040404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 8560117989505461846028) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 6936804524210208047140) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 702640709660016656) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 8265123229802647207990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 1062950674377728056) (lf 1892515) (lf 1892515))) (node (node (lf 936836693155233932) (lf 3293509) (lf 8560172049193664806954) (lf 936836693155233932)) (node (lf 4094009357) (lf 1134990677302935576) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300615) (lf 8265105225299742343240) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742795) (lf 1062964968028889170) (lf 7315742795) (lf 7315742795))) (node (node (lf 10330428896601853558792) (lf 3211625) (lf 120958896275516) (lf 10330428896601853558792)) (node (lf 1515685) (lf 1008892085954936860) (lf 1515685) (lf 1515685)) (node (lf 8929188018558074372242) (lf 122608700391432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582643) (lf 1044946171204288520) (lf 16980582643) (lf 16980582643))) (node (node (lf 86441664369572614215221262) (lf 548908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 927851479636181036) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 891817740586237988) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227553884) (lf 8707754992490189996044) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1597575) (lf 1056887) (lf 8560027921910960783380) (lf 1597575)) (node (lf 2214797329) (lf 102265520750650) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 1117009263874179116) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 860285396771553322) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 42333143932939) (lf 3522845) (lf 8707745998485074772004) (lf 42333143932939)) (node (lf 57727112224777) (lf 109960827043856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 14227767372) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1004418178778546244) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3408207) (lf 7674692312553558081592) (lf 1220629)) (node (lf 8781505959233624260750) (lf 9298140881439586730008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1008926169741606988) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 891789696731021320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14698127515) (lf 3375485) (lf 120959433146436) (lf 14698127515)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295802005) (lf 860288693293219852) (lf 14295802005) (lf 14295802005)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 8707745989688981749780) (lf 4630683653)) (node (lf 1466531) (lf 917571) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 109962840309806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 12987084341976450695200) (lf 990885382885965866) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 85771571798154) (lf 3195179) (lf 127554355527716) (lf 85771571798154)) (node (lf 32438747504683) (lf 927820693310636048) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 138552693194836) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 990900782491205702) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 3424597) (lf 8707773031077955321912) (lf 117108525670533)) (node (lf 63225610002451) (lf 102265050841116) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085573321) (lf 1117009263874408532) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 846770192460890120) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736230924) (lf 13087408144) (lf 114362765934666) (lf 85837127663781805736230924)) (node (lf 16711622839) (lf 1134999473396514856) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 860280997248581652) (lf 67626072629275) (lf 67626072629275)) (node (lf 1693423836756623416) (lf 93467883945996) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 11208351879) (lf 17249018081) (lf 91270471270436) (lf 11208351879)) (node (lf 56628003266567) (lf 1008919577168183374) (lf 56628003266567) (lf 56628003266567)) (node (lf 118210990497927) (lf 113261912113206) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183))) (node (node (lf 13892706439) (lf 3522871) (lf 127554489745446) (lf 13892706439)) (node (lf 4094009387) (lf 85772107743256) (lf 4094009387) (lf 4094009387)) (node (lf 59929625468997) (lf 981894675969966152) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108608430249) (lf 13960208464) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429642899) (lf 3408225) (lf 8560172059089269456956) (lf 14429642899)) (node (lf 12416606373) (lf 963856087936237596) (lf 12416606373) (lf 12416606373)) (node (lf 102158438020455122562727954) (lf 105012755791880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1044938474622779400) (lf 8255332435) (lf 8255332435))) (node (node (lf 8117414157133615939724) (lf 954852741669879836) (lf 127558113624156) (lf 8117414157133615939724)) (node (lf 103916399583387) (lf 954865381221548076) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 990896931314827284) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 7453331359479384997900) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1138699) (lf 3326217) (lf 7674674287159932289060) (lf 1138699)) (node (lf 8486322021408760414342) (lf 9150287701274697891856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 113262180548666) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 909830485197799484) (lf 1990851) (lf 1990851))) (node (node (lf 114359947894924) (lf 3227975) (lf 8707755008982864412714) (lf 114359947894924)) (node (lf 59927477723173) (lf 102264782405656) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858267791) (lf 9298140907827865796680) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 14967079004) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715631349909) (lf 3244397) (lf 8707908141265799938108) (lf 101715631349909)) (node (lf 1548437) (lf 819747494782402600) (lf 1548437) (lf 1548437)) (node (lf 51132995625029) (lf 111057050353672) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072819) (lf 1044949469739221000) (lf 2072819) (lf 2072819))) (node (node (lf 1564833) (lf 5100822572) (lf 1564833) (lf 1564833)) (node (lf 11658900734477227884572) (lf 1008916274136809516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 68725718556749) (lf 945860936114782244) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599021) (lf 8117477196528920117260) (lf 16980599021) (lf 16980599021)))))))
set_option maxRecDepth 524288 in
private def p36102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33541948c4ca5f70fcc64350b98fce0faa80ecf870b023e0a80cd0b9203215fc80e50b98b0a160c85c4577885215da97cc97910fb256c43e52f784761adc13d43ed882a0fb297ac4150fce0fb2979c71101320b6218ec41906394bc69788fb905c63f9a978c2f905be3f12903c2f7240d4bbe34486d8a5db0c64975c7470e861a0a219c41b08654ba624e849909fa11aa971d2e3234211e48c152e388fe11cc8db4fff9fa605c47ca4fef9ffe4b8c7f784c920214b8e7ff92e3098e3fca973c47f0d1210da972c23905520e9c14052e3899a3ffe8018fff09be3fa2970c0ed01de3c6296fc839105e1f527d9c2a5051a3eca96ecf3d051e3e4296dc15b0b694b6620a87670ed60fba96bc4cf0996469296ac03b259d4b4e0fc820303054b4611a808705914b3e346843891ef256c47b52cd83f2080c0c4488d92b62232447c8f911d6223a965c04d01853fe63608ff8a5931a3c37c82350102495c16392c7917a22a2962c6990d26427a961c7e110b6212a94fc4250c6e18d423547d3845e4a7a3e5c7cb0fa6212a467c087058d062e4cd88ce81ff03fc39087231a5103fe606871f185d03e607f81fd01f1061e0c381fb03150e3e208838ea58321dc47852bf8d32030a95ec03508694aee212806101c211aa95cd19309be474295bd19309c6401295ac6992567011406152b1811e12da957c19f033612da956c6350e6e00ac0cc8214a55714ec2918abe919326b446452a983fe084407b52a78c5219040db92a592be4a8e4d188988fc7056c0c447e18fc61f8434152a18bca302a94fc0d501f9094e384874a818708e412940bf817e004c061427d847609f2908c08f09713fe611d92109fd73fe48cc8feb23113fe67fc84cb099240227fcd1c509c63fe294ec6950fa21baa94dc7e50c22207294cc1930b853fae26884c91fd5143631b80e10a194a5e04784baa52b1fa42b485d6a5271a4c948c7050e6125964b38964a51f010c917802aa51b1f7c0cb83d8a51718c430a864e83c7012c22041e183c207e40f142498d160922944c6af00ba1152943c22b03114a16123928380f249864558877933a21da432c86524c14a063a88726a4ff1514329527d846222a4124527b83ae030293cc231049149de0e980c0a4eb039405e527391f622b2938c943135a2242937c29f048d49b601784dd01d602b2935c81b0e6549a614c82dd048d495e118803924ad499e265913aa4cb1d448a8525b817207040e4821492ff0f7c10a490b91e623ee4c7897e90e30c2487148658d36454443888650d464204350912b00821a1493186a321021a6c17a915090e31a8c84086a12256010420d869b22a21a1447d8871086a11b448548718d46420434d915124b61a8489580410d0a23dc43888b124c70a6412348fb8992138c89d808f1fa52196458887111ee22a443288fb0d464204350912b0082106c34a914f0d0a19b43349263086a132426a913b22823d4425c84ed09ee44d4355805708a5498e350912b0d2a453c23f8f50a4af0c04125497d8f6205941d3490b9216498c89d490ba4ae106c342866700fe009400d869b0d2a1a8c8a8914f21021bdc238925b226a119c27684ab12162194454897d048e1b4c3945263a4c644d42389260a4c7199c012801b08ce13dc8a0847b24c31a548a7525f9216266c477486b90d625fc92c525d81d23d4292dc2e90602438c0468fd2a4b31d443945257806a3d4292ac7b102ca16d2929c21d03ee18fc45089ad12b94946094924f915e222e4c1888aa49b07dc4a889a31145492e3e387cd109549260238440a48f1f0c922c89512ce2662921c1fd03f60c7442083a8a48310440a6879d07221f0c91fc8d9135a264291ec7e50bad48ee91d82f505e63c9291dcf1505f63ce291cc08d0171194e3188652800f130c0035233884e48ca91bc6b7055a0e64031827ea46b1bdc266872aa4671c4404c84b8a4631fbc1f4522f821a042c10a52238b5e1eca45ad223116914363a4850ca45b106418d48d18c6e1d242884007800e000c468522b82b20ef40c052298c6e1432481c95b1205489e4cd890aa44b219447d5223933625d248cc98b123148662119218917b266c45e522191fa243249bc15b042921b64368936a43f001c00089778d56114a434c86912ed486e34b921a91ab21b446a48fd90d223f2468c6f7095522de45b899d11a148764ce88b6a437108c2488440a4331a842cf8444862f106418b48bf916e267445f4fa1a4323e8434b8faa91a7266c45a48c191a6263c46052198d321a947f85217844e02dc0ed473782be058c01547338e6e19a4399521582c20574015415582ae055401552138fca067c2eb521180ce09fa907c8e3135a267a906c2f505e60b747e2520b84760c3c1695209a1820bec7d4520785f60b8487852058eaa1d4c8aa520383f6080c0ef5201a40244b4265913ca403133c2709124a3ff066c0cf84baa3fb47f489f84e3224947f626884cb226119d611d801f0cea0a028fdc1fd040a077a8fcc47108fe3dba123c231048d47de11d867306ae0a028fac837105e06741f551efa3de47ac8f891f399c214ec55951f18a6a147c68551efa3de349c563853719c547be8f68abd9a0214c455e51ed8a5214b428a8ac8a3d714ac297851919d547a602f80630429479e0238444a3cb479480784e123c1479627184df2015) (ReplayFast.packedGroup 6 0x218c4775339845e193a993c545263f08bc32953098452193a976c74924594b9e34b843c91eb21b447a52e58416062296bc7fb25ab260c4af52cf90e62572964c6930dd54af60fb8972a54f1a4c97d529988ae16da934d2390172036418b525b813a03e244cc21d1131494e11f9308862b106418a52438086496a920d2e504f931a63149252863708ec18d49b784764ce24dac79b263d26ce20c92ec93630874953463f90ae18fa4d6c3b32481268e31893268b8318ac2e049a189a24b5a4cec4e325a9266e01a92e6932f0ec4634498f88364b3a4c5c301259125de20d92bc919f1bfc46749678c564a624adc1ff2485254e20e8976849308c412448ed8d1649a21a1c2370685090e1188242858b08d416242c9846a0b22163c235058d12be20f84ae8c8318a4320444f883a113a22ac41d08a90e46208839084d308cc134426584660992133c23304cd098e11982628957107c255439388220e4a1c6c41107190c36209830c848b08c412242c3846a0b0a125c23104950d2611b8348868b08dc1a24435883610d2218c41b086110e620d84388abb10842ae4451883a1142229c41d08a5158621085608ab710842ad45c38c56170a279c62f09e5228647688a091bf23b446f41f792ce07da4a0c967128122764b3889c9237259c48d492592ce2492475c96712a522564b38894801f23ac00748b391d622ca443c8eb110d21fe475887e91af23ac46b486f92b621ba497c95b125d22164ad88849273256c49c498993162622491c98b124524264c58908927f265c49f4947932e251a483c997120d260e4d189a092a3268c4a8493d934624f248bc9a3122d23164d188c492df26b44b74873935a21ca4a7c9ad129d250e4d68942923b26b448e48e3935a238a46cc9ad11b125664c1895891cf260c47348e193062382496c98f1259243e4c7890e919b263c466492b933a24aa4b5c99b12d5218e4cd88629263266c498482d936620b24d7c9b7105926ae4d7882c92e726d44164971936220b24b7c9ab105919964b7866492db25b4332496b92d61992453c9730cc922964b8866483ef22940fb48a1914e07da439c8a103ed003e439800e90df21bc007486790ce003a431c863001d4d16025859b08890f6620783d887b7103c1ed45a58c5a16922d3c62d0b4d13c631784f089eb18bc27a51f18a5647c2254c41f095112b620f84ac894f107c253455f8842157a9a1c6290c7d18ee314863a8c7b18a431e533388464cca997c633265d4c861559320a033105480c523d8c6648f2988c63126214c1e41d9306a3cf108c8f3530f88464c3a96dc63525b5434611e90d0a173105485c530b88524c2a962c69725894b4637f92d0a55f109c95752b1884e4ac294bc427252d495e3479256a51708a4945528d881e4a32908c42724214a2620e928883c7108c0f152498846492294ac633252948c620a9230a4271844909431988320c6218fc419063d144631b851085a708f416942d7847a0b5a16ac23d05a94d0621391e68887108c2214441884611022e9c6330ba510fe211843e888b108c222443d884610f225ec427097912de21384b6896b109c25a450b8c6e142a284c6370a11143e31b850e874b105c1d243a9882e0ea21d5c417075515ce214857287df10541f743e9882a0fa21f3c41507cd09fe11d827e84f708ec13d428184760a0216cc23d05b1482e048920a8af710a42bd4575885215d213cc23b04f111a621284688b7318d42dc45b78c6a16da2dac6350b690e8e20b83a2874f105c1d3435b847e0d6a16dc23d05b511ae212846a88cf10942334463884a118a232c42508c912e621384b88977109c25d4579885215e22d8c6350b6116ce31a85b28c9f18c432745db8c66176a2ebc6330bad175631985d48bb318cc2ec51ff884e47fa326c6310c99192e318864a8ca318c4328532b884a4caa99fc69f25654c162149304a5e708f497952558c6a49524bec41712f9486e023921aa46f08ec91b52198096486244cc6290c7e257c4d18899081e064492981bb018a027407a533d82ea4cee4b08893932e224a18dc27904fe1aec18d53399ff209fc35b84989147228c0fb494b92ce252a46dc99711b54cde02f8214a66b08ac07e53338d3a1112998c22d03114cbe0d3923ca65b019c24c431590960c5410a532b80ce1b04235532981ba03640154437883610da993c6130c9d4aae29792aaa64b0cac1968aaca647199c061532184721adc95f801104fd4c7e42b862d0b8215544a78951135a268c4ae89450c7e079c2d2531d90ae17dc98b821d12d206e444fc8ed113d17060cb87df0aaa170284cc22b030140663f383e8a02f406484c90170b024272321c6290c851bbe35b86eea63708742fb87bb8c52215c31f87bb263325844cac99713294c5e314821d0bee18fa1d8c3b115d20ecc5cb43b1876a0ec457d52fb8d6e1baa965c6a52595223e20d803f024e223c21b4c6998d22c3a811d0231699117631a87ad08ba16da868c4270e221a0a811d2fb17e13ec68118fb1035e434298ac631045a217432743eb882a0faa989c1f904060602988c22d0c9d31a65d583af18d14c3e0268444a61b4bfc112820303b94c2e0888578a6130d6c01582cb034a0fb2983c8330e022072982c6330c6a15ca981c6bf0d76212a1a3c237068d4c062c18f66a5ff08940c052fd955e)) (q (ReplayFast.packedGroup 6 0x3944912886308aa041408185a30aee394a728c875115201e4052947a88b752dc20a88490422105c20c85130a1e116c9878445087a00440098015005a012c023827905020a0c33886730dbe0b6c25c835b1b521314717cdcf1d6a38bc6be8df91ca2107411a82e70102015c0818ab528f536a66db8d931b4a366c6d48d5f1b2a366420e82370206015c0438249156b21bc458445b8a26084442494b70a1e20dc0ff845b008e10ec9548653156a47b4675851b1575116e289844108b652e4a5994bb907e081c2c985990bad52e62cc8efb09823b3aa5bc417083252d63608067050152ce20b8419296312d425b94af8ce2006c140445b9092084420b84190a1e116422d8280a95b1c1494b52738d1e092c9399234889f1aac22754ab8b8a4a5aa54c4e324b1528e35094a2a94f105c20c8c3707662be2a52c7690f2d528e2cc91e6a943105420b949f82361dd41ad549d8e0a1cb2460c69723cd1c9e47d8726800b000c00282c911820d22a4dccd529330ecc633549787a60b7c5ed5495882a106457f8af9057e2bb2a49c4150832522a53bc0f505ee03a453b5491882a10649cf548f810202c2a46c3cd250d522e04682d2a91311e4355805708a9521e10681ff0311493e01e8127249e49e2a42c837108a1f52a41c4710d564bbaa40c6b508d14c2e3b4930aa8ff103c3ed896ea8fb4e541234773847a08ec18c476f8ee61dba3fdc7db0ff551ee01e8242a8f31a8492454778efa1e3c9755475906216daa39c7070e5951c610185daa767033c9d95371a452143c2589370a8df138c81d546d82b6060aa35c8570f7d51a69e987f6a7fb088c06393fd0c85519e03d9465a4c249e2a31c1a90fe2175aa30c0d101a600aaa2fc61528bb217c98443d983221f6c1ec545b8f3e054c1c853a387f20afc9d154598bfa06eaa2bc14f0f361692a2ad093052e3d82a29d41b018151463ab89891059513e96a87fca89b00cc124926100f926a61fb89a89ea73d4c152829721053d4e7a982991e5d209e4b08963132a26243e188270ead25a6321944511be25a2a25d21500560d341d3544986a20faaa23c01101814a3e046823d251d354e04680c08f7b1e741d987bc81ff354c07f8c2ca84b0ecca125445876605343ce8390a8870bec17a8faaa8830bec17a8f9ca3cb3f6417990849fdf431417990129aa703fc6a987251a4d26867f789a123ca462aa1fc1b3036a3e52a1ed2f3047a176c04a81a305b219ec0155209a4120bd4179900ea8771c843fe543982ca16e2572c5e315c950de3ec92d6a86b08840bc54338f361efaa12c14d284950c60cc81d88233046408a8214a85f472c80784cb234550b62b185b0a85714442a354298e3e478aa13d1e5233d2db62fc85fb0be62db2a12c857273708849cd54238022508600d80c0a83f067420181d8a83b08a430a864ca83710540ce8214a83306741f653bf80e64efaa0bc137030550563a480e10a1d504e04694118e0e0b5a9dec40727792ad628b85310a522ad2379c6f31a56145c69c46f38a5e14d467246f18de2199c379540f81ba09d418e540d8ac616d2967c629029e4b3c321426980aa09a29f9c74927e5502e18b820b0755502638782d8a80f087429793a6a80b1f643fd540382f2225446e5401862e0b2c90a53ff86aa4ca29fec4f327f7248c4b153818bea08849c053f982ca16da9c0d38126854b5e42992d6a7ef4ca418e53f58852109c2ea53f381c20c729f8c19d03b94fbe28692f325d94e769ce8920924f228449353ed905e20cc2ec93eb840a48a29f4c89f037526a60c887db135206ea9f3c89f0ff14f9610285d8a7c309ac18c831710824f829f1c26b063a4f8610583a8a7bf12b427953dd8ac64952976c0e125d94f6e056888711f14f6643488f0a7af095436282b8a7ab011c99953d3a5aa4d0a9e8c20501f949fe117885d24fd4eee10e812127764c5a9e7c22f10ba194a9e6c45709254f2e9ca8436a79307f432953c792862574321535590ba4d529e2c0b725594e860c893a0a78706640cd802aa783056c2db53a187ee4e829dfc14d02f1247e4a8891ea77b067497a4131833204c40ee53bba67605ea9dcc831107220729dbc7a910954ed625093b38e7e13ca3b7c76f10954ec636c886911554ebe419831ca75b1fbc1f653ab844a06229d4c8a904954e9e2fe88530c814e9641d83eca74706449d0c7db07b54e7e38382d49f7b0bcc7de49378c6a24da484c90912c54e764a385a6a737190c99d8178a733011c21f5397862e0c743a182d8a72b22cc47c539384564dfc9c8c20b03014e3e305864ea71b1f7c25085c2a71748541d45389819e13d29c3c5130c954e163f885daa70711243cf81530b4d4e064af89830ff14dfe11580f4a6fb05641d3537b808602ea1acc7eb06b14de606980fc86b306841ac83eea6ef048482a49a78e3e214430281930fb212843fd89a70b8526a63fd889f913e26a29bac35507454dce0fe820b03054dc622c8682a6df214c2fc872525af4b5c320536d8d3a10f29b5c2290ca54da60cf85d8a6cf1cec27953658d8211a29b1c20501ed269e47589a6a6c30c0492b92730e554d7e22b850aa6bb04840dc535b88ae143c42085b6a6b30874320535781aa48b29aac61726114d4e0c881baa6a3023c060534f913a06ea9a6c7e50bb14d2e39d844909e94d26116927ea68f) (q (ReplayFast.packedGroup 6 0x1e1c39941519c36116c0a88d7d1d41054670d845b049205440f9c7930e65054670d845b1c0609240f9815112f622cc93c8245008200f46e3949106fe389c1728e7883e7105c20c8283053a0a7c13d83411ade199c3398d731ada0de41e787971ac205a440a81031b161614447415182a207ca4a9c69b0f2e19e439641f388b63a820a8ce1b08b6380c12494b7008249e445888af11ee239c21b843502a2524471681f31b960db41bf92a91c9e39f475f83d305ca18042ff83fe83e71a6c2c185851d6e3afc3b48ec682a3386c22d8e030082092493c88b111ee10d421b88a9244a106c118841708321aac6eb86d712a6160c2c28ef5075a054402880570502362c3338671102a1cb20a8c85508a6115439d85190f3650cc4cc894b124a16940f9815109e6128c4374ef59c36116c12484170832533c77a49539c36116c1248e031bae1aac0209279116223dc21a887d11524894a658dd906f2254aa67c667299b19c43984953a552362c26382bb12a5532e42a80571cbe01e422a8169043e0ca4a5394c7829e50cca61d24502e952f61948c44a8cf1c1490852a98d36105c20c8379102a1e5c3398ef5857609ea779c69b1d8f20543cb4dd78082375c93c4e5f80ae01ea717c03d02e20a6ca334dff81d201e26ebc8ab10d2520a62bd3cb24f10d0620a8417083209e413d801d1bad092620a84170682315c7638e2f049200746e9c76b06b509267178417083209e414082830d4e09246f88eaf298e4aa41224dbb80ae05c403d4249882a105c20c82810ce60d6c087827905065284a5b8dd31b7637dc75b82491b95374e7098ef51bca092602082490b064f2a6ddc415082e1064140867306b6043c35382790506528472f8dff1b76160c01f84371ba623c272fc0410492530ca5e4e2fa96e105c20c8e4b1c9e37ac72f80411c5e09e4141824905061aac9544e2f9c5e19c402084150832006c16d8d6d1c3e0a7ca6182e9048d38be0208415082e106413d82810506006c6b694c3048e0ba47174ec79de652dca6384711bee0bd476354c79be23abc72582ff06ce39e2779cd7d1d5e36063a88bee9afb52dca644c57882a105c7558e0f1e22397402094a10ed60d6c1b68ef306c20d9c0808de31ce63a342c182ff049622c4446812702e2363a1a0c3411e0121ae04682da86830d0462b8ea11e0e21ac6be94bf1b021be46b54d8190d635f4a638763008252dc20b8419297a0a0c13c827b12a6006c3388d791b02489425d847111de171421a84df1b1552f602094bd296e0bd412388ab10d21d4436b94c988e23ae26dbce6708e236daa63c86b0082106ca5e823712da229c47e88b312a60a0c1244953a96e105c20c827904f6014400d86711af235f425c847109da254a435c2f510d552f6a5b86ab1af121ae37b84c90082092c43588ac98af359c1a0c237296e105420b8419297a0a0c14f827904f637c46fb8e1300a2006c33886730d4e106c01a847f05b637a437c833f1bf212e42768953244a23f4477896d12ee1d8ca648dfe867f1be420d8237082a105c2648087086a23bc4b5886306820cfc62b54bda97a531c70154c9882e106426f84e31c1236542c785c5011e15e425d801d0ce20a02a63c0331e0e0924a61c6ab08f24aa2a5fc415083252ee388809905b54aa64558dd390d236de3a886d688b71a8422d4da99152091222dcd8508b6386ca5d8da9092236dc90c8dd91ba639ac0b88b029ba736dc6e982a92552380a6e9c417083209e46e9801108894aa678092191bb211b414f868b006252dc75c80570d561064a61897b04921b5c458887d00f20ca46204c73a55231ca6d4d4b7082a105c20c81e3249211040088013002a00b4026827905020a0c33886730d6e0b6c1ad8da91e023ae47018dd91c6e395420e805704621a2c040810324fb218c93e54bb83fe084407e8edf01de2a82a59c67109714aa61d98ca89baf19cc1ad4db7841a07fc0c1804b2552111222dce1b106e105c422845b1bae36dc2208edf09224aa4a598dd30faa265c73554b39c3652fc6c2845b1bae36dc22092191dbe124402b846d0afa164c2cc94bb1bb23c0477d8ee9020a530c482893b12a613b4a598ecf0b7a157c3b18e5506d653161b082baa98700c4141887f116601ec0b88e6b0552092470154c190da24029d8c68b27620922a5fce1b297b52dc75c54b980660922954c20d03fe04ec0c14eb5a4c201ea729d261048d374e20b8dd283ef18bc06781f69ca301ec43d888b024d38be1698e1e9ba71e341e74db7a96e105420b84190022004c00a802d00960134023843b04f20a0414186710ce61a9c35b835b1b523ae420a841905b636dc6f18dd31ac236ec6df868b08f2015c1738247115222c4912887d08a601e427680e50a9536de6c28415082e0d6c20c82db297612ec71780831c0636dc23c8f009b6f08c402b841d082a105c1ad8e51244a218c22a81050206168c2bd8e529b53105420c82db1b6e36946af8d951b5211e402b84b9049213b4454922512a5375ea5b8415082e10649878445087a00440098015005a012c023827905020a0c33886730d4e1b7c16d8db1108a08342db8577082a105c1ad8eb9083a3ad46f18d611b7636fc6e18dd70d16015c11882e70102042455a82469d6b38dc20e80811d6a36128f6c93911613ad62368e0300ae105420b835b0462) (ReplayFast.packedGroup 6 0x38da19ecddf09be379212bc2571d410b160c588a884cb0b1445492790cb219541a388b704c90b16469818b0cbd095e1628e031abe36c412b833d0b0a376219ecefb0583075c20a88190815095e12b94931c3e0b041b98e22858304ac20b838718c1095e72a82dd187604ac20a841917be2f1c19e82c10d22010420d823304ae096c93e4c3b882a105c20c8c5918760afc5e94deb887223e4459824a9bc7205c6fb48a78212229a6dfc6911ae7010412548a78ec6157a162ce85058a36c2435c4c90dee1caa12ec12b0466105420c825d04b6229c43186f500fe0b6a162ce031abe3a841c18e5500821a446cc88ad11f622a40c588bd1bd60b1417294931b7d0b161628dbf297e35cc4358dcf1bca1bd4334867909921cac92c87f31bc61f443cb42c587a637e416282c30cc2002c1a44df9861204aa6fbc69b293937ae02086911b3222a40c588bd0256040c6f582e507a60d243308df186120b126f5d4931c6d235e1a488d7114d37a633486790f2d36b62de855e8cbf099432f83469b3f218c4444d95891e1ba26c9c8d304cd362e09584191b15357e6af8d7c9b170b7c6c54d7d86d6380a6afcd5f0d223a826afd4a102560db475080411b2a35f46d68d93020a160c1b08d9f050e49e4458888d024e05c46af4dcb808236666cc92789afb35f46e3c021002a02f26e2c01b0179369600a8021017536561b68dd91b4a3a84095804101ca0a1c93c88b110fa36546c24dc3820235f26dbc021018136961b08e6a9b371a4c3744d99850a04aa6cac05502e201da6c5c309178521ae20a841910d535e61b082b29ae7105420c870710d535b618082469acf16f42564d6189021aac02b86d700f2149c2294d55816217c491a497580f24be436b46758eaa1b5a003c4ef000e488490f445b92ea1b5a200c32318950f5635586d687130ca457c4341a4c251ea19fc7f524e5054693c9395086904ae70d84170832116c0a892f7055609ec0958ea1067e010401a8d66867f105c20c92f7055652dc1a08df71ace11cc1b68deb06fe37bc1c4841708324bdc155837f1bde0db46f58415067e31f41e98d8f1bd10cfe0ff841708324bdc34a82ab0d6e0a0400e8011055a08341ea84010b3a0cfa200c417083219d411d883f040e382426f84c71c2637e4a5687050bae1da434143d583a6382426f84c71c264a4c6fc43899ace35543628415042210340ff8417083203d46b98d9515362a7c54c8a9d15420e2437383d509c6135c97e8aad10aa1cf4a2843418d22105c20c92f7050649e435b8281003600441a082f305e20b746c78d991c4a07440604341915e239c45888f710fa105c20c86b70502014497b8283296e0d046c28d6100f50d066c294b71ac2105c1b6816908321adc140801d00a2004497b828300f210dc4bb80e90afa05140d6837f0682366c72381d3080217fc72d4341882e106435b8281002205a400e857d06fe05141a08e8487f7316c1d98c98868306b41fd840107a617fc6c78e3d03a63662095c27b1d42105c20c92f7055a1adc140801d003601440088283055652dc6bc8dd900821a4493c88b1111a21f41a08da5024e04ac08181ad1afa362c6b643419afa0d046d2c1711b0935f620a84171ba50d06020869124f222c443e85851afa36141a08d8b03ae0e0a6c5c34100ee039405d4d7d9d7e362c2398e5e9af3105c20c92f70556380a6b9c0e91b2935c634987309ad700d421b92c100f135862398eb8868301ec03b847301d2369219fc189028909ee20b841925ee0ab4735415188b6386c13d8150853b0a9c01a88f911e221fc434807b07664bba13dcf01068252dc6c7827b05060aa414e8e911ae60cfc4bc887d08f2398c6db80310702371a19fd4b71d2235cc23c86ab05060d0436b87511afa3aba14ec27b05520a0c6c794b7082a105c20c94c91ac235ac01a8d79053a399c7118d710d56015c03c80e5017a006c010808f050239a433386710ce60d6c722833f0e6239d214ed4b72992358413d82a91ad600d41418d8f053a36de20a8e5f02e20dac1c08dc31b7e0df4a4b8dc49b430ecc5e74d79849a09ea6b8ce671b3e015c6ff427b882e106413c801104f535ae6c78d6b082a0dac6b6837d292e35c213dc41708324c8c13d4d619af200d401f83811ac135e643f897b11f252dc21b84351be2368414182a91af236dc3998731102a1c1473884c71cd135e66d082a9050621fc4bd8d8f041a07fc6bc86ab29061b5c1be838103021d447078dcb294e35ac6df83250491383e7478733102a37142c28e869b97105c16f8bcf076652526bccda10552363ca5b829d9c5a35e410681ff06fa0e0473e829d1b9537c620b84191be136de73a8e670d5636da6f8c667049e09ea6ebc37b0301368620b841904f200440614d8f882a105c20c82d5295e0b4a1a0c3411d561a3478883771b1e52447214d8f868239cc6c7820d082a07fc1b5837d070239747468de303020f4c0b88afe95bb21f472f4341841a10540ff8207082e106434386891d5e35cc6be827904f60e041a0933f003619c41bb837d1b8e06047258da103b20b6c7318e7902e206bc71383d315b935f66b9820d03fe0aa473194911c4e0df41c08e791b8e0a760c082df049305c4576415188b60544124868b0d1237c2124ceab0d22383a0a8cf011c36116c124829d02a135be338872c853b)))) (q (q (ReplayFast.packedGroup 6 0x1a2c14c8674897b18cc31b808f097926762388ea4924f0e046ee48ab85d606d405840ab81563772453c58f1cf102ae05583811c0d1cae35686ab1acd033618482c081571cac7388f051c9a22ac43488ad11f60a64179868b0e563aac31886370156249c6e08de70df21d446f186d71baa11b42a340ab9e0a02ac4538e731c9a22b447d88b111ee0bcc01c868b0c6618dc06684b50dea26747878ef91d6615fc747499da4b2138c2728ea8914f393445688fb11520bcc01c868b046218d431986371d5e12dc25a807f00361bd4338929f114e1d4492c8c251852305c50584e51de2113476048a78afa22c447b80390d163c3c747859f1d6502ae78280ab0b3602747828e4d115a23ec10982f30d1618c410086330c6e12dc25a801b0dea19c494f899d013a3c141098631040218dc07d849323de3b9ca548e9a8157393445688fb1162221417980390d1618c43198637096e187430d84b500fe06b43f986f501560394076854d25023b9a395cf050c6218cc4538ddd1b9a00e475f82f31c9a22c4442859d0e563b74720861d010606b40588e751c55390631886331c811cae782868b00720bcc7268ed309a21bdc041859d0e5539864598e4d80721a2c17992629c931a949874e1789de3c426e6c8a71bba373475f8e16868b062c1a24e178702385a6e6cddd114e3c142ce8dcd1d021d4431a863305f630746128555185139060ea861c8e5718c431988b1115a221447d80b10e5606b43f9861e9c631ab402a829304cd38ae2658eb29c431a2c937429d88fe0a72003c475000d387e38382d89b9b16447394dbd8c6218cc2cc921f1ce9249e31a86370d5a1aac6de932b1b99156649384f2889b156422688629c3b015c23886890c6218dc2a480e51ad5359e31a86371c3a4cac75e491180964cca453c8a71bba48644888efe933b03d42a64911922220f44ce8d671ae739e47764d678afe387a4cec4cf1cf2027441e8631040208243198e9f0b7a387c68f85f50bee34945b081df102e3acc6058381060237d2488ce79013a3b3476b8e9709c215fc4ce8edd0c62080410486331a22344c2f185e51a2e24445ae499d9cf23b3476b8e970afe13847418c089223205c0ef48a79bba3bfc782857d0b3e165c4ce88a71da61bfc6b38e9f0b7a24426b3c6ff099e1a2401d843911de23e491388b31ace0e044768e009aab0f4c96848a79c5638c471a8e410d1200ec2de8eb711de24c4453836d1c4126762cb859f0afa3924730899d1d3e3a5c75485bd0dee24466b3891110da229c1b68e4c933b3c146aa899d070238324cec41b133a0c046b94d558836267447988fb11f2221c477922709c600ec78286871aaa3b4a741c301070237f26aac0830dee359c2568d5506023a061c08e009aab020c6aa4e7b8fea0c0c4354e619e0a3b747878ef91d66132c2de8689007610e44778931114e0db47304e498b2e167c2be8f051c920e046fa8e0d1c0237f4344803b1d1e37b62de88ef1262229c1b68dec9c933c142be859f0b2e392475280390d1635cc7478efe9ae71a2c6b94e4980721a2c17e92611cf63a2c7418e810b7a3a3c4778931114e0db472452618d36205ca3952518c6618dc9585235932a25c2910c8150c4139d6a5186310402082431992191ce9487e40c861a9e23017435784529e0303d42a44ef5a6321f0a763c5931cf135be3338d6e9d7f205431886330b3a186a75bc4cb087135ce9ca8d729d5f18d43198637096e12d401086790af53aae319863701321c4425e40cd8c6618dc25b84b5002619a422240cb819603344314e91808251f421c4e8f89c210e2590c3a707520d3c58fc2730d052b865708b21163a17f458f4b218bca17c45904e8d8f8a4c6431d4e879ca601f273ec47f08f23a9475e846508c6004433384409b5f0c241334d9d8c6a18cc0808105020636bc6ce87750af539ce31a86331ce539e63b493049ceb076430e4e73822215d2738c6330c6e39a638284b49ccf214c3fe4e638fe206a41f64e5d8ec21f6c1a442b3847608e41594e5b80ce4d92727c6290bea18fc725d3190f7d2b9620290b895c32b845728ae29c8f0f041d44e45a7b21b5a721c1f926c538f602e82669acf020c2678d669c5b1ad42334dff85fa37fa713c1290abe389649888889c3f154c2ee8e1e9c471f942e94e1f8ba616f42678d109c3716f46884e0f880a0b62704c7070e6137fe0d79251049537e638284b89bef1c4425d4de59166495a6f1c4dd0e9e1ca26efc08309a202b26e7c61b0c4a372e0cf85da9b330a7ca5c4c598d5a0154133465f81061bdc32f4c3b8d5611e402b845297bf11e48dc4bc78d5a09a245cc54308cd223690e88668cbf13442554347812e02641f6433d8f6250e219bc6690cce13dc23382c5803612e2122c03900663c72005c10906920b141254005800a196412288a9117a062c0054005868a001446a88af04850b061338337119a22e212ed21d1155002e1a283430cc2002c16442579c06357c12b8ea105823a1402086911b3222c444688a9116639546ec841b0afa040c09481b31df61e4c0c584190b1e3ba43b18349068e0f4c1fb8e3704ba313a160cea104ae380c6af83731b621a44020857d178e22c447b84390cbe0b046ef833d098e378c6e7465fa926197c72a4bc78d22372a32fc041025639ac1c38287020604ac132812b0612) (ReplayFast.packedGroup 6 0x1e49608976a7fb06741f553f997221c7c5c253d990aa1e749e3c7570f864efe4ca8986a76b035418b53a792c626243ab538d864a313282ec3110e950d1e3628669068e41746c082f905c64e3497e9067011a0b5c18882b4a71b093c1a353819fbe13247ed536581aa4d8e11380fca697132c7f35305811a02f2967d4450f3a418e46c92cea0bb41741a34d9f9b3e04a282ec24f2181116e0fc820501e90d1e351845b0ea20d1c1478bef05f20b8c82e92a920cd0d1e3348b8f17664bf417c82e30d42421c83384c909aa198c84583472119116e35193050d46424c334868517024bf416f90752552023483182d70d5a0c1c350909f1e7211fc718933711a60cbc22d5337806a11fc62bc0551c62315c03c4347907613e41a384b8a667089c0ec5323971e4c3e5d98725177d4c2e27c9210a60b0a9479c4e459c8a10d297ed2fd05f20bdc7d652fd9f3e0bec84952a98cd2199c95452f7975a0fe459252ef844e03d2967c9910f7d4aa6188827d00360b5a94fc83b07d20fac188809505ad4a0694082f905be442a940d17505c643aa005c763001549f611092ce88bf1ea422f4e7b8d1a39ea455c0811155378e01f8de29bff00e46ff4e4f909e393a93ac5e3286d49ce29293fc9fdf510c7f7526f90a250ea931c21d28b149664299380a4a3087c9df4e418d6239023a6c6910e9911562f284549adb00e46b64eb780763ada435c68d10d507de20981f6a46b033c9da521f832e4e3290bc51f269518fe314863ea427215c4d64f538d223d4a76bc2ef1dad386e0b08e1a9c4300cc7104bc785262f1a723c1591c8d0916020824487b30fdc1ec5185843a4e9a8c0c22d0fc53dbe42e89a29337106c4cd48cf846a233a7b6c11f124d3d962cb930a9ec718cc9094f53808210d279bc2f105ba43aa076c0ed01de3c52788c9e7064227d2787c04726a13be634885850e993bc67a9829505463cda76bc0810df20b1a766c5c50975117e340867f0e6e00ac22f85b69d831ec49fc4ebf8d621acc4254eb38d2e4922754c60f1d510e3e3ce838e9d5f0ac434c82b89d570234044922c9d53158c7454e9790b21c7ca2794069d1f008400a80f3039e02ea745c19f0bad3a0e114864c9d030894a0b4e799cf211f423b91829cf33dbc2378f669ceb080c0fd81da9c831c0434986829c771ae42334e2b9092210431a81630b6e387603082148a6f387429b85350a522b1a70ece1d15b614ac5624e1d8a7214b46934e1b84e20ea2706c2a11ea5380670080ef01da3c82700cf7b01d240126ddc22701a608526d6c32f17c135867008d611b7611e46d64d619c0235847b284751ed138067068dbb1c0236b2706cd611ec538066dd8481230136b66d691969b7711f46dd4deb8d5a099a6ddc47f08e646ba6d6c48108ee46126b0cd611efe11c47b64d6188f611bc7b84d5982ae4cda614c63701ae085249cc20312712dbe5b785e51696148c5a24b6f9962148c6654b5b8e22026430884ba95c31d04341499d907648a249cc22703b6485c05a815490d3031c293873b09e91d7e3b587968eb7025c2e684ba8e9b01046f54663811a0b6225ec225272602dc05a8155030111560c9844d843a06ea11bc85704424f1ca2b40ab9ace107410082090c6618dc36284bd1d8e08dc6da8eed015600dc08f8dbd03b63bfc0d884550cc63b4c75584b71ce238ec03f8f0b046a0bbc27280b116c22d6c22688808cc716f42678b6088ab18c431a863316be2dbc2f08b70846f12f402386a1088a12f4a518eff24a23b4c7638eed0b7a359c2be859f1bba0414a3c846d1b1200c411b86590d0e1a2c2af8f0b1c0e24ec99f837710fe0a0c6dd8e6e846f12f46b392511da63b1c7768663083a1cac22a875f0df6229411882371c0e0dac72c4455897a167c6ee8d6729463bfc9288ed31d8e3bb42de8d890062015ca3c846d0cc625e445881050afa356439586270eb6157c49d8933054a21fc47e86d90dae36ec22a879b10aa1efc3a692348eb73b1c776875f0eb619642cf8ddd29463bfc6ac872b041e0804313947908da060c6c48031054a1b6436b88550e9a25c44ca87bf24f205c45708e068cc712f47638eed0b3e3774082857d29463bfc9288ed31ace24e4434866328f211b443e8047083a362402b8031054a21bc03c807f24e921a60828dac897b359c20e872b0c6618dc362899d1d4a1a2443480ab124e37742188c291ac236d47038f0b1dda396411880410ec612f44b588ef086a13246b9d2b11da512f637a86f7097a3b4a6b0c86906da37722bdc7690af523c631886370a9921a66b384470d8a12647528d73133a1a2401f843711e221a447c887f11de489401f8d730d12359c6c482a51c3a35847714dfda866250c4c84d739bfa15f46b94dfd9bfa160c7524dfd9b7a15f473c8eff0b023bb26fac0311b752b863188201041218cc1be879303ba2b826f6c6a123cd152631886370a91379e0e8937a9bc7160c75b4d9784ce315e4698874984b010462b44319bba249c0558f050c6630a46128e011b2e52b490c8ebf1bfa37d47068689098e15fc6f684309bab023416b4dcd90fe24126e0c57f098e386a612cc251bba48647524c25984a3c143458ddd185202ac31980411b6a49e4a5688b111ee10d421b8ebf1b8215fc77f4dc19de2131c7664c298b2e39ca612c2991e09282e34e92488ceb)) (q (ReplayFast.packedGroup 6 0x256e1978aae868f234c6f540eda9c253a41a380ed12b52a0e34c920892b7199c5ca895b1d5e2a6436286970d321b9491d953329f20c44541954d08e63e84a72495b972a0cac5429443045608bc5d786992a664aa44ad90791f66265a83cd44121093ece54287490dc2151a5d7c32b288608ac54286a32a664aa44ad94e2972b03e419584011d5e0c44127953281db5384a7486690cce2e547578a990d2e1a6437280ed29f22ebcaa68dd520f52ebe34c954281db1b9434c86970cd254c40768fb3175e10027d9c2830cd21a14333874904da0c442339535261e429c23e8057280e135425f94f49533093c15d440188020cbc1928a989e5f48148a3875122892e56a7094e90cda19a4333832b150a1d247978fb30d2e1a64370954f21822e5490890792a064ffa83cd07920fa54562648ca6a9a32e7c2918ba69f673cbca7494e1068e5344542874929b23ecaa71d4e3150a1d247d954e3a9c61e2c4cb54d186c60114352832b150a035433686690cce2124423849d01e653dc10a9553276a018c960897d25d14ffe5d483b516194b06031827e9e5f1a5479750838456545283dd535261e11cc8534f2fa9d2552c1958a8501aa0d1c33686671092211c3518f2f045603f4a9f94db1c560854a68804729cd3cbe1a394e929c21a8c797832b150a543caa5866d0cd2555402389972aae03cca9f93fe9e5f552c54287490656199ca718f2f21064b04240847920fe41ec0798e2aaaab552c4209555132e555ca9f83670749555e1958a8501aa1d24a7680fd2582256aaaad0791e5e11fc84155538cc60234aa8c4030181553e5d5832d19a954ee8aa8f5508fe44c2a99d5332a753e8617d8fa0a7ff536c9da93ff0cc54c3eaa7909ea14f41ac17190a6977f4c242a64a9f992e0cbc54f4bbb811e02f2575caeb177e4c3c5de8bbb2a57088493a4a839f460bec853432b86564c941978a82aa3f0c94a8f4baf8d2e19a407c8dd52a6a54acaa68baf08fa553e1719068aa9b325c61fc325187d4b16390872319cd314679a90b108fa426a5d7d2c51e7211f485a4b95865a43045c9c72317392a165428325065a2e4a190cb95175e0c846284b95864a0cb45ca554b992e0cb45cd5549994e333c28b8cb4aa8f11e47d155398a2e338a856c1a907dd3ece3348ba92a72329c9549233215a0bec3928fb319ae198c04684070182011c40c80b29a0b34143928ce2816702cc857909f098e430a856d0ad218954e6a9a82a52a724312542ca85175154f6033827ca583199c954953d0cd2529ca988c97196a1474667407da58201f21ccc06307312ed63908723176953263a494c91c55551679a828d20bd550e188954081db03bc07683112a6954f6a9e8c96aa8343041719070a48f1e7492392509f673ecc91d553f8cce4aa4a9ed4f929e354d4a7882e320e611e4835553ba0ea0b847d6553985c641caa9bc0bd29970364a6548b58d5a38c445a86d681db03b40778dd52a6b3ce41718f2caa670bec1718f9aaa6342d4a9582fb062237547d3552faa5a2b6e5658adb0a2e2b1aa96ccb50a4a333aa95d0b505c641ba850d52b1596145456350979e66428484b552b8a4232d2a64ce2d00225322a94cccf196a335411180c70a4a215c27a93fb0c8547e67c491f91ecd536e10294db062d500622491baa7ff4ffc1059400a7ff21244238841042a4ffc1d5440188022ab2542c32118950cae19593251509546e0188c5692ff1d24424884708d64aec00d897ea097546c8254d979b2e01e2a93c7490a8d54969718f88aa47474c3a891d49c571d2471555218a86529aa8fc723188154762248723085a461aa8dc7550ea6416a825d04d0ea2412aa8cc0d50e92545e11395158a8e03f2a89c54b1ac154461178546a9d353a45f7550f906621043ea428fa17e0a3c82f550d90ae542e1108642aa13035c2a080fcaa0f506c05b94d0aa0b1514a535503830e4a1c021815729a2056413f550181de2a3428c8a8aa9ff13244bb54fda8fe26424bfc065272e25fc18b4e2b9c76118c00d80dd1c564e5c1ef8316917f22fc13352899176240c9444399873209faa7dcc050e3e2fd2a76d4fb0ea653b2a7dd0c50eaa42d2a7cc4fd00ce119aa7bc08b038a0302a7ad211215d53ce1168652a9e34314a6b8f38a9df36b454454ed8ea242caa75c44927822fa2a74c6a30d2a5362a73cf35213611cc85150a188e64282a72d09f05623ce4239847d214e42d427e80671c59538e8428751210524264848642a9c30dcc1a354a7845e19a433387d3294d537e5f893d9179d53762a287d2a96f52dc5f154d9a9b242faa6dc3df012a4e5aa6cc7512181535e23c90a6a9ab0ed45c054d38a7e194aa68c20b02aa532e0468316a99307f40e69239062d52e699e8642a96f1c7c5f9432797020c9c5e154af888e1262a56c8bd119d510ea2194a9841603d2a53c0fd01ae1d2a97cd2f900f1525e90891c4a92b18542a65483a01203a47c0545997860ca4543545383ae02faa28cbe517d62f8ca27c5ed25bb12848e650ad854a4b721a3c3472159391e1358e469bbf22146ef54438cd2199c424845b01ea30a406a874aa15b1a8c34a90bea13b1e743e140b38166427426690948167132426f90ac815f02cc00180aea87700440329452a80f00d4a03432b86562ea2a1cc525182d50de38f8be2a82f2a1c1988b80a80f) (q (ReplayFast.packedGroup 6 0x1a8487b400d81ce1d4414186e528b20c1c3a48241056a0c44476826b057619a437c9211078e144c5e794590e920c1c342873915da0034035c2c31eed00360a6841128b20c1c1188033048e22a445888bd119e0b1c76c800d00d62a1a073c6e528b2090415a8311221e0a0c3729459060e1d2412082b5062223b413582bb0cd248441e38513179e51643a483070d0a1ce45768da90066039c12391cf295a22a26d4c68510df3de4161c8cf117a36a2073c14d0822516418382310066388445488b1117a233c76d8a8713ee01ae467821f00d6039c5f28559010a21bc0ca82c291db43ec8ba88ed221545d63aa95011f2143ee33486850ea642863a88f7f221200cc12388a9117a233c90891c291db19a47c091d9006623b445488bd119e525a6cbc0ed02f6365c8ba82dd05ea0bc412084010e92152c2008749153e428487d51759b2e100454f80ed05ba0bd4178817b04820cbc3a48aa30a3e152c87d5145a2223d2c23f90f8a1f7199c7c0917522160c4415a86972992466423991b09c7b1abc71e50f397e2436636791d29b2f365c5f750d78e92305c86b8af5878e2bd286bc52100e63dea6cbd4590e92152c0bd80ed0482365c7d9c6950575365e0bd80ed1b2e09047c6c69505693a361f883ea9b2f53bc1208d9717e21b3ca2c87491d1a3d3629c851f15193d0e87990fb08e63d0a746c2ad23a5365ea2c874929de1b8c15a826d1c761a846b0417b82f603b412092091b2d315e0198c569b2f2fbc0bd8fa101da2e0414a8299052e3a346cb4e97a3c6403427191a09d1b2f8c193874917ca146406a873901ea541410b822b044e2fb45768b2b10b217ec9dd864117ce258c4c487570e3e1e3c5f94d97864e1d247d080d502f62ef607a951101f12ede21691a295d704642bc4939a8fa3d4a1ccc52317190796888869721f105ee076817b05ba0bd449c81e4862b064c9f4940483cb3e840bd80ed05e20bd416e831522f62a143a4866924222e740f2822f01aa199c07e950517360e649da8e2b011a030402389879f161c5e8d184732371113686b87171e790e66333825525521134a7c83990d2e25fe87f8479222107963a48b9f045e03543368667109220ec4238833016a02dc0f381e5038a075c5d682150ca2176496087370a8a2e944bf8ba3173617b4a00431582f603b416e82f5062a24e6142829707333d2c9548f3c862b03b47d0817b150a0c541cc8ba90e920bc404e866910760cb4a688ba7164a216410e9211173a17ec320895f254611540dd8ba5031a176440c8e9717591c5e23990d8889b199c95494f91e9643e423990fe87332a143a4830705ba0bd417890f12552023486982851752039439c94d1174e2c9442c821d1ec20e642ee86410182258c023898922c24cdc3ab4399907620cc40e917d0bfa2eb218acfa102f62a1406a874901da0b7417a82f10cda19a433388491076211c11380b5016e079c9088315228a07940e281d703a208542ec893925820e642268295050a4332226cbb717662ef428b8aea87330cb45d38b9f15d22eb45d285232a550c5605b822701aa0c1c072866d0cd619a441d884721e24aa433190d32836067414283eb0226494c028806522ca54647b086af08da00cc6cb417b97de05ec18a80ed17020a5c14c82950cd20c9c3a48be507324d545f1921116563e343058beb09423d321ccc0ed17020a5414b8315296e3d520bdc0ed17023e845f7828505320a5404e832717da1d2442c8be50a460e641f8817b089a079606a866d0cce21244238227016a02dc0e28407042a079c0f2417b87e20c9c3a48be50a46216404e866d0d0a1ce45f9817b165608748c28fb312ba257c4b1803d123a4a8c4c4824b08aa498c3ab88a903de063c38f8717244e4f7a1ccc3270e922f942918859050a0a6414a866d0e723a345f9817b07322caa18acbef240a03b45c08297050a3e841938987228a1e4418a4f8d8d2a1e3c5f386011f190c5659583f1064e1d245f2822f0cce2fcc2058be30e3e269c5f581a9062a3cf24c3c98724df1e445f949879f4203b45c08299240a08bc14b8285052a09044c38b2b064e1d245f2866924de0fdc5ed94a726162f8c38f8f3d1ef24aa42508e6317d549bea1b9454930f2144193874917ca035433686691092211c39c80b5016e079c5f19211179e1c7c28c8757130e236ca2d8be90e6e08540e3819f28a148160768b8105320a547d0920517de02741938bed0e9221645f285231d1a0fc48a2844d965608745f185fb0c82257c951844d032210145ed4e8d864e1d245f2852310b220ec419881d0f0617747468bf0a40b03b45c08fa1240a2fba8a2c667228948161428299052a19b45f68bf302f62cac39c83270e922f942918859073346144b18989073105ee193874917ca148c42c80d50e72210411380b5016e079c5f18bcf0e3e17e43ab8987131a236c4b2892528b619045f481e90e6e05ea0f2d2c1272d06f60de81e5037d451606a8227016a07142018315272d429e117883320fb144c3294399a86e1d5a0f3c849108e4854a0d8215272e066413a802a82f70e6427a417782f6079c0bb507b83224c721ccc4470b6d0c5641d8847106621041cc8314a0f317f48c292d524dd3ece2fe9185254a06fa7d0c32b282e2fba5d7c46701ba0c5a5cad53d00ce1d2471d4001800210d254cc32f1549) (ReplayFast.packedGroup 6 0x7367e1872700d60c9433780ed05ea05ec120800d089a0ad403583250cde03b416e82f5001a03940bd828304821a1433382551f6624e41888d9729f2444401990ff039a49e2226cfb30e92325406a82ad276a1a5c36283ad050619a434288470e720eec804822f089a510c12e94cb119e198a226cc9927b2316a12ec44d0e2e3dac7b9804104b9402666893d918c9325628994a7192a147c6594ff787c608527e1c7270cde05ec1e4866f01da01ac0bd8ff70c720bd47e190091ed1331e66386cf192140263a482dd05ea09042a389389fef19bc076806b05ea1b147e1c2210e723e3657a898e8e4f01ac192866f01da0b7417a8241001a05ec7c6872705753eee2a1931e8e4f1a5c072828304821a1415882551f661d2413683111b2e38ec39390f921fe49e402b847325053ece33486670e9654846244f8d85ea090439c822115ea263c7bbc6c505753da6192954d0d9e313257ac5350a4630fc3a48c8c931f21649d3864280d719bc0bd80ed048201ac37282bb131e2bd4035866f02f603b412086e505760f24035866f001a05eca82898f185a088407682410dca0ad412a82bb18620eec5ea94450f2a237460e89650f2218fc2fa8c32984317fc3fe4c09984217e46044e878a5e2f8a4c7c66f02f601ac00680ed0dca263c342828301ca11b47438f499f121d447c54f4181ae150499a4e8780663a1a4c7c66f02f601ac372898f1ed23d047a44f698ea61d547c84f498cde0034035950517d93d06337817b00d603b412086e505760eec1d6885927363ca60a68bce931f19bc0768241001a05ec03586e505760ad423680e505061a143338033048e22c4456887d119a01e41998051060e0eec140486f8a465092255d1fd1fb23f2c2648fce80d72fbc5f08f29131e144c337800d10de3ca4337817b0792263c33486670e9613e403584ab17c62fc436786951f223ddc2688f228957263c337800d1e52144c0bd84ab01d901ae794898f0a2619bc006806b10df1d2406a886f177901ae33780ed02f609047c6866f02f63ca415683c9131e19bc00686690cce1d2c076817b1e52144c0358be309f213f45f886cf1e821a848d04f4188e63fd427184cb23553ca633780ed04823ecc0bd498f8cde00340bd80ed01f2529c4c784ab1c4309047d94bdfa35a11cc8c9498f97c214d45f6497f8992263a467d43b1c5921be076817b001a12ae34a806b850609043348667056a01ac183874b1baa13b443794f926162f8446787511f124724886841f0d0a00cc12388a9244e08c437c80870956132426691a1008e10fc8db805710c6477c2cd858d20a604148ed48cf9f162f7c8f1486f81ca199c5f0886f0ea2474a437c241056a0a0c8ec8e210d9e019c5f883c3050101ae12082b501ca0a0c33486850cce3d0407994f9261621bc6ea8bc512fe1d44467806b1e91233e34288ce90df19a4985866729f2095434288330e920c4443787511e52233e0198247115222f488688cf23913ca67a48f77119e22f44548247005a010401e8f691e5210fc2a3859b0c9d21be334930b0d0a3f0c7dd886f1b2d3f0e334930b12ff1a147c58033048e22a445e8fc3119e25fa7e1d1cf08f246aa7ddc033048e22a445888bd10fa01e402b90ff119e46aa7a0c0e51786090415a82830cd21a143a4826d062238ec8508e21a3b23e048d88245806638840e6c47900ae4a0a006c17b01da003412281cd04821b9490682b5062210025dfc179248a1efa0e6c0ed02f600340e6424581da05ec00682450e9210040e6c1cd17dd0916076800d04824824122425d9c7a097493c433582ca0ea2122cbbf0d2e19a4333874b01da05ec00681cd060e0a0c3428245048e22b44668334977f152c5df4f179e2e3eec23c8fc2977f03b40bd800d039a2a4c60086690cce1d2c0bd80ed0482435c15d498588e63fda490c855135920b602092788dfb364c45441cd848248245f181cd0e3e49ba0e6c6a103990e3601980391e490736a2c874917ca0a0c0e686e504820ad41888be30a3209ac5e78255057608c43428245048e22a454394590e921ce41c68d9701d23f121c6c9f717ca031c45e8411075a18bca2c83070d0a233c2798921123a248c46d898507922fc442a879d0eae20b41c686c70dfa1d844b541cda8b21d2418382830cd21a14a7781cd1e821a5c1228247115222f4804854b17c61c647f59233097201fc06c82c7177e0c5a804cf410dc62fc442a86970d8a51643a481cd29de2f9439c8757131a24942a590091f02520c8cc8a8b099611cc2784f41a8b21d240e694ef060e0a0c1208685056a0c447a087510a96401c8848d6d258e3b5a7a0c74904820ad41368e3b0a963cf67c091d908f246c26d4d0131e4a11e47fb41e5890211f40f24d979e960c4479e4bbf8e920c441368e3b1e8524e615a831122161d5488841cd9e9a2fdc2938a88801b24e400684010e9203b416e82f505e205ec6cb86e5048220cc15a831121e202fca2981cd177e442c328952e927300340768d9702f60cbc200874915460b7417a82f10dca0904334883b056a0c4487880bf24222a84a2981c5220e12842ec8aa891db010449c400d82f6365c076800d17dd1c9e01980411e810b0e39388ac81cf1b9424e400d84821b9415a846d050619a434294590e920c440738751001a3d240198247116223dc908910529fe))))) (q (q (q (ReplayFast.packedGroup 6 0x21244198841126e4f04327846701ea004400d8571838e030203acb9500ea00343a3857108da1bb43a4884117021b4c5f294592986118c8db54d5869e0e9aa61c841225f056c3b485b4972b3e8414c87430e8e0034448c9f90d0501d65f7800d1f420a644fc92eb0ef615c43a48b8117ca147c0068fa1053227e49758aed00ea1b4c3a3846d0dda1ce44208bf129aa22445f494c317ce44bc5ca83cea98715948a79255079d44be2368be3087a10b48974b9582ca16dc3a187470e9221045ca8467276a0eac00d835705b115c67d08833298615c49a48be08ae32fbc7d094c304560a6406a87430e8e00345f080f50e624acc2b88b8113f24bac3bc86eb1e920a5ca6c4571801a3e8406a822b01ea4acc99a8be30e864c2c28982990e8e20ec5c089f917da2f9c97588590be6117c5f4871712c2251c4ca8571078a2f3c0a9879f0b4a154c2aa8beb0bb60f2c96645718dd62fc470686d10f360eb43e143c582b20f14943445f9092210496d893728da15c4045804308bd530e7d094c310664c9c5f054e38f024baa0bcc22124c605e44b054e1a4c62584a6fc99528654cf61108121267a4c5aa61d4c31f420a6400689f929931dec97554c397de2e043a48aed17e22fb45f294d50da208842918727295b25844ca87c0a94f1e743df54978a2a303a502c5b1140951be29080c721fd4b8e9719352903f11ac24c4299847a08ec9da428f851e0a6414290de8f8b4154a378f948f831f1440f87c0a9131d0ca41c00d0e613bc62b292549c1b3834778546580220a02a2dc4492379505e4299416a8b3111ca7554518bf22f8aa26cdd505ae02449bf544381c60852a1dc21d14f1505e2fc863a982717cc2fa8c1288ab087431e895f01524a8c22a540589ca3fb281ec5b7207a16c29f4c09105ad48d65f68be517c62fac110926327f648d29efd21f123e48d29ecc5db040616e29cdd39b2a814f4e17a90b0a78f08840a69204a77f033c87fc15308921e7c87f539da9e24e6e16e82f5221d4d4e79a82991f114c3e9a9930f182a1454606530f8a524c3a9a9cbff17ee145c5fa530f8a3a301a971c297217d4186152828d052e4182610c84f1841227e05483f90242227a963d4f91d8148369069532a55317fc952c42d09d5393e1108e4f104649628fec3bb23f94a263089368a4e3530c3df526f8f3a51fa44fc7250c0a06f444f87fca4c7215c3215253933e1fea902d33d0c7947f61a5897ca3f305941d54e678432213c2fe93d31ccd476e0a985a4a3b3532c9cb4179829a224c4ca8179054a42728e7d51b297146c629d85231519373602b94891b9a01e2832d0651f3a0b747db506585e60b84832518d8d9e4f628bec757277e1f1203bc53500ed45d69448e3ca217053442a9425286a1d5444a89992139442642985f5268544160fc85d6a1ff4e7427a50fb8bce12848c650f785e20bdc7d4489188922484448894903d2248c27a50d7844e30a2448c14f124249c40bc476190664c9a37dc52307af08844c741078f3a053420888550c5e27dc4f994df02f21b1c44888d9123a21cc4b7838f09e60f5c08386fb0ec2235a859c40128b1428628f852b180d12262168488a0f721549e3503d82be15e2804d03b208211c48294fc3888e3b027d9cf8d17922ffc3a4851f18293e3629a8be0801b1a6c0064921829e24827b5c69309393cce1a58ae4936307b44d84c95992a0a9414c8f329c5705341c74e2180f221dc4334da9843a0fcc9a94d978bb2174c0d18576992b42cc14b8f7e95f333545868ccf130b215c4674939aa262a7a490c4490f36169a467c22112d11c9e42c86428e2f216431d468582420fcc83d438d885a1804090903c864f182c2ec425d97da2bb41108aed17da2f3c5f28bf110b2148c4b441e5a5c647e20e6c6cf124105ee200945917dd03b6542832717dd01de367898e80d72c341928af8801b073433780ed00d60b7417a800d01ca05ec141824100ee11b437282b504aa1c9c1888d97289a444203bc66f01da05ec03582f5039a24e471082f3001a1a140f2807704ba0f1c580407781ca0a0c7da8f25071a0154a32807684bb19bc0bd80ed0482003403581cd1272079415a8697276a0bd406a8749060e0bc414186690cce211ca6586630e2e261407988cf1c5609724c2d33516191c5e49c866f001a03b40bd806b039a07949da86690cc6532c12082b50d2e1b1417a80d50e920bc414188470e2e03cc467866701e638ac183825d8d0a0972467c6971ec2458423988cf22c91c5e39c94a7266a03f458582171f19079617a82dd1c4203941418255055a0c446cb911103ca51320e6c66f01da01ac17a824102f6073437282b505ba1c5c188910e8e2f19bc076800d039a01ac16e82f50cd2199c3a585410e2e03e21eac04108710736393866f01da05ec006806b05ea0b740e6874901ca0a0c12086850d2a0ad412a826d0622365c71d911103ca00cc87f805725f20f5249cc66f01da01ac17982dd05ea0904006817b0cd2199c49c82b52a9a07946ea80f929f236a20f2c6671e96444423c81e521fe53e488549398cd2199c3a5866f001a03b403582f305ba0bd434b954d0cd224e46ea80f91e4a3fcc27e898492733d2c0f290f908e6442c27e90fe8e4f19bc076806b05e60b7417a900f0cd21c5e6ea910e839b19bc0bd872707920732226d22f02cd) (ReplayFast.packedGroup 6 0x8bc32885430a8a2f94232940117c14b1e11788491076211c4198841066a4c0c99392c70ca554065958bf1046e4c1c5f654f58d760ae2983d30728af1e4c5f9538f847608fc1d2530780ea03b41dd862904322154841883b0e7221042fe934312ba238c1ec897d074e2fa410181fb04161e6ca3f8bdb01ea0fbc2c4c70b1ba90f6619d834b07b22f6a11bc00d107620cc9838bf117ce2fa42c48797081208dc5f6861721e6207211bce87046e154c2aa8f6317d516269838be917e22f9c841800d10662cac090879729de2fb41178be30c0216242aa938f17d51626a2b8589127a2512a77c8550242053c3cd85f7262e4c6c4b086c50d9e251c49f8be10b4e162c223842b093153aea3f87db07ee267c3fc54c992a226aa998c6b10dd54c1e03a80ed077625f41a688331092211c41d8841066a4c0c11d933117da00343cb836713f21a0c983860b0af249529a5c6b10dd14cc603a800d109220ec42388330e72210442c822117ce4d2c5958e870c8625744af891d13064cc419a897d04764c0c1a5834d178627e45ed86830e821c245f29389088e0cf42bc928917c62fcc609871f0fb61fdaa2cc8590bea3d343e088230ea21fda9a5c07510662f9c42c800d109220ec4238739108217dc090931712c2257449f891d26620cd411d9303178627e4341874117ca148c9c48447067a154c2c4533180ea0eec07650f38e021cc2841c07521652b863a28ae09f670d4c1f54f4d909e1efa1c8c9991322249446c84f522ea0e4203ac07517dd05ce99d81729c8f45b49a591609857006401280c093e740ec82084731e4d112e4248847245e051203ac0750e861d1c006877b29d5097682a875120a501d6006825d00ea112c4f98bf09833537406a87470e924dfc5ca924908c65492608c5691d1527ce3a394dd0dd208bc08386cf0e861cc43a4883313e62f8a578c26b15bb51641d249f38c9e478c30986090e3e12d46158c1909424722225c25d00ea53742258c03183e00343a387430dd21cc421e8c11085a229448dc7512345112e006825d00ea537421e87470dd2112c3678be717c6229621691a08897097403a8107a9ba2f8203ac25d00ea1d2439c884108963d345f2810715da391c5e783c723022a1c06390ff17d11c760ce8ae48897097403a87430e8e1d240068833020e2f94a758aed0eb24c443988be312360a0c1e3818726624d1409a8157017e11ac4f989f7150e2fa459580a3201e3fd47908fed0e321c74225803515ba2292502d1512256138c7e9491b878e4602434c4a12395041e3a18747001a53ac083878117cd041e434884100ea00343a3874329d62fc45f48a01179e2a1c3a48be50e722f8c93985270f361f0c5788a05018e087c42a871f0bfe1efc083899901d2252c48d84eb0b06515a502c21f10aa531a500c3bb140121a603a87430e8e1d24006884117ca53ac5f88a8713e21f0c5e7879d10aa1da43df85b11332111c492886893e309ac0b292550eea0eaa12ec25d17d9250e06a874921050c4e15c8377056909768798307062611b47d9807504ba27c442087491285280613594f4928703542368be515da391c8978bcf2a2e2fa45959383043a250c4ae872693e3210400687490e8e1d0c189830708da3ecc879829904ba08843938961128e01d44f8877b14021a0c9c18429084a28124f8c0d5108227c414c94c893e300944f8826b07864e5c1a583a4a91b1b3c3e0425da1e60354189846d0e9209748418aec84bb00348798bf10e921d1c189846d0dd203941838fb300ea0a0c110926312c226544e687c304b943ce00687470e8653ac3bd8749062600343a3846d0a9e0c1c7d986e921e541ee1e382b886270c4c5f64af18d961c7483d435784d60eac9da83570cc5273613588908667010c0a2431380ea1d24006831306662bc406a89cd045603f42df8546939b1d0c3a3877b139944be0ad948c95e353bc57685bf879a46da199c313225e16fc5788332a9f304ec0c34af181aa1d242898523266a2bc21c9c33b06a60e4c331825527691ff6393895f1306216438f85f90ff953d61a783a491230eec15c4333908200343a3874300ea16fc44880e510b218a4141830715da2fc41998be91c8e232c3cd8bcf11a6062c5f194f5282e49caa7ac15308221ce44b0895d128e236c4b785a50b4e38f41c981091cba49ce3bf8bf291230a6444845bf80ea1d244208bf117ca2bb47238bcf0f3a104429188590c5220ec39c8a8717d2088c063927302a61c9c24f896112ba251c4b788730b4a06342df85530bb62faa897c313225d53c6115845f26fd44be3a18747001a2104576912f29d727d444854e58aca27ee2da85b102c6119a189c07506260034a7282990e861d1c9f089fb0ef61a0aa74c429084a16c2a72c07529de4f861e491b68f8736845f843138e920c4c5f88bcf07664f821a3d4b900aa2584018899500f21f0c1a38874a987053488591cf919e31668e7909c84bb05a442c8333179e0974465910b213a234c62c529f86a64a7a9f0c22110b22fc45f28bcf0f3a148c7258726a7af26543df431380ea09ac006884127ae4f841d2823d062651661a7834b25d600949cb53d7877601d29e0c23f08521dd434151b790662104501c6e70fa9273e46793d7213927364e689cf0d0528065008a030d0501d603a8bee972b08ac06a87470e92)) (q (ReplayFast.packedGroup 6 0x5348858969071e25bca5c8e31020622dc72e48d798c2318c365c60f18211b1e110926312c2265446d895d10b218a459b89d713aa2d3c208879d029a42741c7896f28fe52e436386cb02061f5c46b4af990b241e4437cc6b029a4cf43c08cbe876308849318961132a21645cf8b97076221bc0a691ce937b01d41968347108226f45008ae8937b216403a832d068e18e4314874910761ce4420822114020d3ca68926312ba2be41d683a529aa25f4188820317460fbc3cd8b9928fe26f257cc2210c7201d4196874910822804a68926312be260c4b0899510b2233c5d18ef1174251644dec77f1759233e11094e086af035407e80f903f60d5a1ecc1212639032e4de8cd5137a2c3446789bd019618e43a480750656319c1d9952f07b126f603a895b00ea0cbc53988cf00ea0cbc065874906562a8c54d852313730ecc1ec40cb8196335406588cf1f420a0c1d6846d18ce2ab442b86390e920c1c39c82232a5a2be493189612a52537c8ba40cb80ea256c42c8075065e233c7d08283075a11b43a483070e7229cc54d89b9154626f4110814d10de148c9318969297201544b0895d0062236ca6f891d00f20e3c8ba84f510ea040c06548cf90823e845008347801a4c6c9c1829925d64f84467834713a60ecc50a4347a6364e0c1a388cf801a4e0c14c8a4525d50d1e9f0800d05324bac072828308da1d241838a4110ae28bc4e98a150a460884931879d029a21bc1a388cea7c300349c18add85320354420826b07762b729e0c857145e274c519852304423bd6931879b1de94e0e03a800d26fa4bac9a98074a6fb28f419789baa6a7290419789bea63701d40068fa105324bac4f4ca41065a27a2983c23d047608fca0552ff9082059497f833d084a4bac11d823f07554bfe3a18747108210a49e092eb04760eaa971c7790d054b1e1139508a5531ac437643c182b20f049be818106d20aea830c15907824a1a7b8c44920c21b547b852a5a5c60a949a95273825a0602938c23b04720ac291ac2971e75485e1e38135097944be30b84091039420e317921f0fbe53227c6cbe517c612845f54ea9829a1e749384e8783f616d26d0d2b301f135660ce8da0939f069416b494b841603f22b2d4fd286503ee10580fa87b30884931931907b101d603a8bee87b3215c4e741f78aca16d203ac0751066210484181f701da2bb41ec83cd030e4a1c1e287d50702055c358894a87b320cc84183d903ee2bb49a48be1045600345f886cf269635644d18bf3046e50a45f14d59801a20cc84183d903ee2bb49a4934b17c22fc43678be717c626be21e88a492970a0415843d980ea0f640fb8aed01da16fe1e394f887b30f643c3807503ee2bb407683c70b7e2cac09a81868b7f01d45f88bed0b7e2f3c3ce80ed03ee2bb41e38be710b2420c10e85f7262e257c951871705721b1498d47178456212441d884710664c0c140805f02ae4dfc10a8181013a063408f81b68b7f01d407681f715da0f1c841822b108205649be836d03010f6603a8be717da420c0fb8aed01da21045f985f512960f3489785bf17d22f847c6871712c225744af894711c6245c4d78b2b07b22f3c9c18be501ae4dfc04e8be30e3e4a924d7cbed0bea2f8438b895f122e257448e89af17ca545c0629216929701d45f38bf30bea2164314908303ee2bb4115873917e23a1c6ac8b2b129604d438b92ff262625740ad8da117d22f6c3cd947e9ab301d484181f701da2bb474385f510b218a411588491076211c419873910824c5c4ae88e307b22f3c208879d263653ac4b786c517b61f6415c8beb26060a040d48d5887b305641ec4e878bea08ac07683ad07822f3c3ce8f4d133225944a587169c971b3c45249ab824210b481d444b845e112c0218bbc83ef26ac0fb878717ce00345f982371c962f845f1843d0e3e2eda725c07501da4f840fb4da19076100ca0c858903b126be11380d701ea2f8c04e871f255126ae3c681f687b30f641d341f7a10601d441981f70ce619e43a58fbb17e221540fb883b0e722fb4314822113563a1c931895d135e0eb46d0834f12e625f45ed8be90f3651fc93949af80ea2fc45f689af179e08844d58e8724c625844ca9083044e21540fb86730cf21d2c06b884128662fa40b280fd09fa16da4d5c1f70f0226ac1d68bf11b4207dc1a7897d17d22caca778be6935701d45958bf110aa03b40fb8841135e2f3c1dd834f260e0e9c5f38147267907de0fb8bf10f862f3c4d78bed13564d544198bf103ee1f0c5e789af17da26ac945800d0f2d26ae5f881f70f862f3c3ce814d165626ac5f98793043221547258be6935726bc5f6908310661ce49938be313562f82725c12124e126be110879d10aa3a1c725926293571c7c295918c9297144c291852f01fa035c60342378e021cba0fbc833046e07dc94581f717e208dca2b8075107625cc5ed8bed04422154743864312ba18a439c8bc328fe252c3cd8be892e70674201834b07d5252e4fc884100ea03b41dd938f17da3a1c00688491076211c4198ea9066a4c0c3418741246907de03a80ed046e420c4208b2b2a020eec70d92c728ae01d45f88be9029e1e6c316800d1066420c8798be30432215439c86050e3e2f0c20994010c122fac3ec8193135e26ac4b988a112a2252c0fb80c50b86169c5f2849f088e150c285540197d2) (q (ReplayFast.packedGroup 6 0x51dc03a832f12b600349be935325d6032c555874915460d1c3a18aa5069e29e430b94890ed23d8c5548aa1096a1c8c1d8c5e725b90d3e03a832f154a00349be935325d621547d08841043204841a7876b1d52531c54d8aa704d647e21c7c00d21e50d3e1d98a0115350d1e03a80cb001a0d1c1d8838f069e15a6419928a869f0d1c1d8800d00ea032c1c7834f19b232fc65594dd269610f47258c9a869f0d1c1d8800d00ea032c1c782370e42537421e834f197a32645db8ca8869f00341a383b100ea032c1c78749046e1c84a6e843d269615a41a78c8d1c9632b21a7c23705324d2c2b4843d069e4bac5138e4b14610d3e11b934b0ad21d0c3a4883b069e1bcc30688698ed23a2a379c4b510d2324a365c32d1742392caa54569869e322a1c7c227053203543a4883b19a228e46598cd310aa4bac390838f194a14643658cc90fb217b425080f50e9232cc3178a39044e0a6406a8739013a02dc05a81e718ca10443ce896f122a13a21c7c749196618bc66888551472089c14c80d510761ce465c80f5016e02d465281e718ca1e741d9814d1e9a26444c988d928fe260c1c78c8318420cec0ce8e8c87630d1c03a832f019620cc555928b107601d41978347156200349be935325d615a41d88aa08ad30fd43638a9c876301d41978aa515621c843a48aa30c5e00349be935325d6256c42a8fa110761ce44208c21133e28043638a9b24de2a721a3c07501961d2400688330ad20a6437988db264e4d2c1d88a45196e33645a68ca925d61c84428821907f202a430289a7135233341a38c8692d3118ca2d43b190664c9c14c800d046e538c2118a2718560ec451548db9472538a379c56901aa003411b807501961d2437988db19b22d3465e94dd0e42112c9bb48db801a01d406585690de6035411b874911b62d3c65f94dd02424d2c225825c91b7003403a80cb065a15a4379829901aa08dc3a488410e42236c4b494dd2696112c4eb93771682276436792eb14020dcc59b83b322a9275e3a48739108228c46478cad25d6147c5008c61137b0ecc8c6496990aa2c945d0889f1739236e00682370ad201d4065832d0de61c8414c874311b60bc497b83f907ea53745a089d9167e4d2c36792eb253e43141bb82b891b703543a494dd2696112c8bf90350d9e323c0908b408de733445a48cd31972215444f8ca48ad3003403a832f12b64d4c9be8ab114f24bac2b48781153115a642a889f15410ec63678e9686af213c10c81211d510d3e36791e2868f18242b49462837717740dd40cb868e2c341a3800d019618e43a48075065e2bd44e989d114e64bac06a834f2a2e2b7a1a7c3d711b50d1e1a38cd501960d1c0068075148629144ad92eb0e921bcc06a86392a2e2d341eb877f19b10d1e065874906ae0d1c1a789690e9254e4676434fa9320ec21a3c34f068e003456e434f869e0d5c1a3800d01964d2c3a48075137a552c4b4c51d19690ec6633822124c625844ca8857294d0d5e1a3800d01964d2c03a8af507620d3c1ab83ad07662bc486c8c5a86af0d3c006807501960d1c14c83b104422bd49318961132a0cb4072934b0e860c1c420896906ae43644eb4af1853203544208af093af22dc62d496990ae1d249758a270d9e4f0484e92ff14290ec6110832d0e722e6c5c98076869f032c31c9526868f088400680cb269618e43a48075108247bc2a7926312c2224c1958a9f270643645008c67076649445564179808a48e2065c3b1161a0ec466a83b1068e21040bc8a01293221041a3817914020a0c1d880cb01ca11b431c8749060e55241a748cf919e0be416f90e4919f43841719122869f319c110926312c2265442b814d12d23164a1241798762032c0069331069e0f3c0bc88cf01f105e61a783b10a2605e2467d2b31c1a2ea20bcd3ff10ae319c0bc8ba8869f0ec49ff800d2662032c1a386390e9255241a78857119e275c4be8cc493af0034879834f00ea275c95983730efe2be417c82f117523ce415290c495f32ea466b8ca70e4a51524ebc0d5108203d40fd83ab062248341b789d5a40e4bc24dec00d01f24acc64a8ba891af51048f243b187622c3c46b877f068d235e03a83b1068e1d2465b8523044220ec66c88d707ae2d3246bc6c7190e0fd43ed936f19510ec603a83470e9220ec39c89bd07622bec582879d0a46235c46dc77f1621235e42c86290e420f5c56f8b030bf21b1c57f83f528fe494a363c40311890d761ae836305750f5e1fc9078876326f442c80cb01aa0d1c3a482210762144c3aa852318be0ecc84e80fd133207e41138965168a4d0c98b85dd16de4a5465643b1937a01d419680cb01ca0d1c23687430e920c1c39c83b10d8e0eb41d988d707e20be41eb86c505724a7c62a83f50efe31aa46bc77f0766088463587fd18b91b1e06583070e9211b40728075065a26f41d883470efe1b1a45bc22124c625844ca8859298521be99e81ed07b11b1e42c807501aa1d643a1800d10761ce411b88b707e20be417882df10de1b1c11380f5016a2314331939721ca0aa483a48c586a64ff2437c3f910dd22de110926312be23144b0899510b20cb406a80e50eb211b4183883b0e722be4363822701ea027445b8c6b1956442c4b4909d0e46095462b93b5057a0c1245bc22124c6258446d895d10b218a43908e4f24ea0f5c46b84110f3a) (ReplayFast.packedGroup 6 0x332c2ee86170942333caa493b310ae08849fd9342837f112c065822700ea1d840c68cd50826031c0068cd7109e06fc0a08d59190a0fd42b48ccf0442329c2fc87250fae4b543fd41bf99ae089c41d8cbb037e333c38d8c850806079ca0c41bf99aa335c65d884f10761ce465387250bfe0afc665862b0fb21fdc4cf81bf12de0fd43ce8c8512e6319a15fc60d294a3a2a0dfc8e3109e20ec39c862b0fb225bc3cd879d198a319c4b983bb12fa321419d928c819701d43b0818d08963354063884116960afc66780cb197606fc3c98cd687b707e49e841bf80ea333c1fc8ca70e4a399a065c0cb075a52640df8cd707b61a1464243db86962b941ecc203074d0d1e0c88c84837f215c98b895f254617dc090821907f2399c17d81be857f01d44198b4b0432003441d822f057e43cc65387930152335c42783f90c0a1c9418a86cb1996321430481a90ca240442ec85430e12484215fc07510662d2c10c8a41147a104c006883b197604843db8cd721e6329c0548601057e2074305877f19962b843158193196a06dc06788972546228c4a7814f029a487c6628c6723fa321215fc075169632ec65386010152048410c83f1080a06fc1a38c85112e0afc0c888e307b20f6c44f87df204e182c66547b78f6e329a452d4230501227e02180c1113700840a2486f9e6e423416f906e86af0ecc1ab46cba746064436588e505f64d3a3fecca51966188466484b525b9079e38581e68faf213c2fc93428f6f213c44f4761831a031c62540fb83f603ea38dc7db07ea4962366c5fd27461b2c47282fb113a36a2365c3f927461b2690787fa8897031c200807487b302a409086011f263f041bd881b24190ec62fb9204869f17940c98c6883cf0b5c04680d101e9032e42b80ca831b031c03a800d107620cc19290b303ce31341a790f30762429c0c6912f1661063603a8325001a43cc3c98c45076630dc1d68c412a3e21545428739043204840548601031a06dc44d89890eae1b149bb83d787020aea1d8c075018e42cc1a783251882547c626885510661ce49938c3f1ed214ac8be434f80ea031c1928c4d03ce31241a783b10f2631121d8c075064a0ecc61b822110aa283c506800d107620cc39c83b1166210244b98c3d0efe43cca8f8c41081e2b8494d852f0be6310c623898f0f6e420a1d8c2210bee4c5c090895f254606341ec82f7036d06360c681911e6630f21a7c0c700ea0c946248221189a0cbc1968739069e031c03a832507622cc454281e7001a20ec8798409077625cc1a388ce869f30dca8f834f18810ec603a8325018e313442a8c49019631143c981e6869f14bc03b88b683cf031c03a938d00ea0c9406388332166079c6278721001a08dc993934b1ed2478a1a3c70b05a9079e0068237018e01d4192883b0e723124627822103ce0ecc61b8c410a5e1ff41eb83f5166225cc61e41e7950a1c841108077065e0c941968c410a5e22dc61b83bb22a1032e11085f710de048498b933d05ee257c0f692a3036d031e0638b0d018e032c3a3874900ea003419789d313a22c3c5858a7329ba4bac9a58b010d9e0d1ca3b81e6868f2c1458086cf108208dc588872103ce53944b48b0883cf2c0c58089af160d031e0f380c707620a641a38a4128ed0d1e365800d0762031c1a3829903ce1d0c3a4843d069e29146958d3f1a064bac216844b0c2e1da47b18d2b1a72354425a90fa88971d246818d3f01aa2dec22589aa869f079c365800d26960ec4063834721e601d421e829901aa03943a18749060e28fc51d8a411976329c64b92eb0eb2229436a86c90d9a0ce4465896b0e360d3c22589ab16951b2e1d88761068d0ec61d880c68ccb006c06e93968acb048446d43b180ea00349be935307231dfc975434f994e32d430b87691ec6332c25a83b0818f003403a81e7046e0d1c063829901ca1d1c3a4830710661ce44208cd5147e32d451d8a4119ae18bc975884f0eb24c9c9a58c97069e53946538cc508c61c943cd89210892251c8de8ec512e21b5436486cd0fae0ce44668664869f20cc9938c971976329c21e8725176d031e03a81e7001a0d1c11b80c719ae20cc9458b4b017e329c0548725201d031e3a481e7196a2ab4063862f19ae003403a937d26a64bac9928fa119aa08dc41d8739108232ec1a78ca70a361c942b28cc507222a7c21e854b085a46622b2c84f0f36280436394990aca32121c8c46d0e9232d418387391082168c4f8949918ce1e740a683911e990d3e0f38cbb19ae003403a937d26a64bac7d08cd510822d2c500949906ae319a1a3c1e70196333a0f3c833068e0d3c0f3822f134600341a781e721e601d4a6e843d0d9632f464c8ca9085a1c8c8d146cb801a0d1c1a781e729ba4d2c9aa80750e921d0c00690f3087a1b2c14c80d5089623144d4807505f20bd417d82e30ea21c8c5a181212066407c7cb9029008a554a4d4c9a926ee392c5a049a99686322c09086cf20b5231664f872313ad1b2e19686cb1739079e1a78299068e032c51c9477291200341a7829900ea032c51c92eb19a221543a48cb3065a2e9c06a83470e8620ec39c8cb9194a1c8c4d4822701ea02d490880b72512079c6648c650bce1284208879d239a420c0eb88c5190526a665c829914724bac4208b490242236c5008c6491b708641d98ea8869f0d1c03a935326fa)))) (q (q (ReplayFast.packedGroup 6 0x2fb25ccc5e51a212e5e11c824d00552e563c9861c8fc710141f645718fc615c25c9cfe721e20b9c8494b7b87e631f2575c8410d7227ec3794849a3d63402423c849108e2baa5b7c36f057123b634888ec9643148c66d4b1f87764e3c5904aff87764e3c0b2833529aa2c7a4e7d019139e42e257dcafb09a613048ab4afba2d612fc8ae4af9884a108c24c456b834615aa57ace4909312bc611694d295bb11cc7f64aaf8e1213e425a4aa99fa203a47a74aa78d8a4272552c0ef280528fe301935c8ff71c7c3fd46c98d924e8251dc1fb0c9d27c6306936893af49243db451b8a3634da4e9d4bd197526d64c187f6935f05540c449ab90ae3bd24d4c11b0af10f661a583d907d5268e5578a7307662a6a4c7ce5300f50e26586838914e525c679a8477214525a68c991d5099246fa4a7c017004602ea1ffc7f507fd25367fa847920191c6e7bd871b2281252e3aa9212929320ec42093d8861b033c1864943a26a453c238912a9247205499c49098d361cb2243c909090d24863c9877f0ae50446088814491cb1ae4235456b8ad6176a471c71f25ad237e46f87550ea23e0246fcf7f0ea63e4246dc0d70a15232e42b8cce8ad717642b58624918b45443a8914e916f015c451c0332509226601992830485225ea9187550ea6478a3fec79b0f3a31d23f1c21d04422b7a3ebce1b28951ede8bc915b08fe3d723b0ce7917be3dea3a5cf7b232611fc8e9471b82e2411a38bd3390a8d1bce35c84628d9b07eca54444b8cce112a365d043209a132481c4685a36a477c23c8f868b4b07ec4a54571961608645a444f1a5d21ae424c445faa92117c65985191949117e291852f1939112e334874a87831a34a0342bf909220ec4238833057d0e4e38484b8831b022c0448214818f031c0c6832b00e902e602380b884a7018423341e9811615c2063c833018e0e4c9a4818d001a094c3a18b9503d21cc43a4874708c600340c6933100ea553caa583c1273a2ea465a8cc506223dc21c9c0c7031a01d41c9832d08be094c5d3954f0456035407a809d0e864cd4985800d0e62144c14c844b03d23d0403a832d108e27a45cf8ba3173a1e6c391939b0622198c2789507164913c6424883b108e08742fd872712c2257c4a3891709d212845d281a9042a176c0a385530b49117e063894304a50f06196954b173e2e8c3678449214a0bd48de4393801a031c0c681e9175200340c6933125490d3e38582d6868f17ec5d84253831a03b20f4c22b2566079e07a80d501d906ee04a8214831b031c1e38075031a1004006818721e60e041a3418d818e094c2df800d00ea20cc9a4818d172a1f4c289874301aa4dfc98581bb0e6249243a3874908c64d2c0f381e9196e3264654951d197907a61e382bb049a003406a937f20f609b43e9874326160a643a48833269208ac03a883b03d2289c6468c8b25d60e44391808b0de61da42ed41e9801a1b3c60c41e790664d245ca8c91198e30620ddd34b078e0aec12680d526fe41ec1368311013a0a643a18749108208ac1e0883b0e7233545208c9718ce331465a8ca725d6485c1c884490f3a054c87f8b4b0116169c0f481ef128a25244a692a31246237c278839309420fbc6658c850bb20fcc0dd418d90820034063822b1066094c9a4934b07820f1c0f382b905760a04126801b02ae034c0c0937f031a4cd215fd3030501094e063906104a6031c03a800d10760f1c15f8ccf189228e451b87490e860354975921726fe4cd45a485bf26161cc465c8ca50e4618041a3824d0182022c3bf86250bb21ff215fc0c7078e094c03a800d069e1d0c06a82990e620afc52292eb128653c43428346857f0034129834f0e86031c39883c700ea0d1c0638253069e003406a82bf08be16fc14c86cb25d653c434246cb8cfe1e5a342c0d50b7e3924126937f05321d241e381e7242e030400d94cb08d60aac24c45698b06266a22fc0c704a6250c1a7439182aa49cc01542bf801a094c1a78743018e1cc415f85bf078e01d4006834708be15a406a93350e864dfc98583c710760e445158c2b0be604d4944931306d628d457289b514390e4614c83908ad30a64518839088bf0a645198390869f031c1e380750e72312c6268a0f141a215490b8b31043a0d3c7a085bf1886311429185f7262e257c4b192a313121c5c15c86c52a3e1d5a1a7c0c7069e0f1c0f3822b00ea003439c8c3f1ed24d2c03b82b905760b8c17c828121de055c6eb444b9082117ca7492ea868f0ac4188939a84a7031c83080c7060e0d3c03a832519aa333c42b8629148228f42098c6704a61e7466b921716961b3410e85fd190a0d1c31f434f8e1651321a3ca3d1482485c5a583c710761ce44ae895f12de4a8c3ec871719960ac40d48e6306c60fba129c075064a031c6338307148228f400683c703ce485c1298f4101ae4d2c9bf82b905760a04126942084a7031c03a832519aa333c42b8253057f0f1c11587e284a70c1c1e381e70e961c2c33c8253064a32d40678a3d1482485c5a58413045620ec6628153069e332c2df8d971976177415f8c691cc60d1a15fc3f1081210145a58c850bee22620f3c6b129e906fe09a83c726190636424884701e20854065c1c10181031e03a80c700d6031c0768761031a003441d883319aa28f452080cb037e10243bf90f3194e2b8494d881d196a) (ReplayFast.packedGroup 6 0x1e947434a75963214b453a4ad99a4614b456c4cdf8c5a18ac6604ad790ba4292497c92f0a2618ac98f8ac3958633ec94f8cde958734d456b852b158534d629685391a4133a6317862b1a6a4a6c6748cdf01ae4a7e2998ab8a53718bc315852b0a72342406b8ac29a6b18bc3158d3519f6348406b852d15ad316e21e8ea2925f18a431592530c5218ac3178d330a2624bc3168d411a3e35342998ad501ae143c4208c5b01f616da94ad229251b035c56a92898a5a347a942c5090a162104941c20b0b7149e6284850b10764f922eac5d30baa20ec9f5523f83524e12715c7bd247e38aa93aca4d139214b452b527392921422937c7e90fda1a0a761cec308de3ab2931c0d70a1d49660258442a4a733e4928cd1f0a563532927c8410a0216e244dc013113529be5378a4c92f3126c21e40038c5e18ac00146ff8e0a1a0a043c62f0c56021c37f84ae925f18bc315862d0c52350422b8d329253217432546759166366229ec4dd1b65129e317862b0c521d5429e8929125e489c4bc84a70cba19d291cc4d31e1912a6317862909aa1d3c29e400391fe489448788ef0952000c21a51d38c5e18ac8e9521783a64dea907c2e91b7d481e751920588f63c0a8fecea308fa361a8fcc4d51e1147c6a60855aa3d71a9422051e98112023c91451e58c5e18ac37b84a6889f18bc316844ea3a7020c2544433807e160c21988f591ea156a8e7c1b10c0d156e315862d020a156a4abc4a9244e255a8e6c05708a123ce317862911e506560e99350810b22f404282c9032a218a14ec57f0e9909a6356805511de0a7446982688c83217c988434590b21902002c287070e090c00288a90cc20d128c6c4170f4e212a6fbc0991bed45560339154a2fb08b43265173802e008c05e516ba3d20a028aec67b0cda1cd28abcfed1fea11c480651558d82119a897c7ad0b6d159e21485672651442e1f09408a18b431418c50ffa466437c25c50fb8ee21db442550f18d3a110286fc0d92459431606c82d89c371a7470d844091e73d4c479853c925b1adc13f48f3925a23ca737c7670eca212a377c2ad0ddd39ae097813d26511e8e7378e6b04291e863d187a10d05429e1e583c70de14296309864aa1431e94841c4572532082c287507b88ae126a82ec6db20b940e642c9038a0f312cc288505d8dc21f82821c53f08ae505281cc2230a76190a819c5ab00ca11a2815c7a50b6d40a633886790af2007423346f388c61bcc813c6bd1095407e75f86e89f273e4c3784feb8d4a110a7e8ce5b063a1d243794fb990be193a7cbc23b063d15ee2bd85a09f270ac46d6c6b70dd12a7e33986e895132a7c5448dad18012a665f38a991975256e5f8895b19a93e0633982529ba7374c1c14f7f8e7651ba7b8c04b087d12d638684b49ed31c0c3974ab581563c124bac22d124b217c32945ed8d22160c082924e846308c41448055156a090a2e1c2971ad913ce02b87510d0e0a94355847912e907be250873b10a21c7c2f687d90eae263447589250b8607bc2794f638d3a1cb278ec4251e393d7e42c885319ad1aee38586ba8223074c0884c5590ba31523f1c7e70fc507de3d481f69197215446543278fca0c9a7adc7ab29a928063d58a009c570ecc7154f4d8e7e4e226b6c68f1ad93d0642f93268d8f1fac3634f378fca4a2219ac7b106693c8e360953c95f31c2498545598c5e1562278caf909e138ee27e8e3a9e3f205c1c14f1d8d721a0a746cfeb1d1a135426e84c31fd13bd677a8f1d09aa13747e54f1d9fa2138c8934ef5a28e44c426b8fd89cf31d242138e7907253bc626191249d8b467c80584cb238d194611786509a73132c89542a385160a8c86f4173844205ca5c9cd371725301e6038c0d0a46303a69bcd391a6d3aa638484b49d1b3a3426284d723213a367f984bf200539e601192ea9a730c0c17682ff1f3534de69b8f9f05d23ee269bc3011a71147673c91f11a6e14746864e79a3e2349c69bd1f10a52145469b4e67907621042dc8e5d8406175a729c5ef0bf634f20a8c691008205421ccc399171d392e06a80f49c37004c6fc4dd7a29e0a947a84db7869640626acc859274e190235dc6bb20b93546345847900ae308269fc32d194d0ec610e8121076134e6177830320cd0e661cc8b869a5713742618ffc9a0745047a88481229d33b63669286999308ac3668182998f3c6423f8fca964b08745924cbf9e3a3c7c2388f2296432c846714cb9a65e37e265bc69d21e532d61848c82995b1e1c0634c9f9b7e1a4402093ca99330a5c44c4c95820a160c4474c939b7e4e547a94c87873a0e0a641c293266d312e1448c4a8b2313541e04111808616440884c7d802a36da61fc289187d31d604580c098c716941ed80fd1852094a62fcf5121020a24865484990923382537ca6f0a5214d452c4a6f94ae14ac5374c5b8e824a5c46d4c59a196453c1498f5098af145c6764c558c261942627cc4f1ebe3d5c23d8f5a989f313c240847f22b1313e8af847d22e5312e02a8c20987f015461f4c4786220d3a61fc68f184130ae80d817121013086019928324f1306681d8171225501f64bb803500f926a60b8806a8eeb1dd44d44c1182e240aa5fbc81907052e7e5cf8b4897bf116c2ed4bb7a41a01d25d8d0a1292e305a5d6cb4117c20fcc63d4ba58f862bb25d0cbf70a322fd25cfcc8307e6)) (q (ReplayFast.packedGroup 6 0x2b84287820b0b9e3a1c89785930dfe271c68f44a98c5618a428986a10d2a12a42498cf88b9f129c314862b0a0a29ac53685070a2617542e792850a121da457045cf894e141431580710c5234f43c084a70a0a1754314862b14d629b457085ce8bab18ac31492f71a3d173e3148505094e18ac283845719f2144c94a45058a0e129c03886290a2614142ea927908521da42b185a908ae11845318cf10c06173c91446038e823c7449785d18d2a481a282c507094e01c431386290ba2081410885050a0639bc2e788390f5a175c2b18a631aae344a2e8c4b10a0e129c31485130d46174441c883b0ece1f9428784570c06005c3378a5708821cd45084603884e18a434186ff0d421a5450888688ba3144c28386a3084e129c03886270c5224ac30184570a1e399c2b185d114c6344c512856c8c07189c283892b0a261a8c2588427094e01c43148a4b13a61a0c3508603138e344a4e9c4a700e218a400b866f13a5292e31385071256144c35184a700e218a434d86ff002e274e53184410c0524ae3b485d70406081c9278e6e8c07141c25386270c52144c2b185d70406081c9278e6f0a1e115c301869b0d2a271c434d20719c1180e28385130a1e115c35184b1084e129c3148a6f0d0515b6937868309621762283c1f1094f4e1c25385070c12337a283c4a700e218b46878d3b0a5614cc67793271599129e25380e5270e18ac289865303f607f49ad85070c122b0a283c5130ca607ec0fe935b0a0e129c0388cdd0a66274a283c5130ca608b4253938700e214b429c8d150a5a039431588210a26163c2cc860924aa2c649038a7515b231c43628d22894f4e1c3158513094e163c2cc86091d0e4c7c22b91fd1571129e9c380710c56189c2898653263e07ec0fe81ff159e15b456086a10d2a4bdc90385c5156e115c74341f592563c220f5c76710d106a60d487f107d501c603881eb03e318b43148cc283d701c428981f50c964dac98f8cdf15e201c4316860b15a62c24038882503e207ac410862d094e2d7c53d853316e5129e30183f917d107d6038857d0f5218b48fe8c9080e3144c25381fd0416035c28380710ca618ac3148ad51a9e07d49448cf883eb1e9494c40718a2618a431584a70a0e292c52c8cf908ae035c56a81fd00e23a1c7b2946c80e315f4414862b03d607d44108629163a01c463b83b301de2efa038c33d0eea25f41d683bb177e01c45dc4a598a0e129c525862b0c524a32525c4a703fa41f2283c4a703fa144c329850691e7135c6dc435799ce31b45898b5106ae3392283c4a70422189c2838e6f01ae18a428985cf147e14242138a4b24ea23cc94d4a4b894e141c2e78a4b0a2628fc28485c509621eb43148d5d14b21a8434a84929abb15f462d4d57884e144c512929a98b73bf426984db1d4636cc35093409497141c28984a70b9e3a1c51fc8390b5242922e7c0d70422082c31385131096173c21284610a06115c314927524de4bdc29b8ce08b9f16e42e785088a0f129c10588410a0e16da512c6ff0d42271e4e38a249423189c4e38a111096172c512cea709aa3c32508cd5709aa3572301c60327ce28fa4e3c4d309b23ac2497c6a10886005c341490d8d2a1e5a351c74508c2143a254cec308f611d474944a78c5618b43148513094e24bc42087410e9212a43ac876b0ed23a1c2da84570a0207ec3298cf91a9a14ac7688eeb1cae04242b08935121e021c8e98e391baa36ca254c84129d21d042be903d08ae140425486a10886005c78e44a98c56271c57086a30d361a5497b8f09240e12a44868cfa925f129c289850f08ae24ba4e3c62b23fa292a3d4c6a108791bfe213869b0dfd129e2be86270c52144c25392290a1e109c258845708c223cc21e87a9138e3c24524868321a208ec18f8a251c52386462d83091421316e32585c516323bca512c42d14492926737876918b5271e25385130a1e115c47987a909aa29223d4c5130a1e118422b92290962109c313862914b2271c34187a918b71d9410685b4938f18a44e34a59884e1da42e286830c96295a524c50f08ae15f462d48f38d423a8c34d8f090d2a13549028ce30e9e3c0a253c6290a26296447986a10d361a5425385c50a02192c23784931a02338449592391d6124ae26a890d8e9e3ab2479c51314b21da442094e90e821d145248682894f1a84351869525ee129c75184a9a40a12a48f28ed91bf61d3c47944a9a44e23bc486892b09523d4c70844a7a5ee1a5434d86a30d423b6c7588f131c2a11ec25352f78d361a84821d2f71db612fc7584a5990823a1c2da850113392926420857d0a26005c524844514b2192c98f936b0ca6182c4a781fb046e16dc2808e8c94b318a42898a6f08ae1252524c6290a2629240fd865314ad292642086292532271e2898a5714b2292498f8539138115b64e389c51a961ea44208ae10ada16d23d4d26f109648a43d484b10d05274e679904313a54bde26184d51d294bc6304940d25d307ec3265083906620c48414d4b8ce619dc230929a95a718b45698d1d0a66352a96ec04b0889068e0d1802aa5ab0f2c0c3529f957634042998ce0a5372b84284850f0962082c897868288df3a8c2378eba933b080c105899d0bb5491ea3885b4a3f347e475150a5840a140c2ed4e878b6616c410588410a1d34d69a58f029a470ecc9234b19924a) (q (ReplayFast.packedGroup 6 0x77252cc1051bfe19647134a5783fe08340c14a4b84060faa49ed3430b1624f44af4a498fd63eca3fdc8510ff528fe06a93b5245a08543a392c083770b4c04881ba945b1e9c3ea45738b8e15ca514ca2b145200aa512c6dd0dc61a0a226c44d042928467d682e51f8927f63908d2093a708f490689fc938f1a4c4a8872c936b44ac8a485832059267695b84dd09aa3fb24c9c9931a5646fc26890049327475480784c52395254633886690dd5251633b866f0dd524be18e80ec925719f4337872c91e719c433486e8917f08f47cb488d8f4e0e9a434c34d074520a641d83ea8fcb223413343b9909e0ee23acc25b10c51bf66ef88b08d4741548d1858323b919fe39f93be8caf2d7468b85fd1a25192602691ea8c4f03a427946038a5e30522ead3db12ed0d1629783448b9f1a74a4e42c78b9e195c32a88bf058d173e12385cf1152197445e82c68b9f1bf4123455d833e08a430681dc8a7b1e942d8450592a22512259c78925c511761b3897c834f1ad423140718a0a144c0d3853d00e20d5e2e886a10c9a192c0fc885f0aba1da42c9879680e301c4317862d195e069c35085050a7a1824222801300e2144c1ab8653096620c441786790ed212e49234357834e1a84282853d0c12111400b80130f52528c21180710c5e189c0fc81fb03fe192422e85cf06ae32722e7d26f1bf2176c3b48ef30d061e94380884a834f01c4317862b034e32c229ec62f00e218ac65841a78a7a1a5428991fd00e218bc0d3849d19b5069e34d866900e24bdc90881a68a7b144c28291fd0a7a19cc25981fb00e218bc2e7845d1919173e038862f0c5a32ba29ec0710c5e18b429e8caf0eca141428992f10eca1da43b386790a2614142e880710c5e2c642da82030bb648444a981a7193914f6038862f145a144c316862f00e2141429e8429096607e42e8926f0d06173c304856301f6271c68345d190ba182c32545cf8a2618b431780710a0a14f425981ff0c4e1e5c42f864b0b8a3274821870110961e94657453d896607e429e855d0c121e5c58c8cae8abb175c417864a8a7b182c91e44b38ca61934492880d0c121e5a0d3c4b311e63ac20d1c1a70345141e314862f19651416317862900e232ca280c093097112ce26e84d51b4511be0ad822503050d5e29e8f0883eb0dac1f540fba4de1bfc2ec407181f6173c34a869b0d4201c4259851321060d5c3148d0103ea338207dc071106212cca74851321060d5c23780fb106618a46a58a6f0d0612c491480d70a6e4a7a259c4b30c5a0d5c3148a6514ce11bc07d80711066144c68d8d450a6614ac5688cf701ae4dc2259c3570c5a18a434d86a123f2346a1abc62d06ae3284237807110ba20bc28984b30c124fb432684b103f224242eb8593138d12ce038885d10be03ec3cb86a112a647e21abc0fb00e2217442f851308de20c497887970b9e254c84187a909660d5c4e38c8a86af173c34a89530c1a322c97b85c506ad12ce07d807110ba217c289846f10624bc43cb85cf210645f496d85c525ee322a1abd25506ae323a237c0710c5618b4314851308de3504259908319f112ce237862b0c524942237ccdf00e218ac28984b308de420c67d446f80e2217428087b501f620c4289846d0b9e1e5c282846f240e118437445058b26166497485b48967141434a84b28a0b01c428087b50a26420c67486a30dd212ca280c0710a0a01c428088330c5618a42898d4f2142494a282c62b10be3332280c62b0c5a18a46a0885f1a8512a6117864c81f712a4315862d01f63302259c7551e05129e3678f0281f701c407d885d10be12a43b4866b0ce620cc4188513094e115c2da925525b61ba40fd864d0bba1e0425987a9240d12ce41488250c56208467e8cfb19fe31bc58b83b30f7e3c0c4c9874f136903ee31484a90c56144c038883110661da43168d41094e115c67c86791a3e14b456a80d724524a5c418851301f616d2254c76900e220cc4178513096612a43c08c5b0a0201c441787690952175c10188310c5a18a42da8d1a8a0301c4289882f0ed212a42eb81f90c9912a63c084a8896714248529228895301c440684a90cf219ac396862d1e121d4c66244a980e220343b486810cfe19ac3398833105e20c428984a708ae429491484b30f52495496d85b50e6e12a442f860d293a1ba4903835719ba07d467943578f52481c784835709aa3a8a254c7a9101a18940d6802d0ed21dac3ac862d027a395c7758ea31bb6040c2c1855d1c4a04a2253d2830a1d01c62898071094e141c25485050ed21d94280928508ae17444ce85b48ba319ac31586270c5234f467c85990ef2292490386c51a69140628287690a0e189c2898a490a023a1a282c507094e18a428985d10d421a542e7850525ee4f3467045058a2617442e785050952141c25380710c52171474384570f2a33c22e8c5130a0e14142ea84a700e2189c31485d114c6158c743845714dd17562148427084a49ca2e8cae11a964a6c9378683096248a41088a3f109514162548507094e01c431586270c52144c5368d3d14d6163c2cc8e8708ae118467c92070b9e2b843418505107221143d2901e8a0b16d4105820d24521c3442544a98a0e129c31586290a0a12a422b92528b9f1a842e844a98a0e144c25487691d0d12a6289862b094e18a42828a6d14d6141c0388d3d0952) (ReplayFast.packedGroup 6 0x1c1c916439d873a3fda3acc34b08151d361a6811c8df3216c3ea46f78e021c1c9ab4661a11e0bcc7f045f1952650e46164393a7e60e4c2f842cf859e1d0c9ab4627899244e22f8d2330631172e84d90b70b06406a2ddc15f04c1166e3b4857889b71ddc3c18682896b0104a3e8436895b4204172912a887320c42da4415a7e648ca206c2d705a61c3c1f543ff84960faa1e9c6bd0f4a11aa1dcd1b7018d0d262b5862085cf1c1c1734331947a0cc44dd43438ebe0e0a19bc70522750c568a084d522a10c0e06b80d109710bfe43890ca85df3aac05e42ed9d560302174c7690dfd0b9e70f82d501220c72172c69118490b6e14a815085932054484429da1621d5485f428790be1e943ea426581aa0c72130c7a50b6907be28c81ee84bf1c1c331425b82b24b0212cc37706d625f2058c58f0161095e017862684971c342e584ba848b13dc8aa42319bee4bb425b4093812613ec25b42078ce619ac37441978b9612d20c5c59b1ee1061619b84f70882004400994b308cd04a627b84668207124497340b18ed202b62e2857880b309ac18e40378be20c52007c29f0489002e0ee94a303b100160058e55000a0db46ec4005801639546be800b1caa528477480051df6160401b8e8503660414095820d042207fc103803d0252222c45783610f460a1c007947a806f002c1b38e54800b002c72a80051d42105420b876b06b60054536400b80b2380c1c0800b1d0a04ac119883f082a20dc0ff8207082e10646ec8103030a3bec0ee81b3016238dca5d949129263b3c783881d1b62107c04183030fea00dc0568b3d166a1d6444040b18256105420c80b0830b001475094a31bb2002c742821103fe081c6d881d9035e29dc6c240b187a60c2459740ad810606d426780b080b3002c74280051d42105420c800f00b238dca4894bb29260b4c7838ecf1b62004c01c833f14da3bea02cc00b1d0a003c095841508320f4c1848bc0801f0bfc17281971e0d002e1bf837d1c060014750800b1b62003c783869d292238dc1738059083a107c75c8ecf0e0a1cd453289ff10363b7c26d8efa80b3002c6d8837d1c06003c78394911c6e0b9c0408dd9020600f409582311b09003e0058db106fa380c20a84190602016471b82d30026003a02cc37d1c06002c6d8812b0612262a005c0051d42011c1be800b001f0dcc70180051d4204ac1068211106e07fc1038417108a1e8c0c28387050e2e943508b7f0f1a1f5437384428017524c71b837d05ba380a002c00f1e0e524471b80051b163a12002c37d1c06003c78380050082016472a837f1bb2040ca488e370256083410881ff040e0a141848265070e0dcc3d140059c06016472a80410d22003c783841508323a1400282fd04b2092c4588885015a0bf412588a9031622f404083d30592002c96886611dd23b3c1a487690b1e17140808578800b380c02c8e551d0a003c7838041085604ac106821103fe081c20c8db104ae504c71b83d305ca00141bc87a284b33bec70180410d2220fc10382fd09c2092c14e8ef911623ba46ec88851eca22ac2ec94bf1c6d065ea488e36815b38dca5d870705b63b3c03f84cb015a03a46c2416f8d261cb202cd4a11dd210ac6af869106da37646e1858306ce37fc742400f8856003c72a836b2942357c1b68e031dd2138c6ec83010b061d32007c00f1c6e016446188d502de380c1be8e8507a604ac106821103fe081c1c083771bb21e8c0818387068505be02c88bd1152003c9078e3680b3003c71b80591c0605bc1be8e8482df1be409582ed07a637c202cc059013a003c71b868d0856090402082e904ae092c45788e702de06b40e881d31d0a3bec1e983fe82df003c71b82e90d1a010412588ad11f6016404e842b0482095c021816f10d64d44767416f85d20dfc74283d30fea002c9688efb1dd23b3c02dc5c51ec901660078e371b62016c70182ef00761a3409580592751016e6d8803b09c6003c71b805b06fa3a140d783811bb1016e177812b291e220402cc8bd06123b5a007c68d082a07fc103841929763b3c264800f1d0a05bc02c94931b62016c0ec416f8076524c6d84059801e3a1420c841529763b3c264868d00b2524c6d8805b80b60e04701405b81060c0c37b925726c222a44589227110a12b405885bb07ee3d940058ee880b3003c7428419082a52ec7678dd90206524c26486f71b620c0c04181af016222044418887244e222c4c084ad025221ac73d85bb0afa1fcc3118efa801f106420a94bb1d9e1324346841b025608cc20b94931b6200ec041837f1bb2040c0078a7b10323bec0d8858516662ce475b825b268d003e20c841529763b3c09594931b620dfc6ec800f0992356c1068211081a07fc10381ad06e61e8c1c38ab700b20c041be8e0280b30e1c08180830076132437b868d083608cc05888811106221c0c5922712d6218c44588e113020d0c256865f0fba1d7402d805904b2049443581970e7e05bc1dc92bc801f106420a94bb06fe376408194931b623b3c264812b0d5e3ae4007826104be2ada007c419082a52ec76780830076132437b868d083604ac119800f11f2244c21c8de3086a12b432f857d1dd211b42dd84ed20520b5255bc417083230e253dc415081529d631a93b694df1a6c3984a6d8b3229ae350844494cf16bc2354a6589ee122c70d4a63844e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b600c944a91430064947486980324baa424c019136520ce00c92c28fc3006495647df80321f823b8c0192429055600c81548e6f006439b402b803200aa341c0190d051bee37d82dd1f791bee83782e11f4d08c691982311d52437a340c23f04760efc2144269852209a200fc041003d184e1df88ac8bc31af453345738ee215ca2e0c15d10d1168e2028db68aab3c440114505811a442a0c2c48b030901360268fea88ab01c474c441180e23b92207c0711dc10fbe00c830700464ca2198c5e108a90b1e28e8848850b1cec37d421b8c02394a0c9c29f1aa1054e4fa8027804e28f2062c0d724510206a8683b3133e258201cc5ef27bd009e1928023941a008c04082990072009c29289ca810302044f38a0d0ee621049838a13004628f442c9271047208ec1d683c707922744521950d12c20ad44ca8aa6804f009c5304023804628da040ca0d05320cc201cc023141a009c0408039139102060118a0d004e14ec2938a5e8073148c4e1402781c21d2445f4023941a0a643b988330072008c98482390c2e24ac8b989d28047283411d8023072628343b9823b047a0c5c0fe8833004e193a02ec5050b81009e50682990ee608ec9f9823d062e03140fe8841260e00e402e82051076082c41985dd047e08f41f782390476194c52789db143e270450b854b0c5e064410d802714a616dc247828f056a27aa013c23f047a0fbc50f840f14a21a0401385a302a615dc45085db12aa170452a405d9066193c4a782390c2624ac4e94039847a08ec50683170ee607f44198299047227fc4a7864f0072184c02e4039941a0a6411d823d0ee620cc18b81fd13fe193c4a782390072182c02ec92b176d00e600b866f088a283414c823d0ee61a0473c89ff129e009c11c857913d248347468a070c56005c3378445141a0a6411d93f3047a1dcc419883b062e08140fe86811cf208fc1f789ff0c9e17744a78841260e082c06287390cee144c2da92bb0fbe064c2aa8039094228644e18a2113ba10440a9821b032249342e04039847208ec11e80391ff6440485490db234e0b84040828500ba0b1a0c9c94f13be271450d8a5b0146086c0a981928fbf288c4f08a6914ba1f7c250891e93ff20cc9848239047a185c4959173176d27e67cf82e120cd27a6337867d0e6127661178f6e937f10549da49a78032390c05b93c2933f1e749eb497387d60f9c4b7c70f1ba925ae0e98967811e4dea066c2e3019925262c285832295249629d852f151524560d78a5891ab1e7c46a49138dce0ae247dc85f140523a63d383a891cf48047ea48d58aaa476a416ccad04c91fee11094b88fb34cec31f472181aa0162364c40327e119ee2a385510cdb035c2884559879a061a0c9c1930942369c2ac46058a461cec6ac45618d9a0622238c2dd05e63efa145c2950516417a224c691105910a63d383a4884f18b43158560876f10441db44258d223a42211c31522550cf6a17833d231613447f643fd9d8a0ff48c584cf1fd90cf6264833c87fb131c2708ffc87a332b49ab433d89c63ff2196c2ab04fd07be1a583a5074620e4525403b8d1a53fa014d545050a48d2012cf671eea13247c5401f8d22091a00cca410032283c19289f88033108c21284270852235448981ef065a28bc4ec8a470c5e290439d885107fa006450e87db14564574302871f134e1fec28c86c9146a267c01d82bd28fe28e419e8a451e8225ac9ab8a270c1225245188a33085a11248c3401987fa0cb40f78a471482235451789d90052007c0128019084e10a491f83d114690ff60f7832d148e27641fc89f887a3269c514432d924a07bc4ec88d5145e244c06a80250032109c21489f9145603040548a410e46400c2508a3512ce2f7a0f7c91303de035401289e904d609949cb883b12e507be4df891313f22354517866d0cf629040f78a2b0e621c8c2138f37146a1fcc4fc81ad14561284196916d0846109c8c8842523560394012867b05be441c16c8f7907a211cc02b803507fa01e443e88e883df29044df8a150cda19ec523872f13d2244c46a8a2f13f21c8414188510e76104431780e508461094213842911ce0bdc1fa8a1d247e28d43ec89ff0bba28ac250851903de46ac8c884e908e224547bc896f006a1e7c6e648e79226235451780250cf6109c214916d11ce0b649ab883b1b9623ea473c8d5145e00a400f80250032109c214923f11ce28d247dc8fb146927a64f489f894ef100c9cb49bf804a19ec4df8a6588060b624ffc427289e28aa4dfc91326ae29044fc866d0cf632b4523872f0e42031c21184290f1a0dfc3518a3093170e6c13f4981899247024b5c42708524fd42e98205107648b24b3c0250cf620ec3f382d924592496336867b0e61247e9b3891f12cd0cf621284290f3a1e6c50a833d1465244e52089bf065e27e247dc029003e009400c88e7894228a246ac749084a109c07085109187080c0fd81dc915f038446848ad86962232455c199025e0772443d0f7211d2206112941a901f03547d04805901e201442548718d361d72435d0fb0af1121e42c86cf090d08762f085fb0be62da201dc5fd043a4b5a01cc0391f4a00ec84a4039807201047f44485885a121241fc22f124920de38087031095206e0a683b328691f760c694428f071e0c07644b58d2212d23c1cfa1018e09923aed2eb0d06) (ReplayFast.packedGroup 6 0x166408140ab8156283a32dc0ab0eb9196605586b88c6f02ac3ee4635815620da319c0ab10d518c60558804873b02ac1ce444d815611320ddc0ab0375187e0558a3e8bc702ac80f418d815606322efc0ab21f516f60558e6e8ad302ac379455f815645aa2a4c0ab231913be0558dba894b02ac75f445381561dba20fc0ab28350ede05588a0823302ac08c438b8156490a149c0ab26050a4605587ca851302ac41942698156492a10ac0ab245d084e055884a841f02ac10a4209815602dc05a8155044a106406a82151102272413691d8831f02ac5078466824f019c022808d047a4c1406080f301e215044e5932a8193074c05f40ab8192063c0558ea5083e36f477f40ab9dc6049c6c480ab1c0e10ac3488495088e359c1448c4b02a203ac1048db4831f23c40648d890156381c072818f1d4a287c24881931e09063e07281271b1202ac70386911896359c07bc057040103260938d890156381c0c78f050bc63af402b80f701923a94348854901ca080614b8c2081ef18c431b8ee323de3b8c0558e071b12049c0c78f050bc63af4109820101ee3acc75282090c6618dc95884ef19b508263198637097e35ca0c7c6310c6e288414f868b184203942ef41279b1218d431b846d024e39f4782412788da28742f180c9103a3af2092c4950d6a1baa064c2130c62080431b921b1e0102ae1bb8213041e080410487a3024a107c77f88a706ee083c100884307020dac0c083a71cb236246ee8eed0b7a00c4055846d024e3a942c180c9070e2bf2093c1251c9102ae1bb80ab1e0a16f420f8eff114e3bb46ee8201041e060409285e3009a20d47528583162904966c483770426083c10082090f46107c77f88a71dda02ac782841f1dfe166450e859d12220ddc2be812500aa0a446ee85bd020a3942092c377083e3bfc2ce8599122202ac7828a1d142e15f4064c4210c6618dc6ee85bd1ace04144478057024e196c32c86550d1a222478592251262218c73484530abe129476940ab86ee249c1348a1706ee249c134841f1dfe02ac6de8e648157080410783771eda06044938269031e15a420f8eff114e02ac7248e9e815702ac149892702e22884018807b10f6222c20f8eff0c6218cc0828125019206b4343861f102a3c2a0c7c46d009a3a92064c105084205c40558293144200c4119872b083e18c403d887510f621fc4698863111623844bd8bc71c62032409283b70db20e2c0c787b918d22c2a2b4c377124e09a420f89211dfd09a6055841f1dfe229c6c48213041e080410487a31dda09a42b44a2394921a0a1d5d2fb0755287623685e3106b20d475e4a198602138c4764a17883e3bfc2cc8ea4924336f46bb4911922200fc01a8d64922337240188d76865b1adc196483d8d6a11aa2dec213041e080410485bc906b36242398ea4903b362423b8ee28bd31adc37645e38c6a18dc0d345dfa3de153c77145bd8f4636240b88ddc87ab1124348939507a913be2778ed2883f107c3188ca50b7a107c31985e5194516f62de89210bc6050420f86310c66177c68f8d290bd2344a2f1c9210b7a177441e88350c6618dc2048141103a39cc73489111d4a3bb46e08ed28bbf178c2fa85df1a49178e68b85e31a21248620f8b428b7b107c2ee8201041216f40ed8b430b7a37740d88db48b7b107c3188ca50b7a2484319841f1956178c65149218c6a18cc49045bd8b7a18cc31b8d728b7b3bb420f86330b7a328a260c4c10bee2e62260cb610bbe2d72218c6790cd61cc220fc41f142e3b4a20fca170c6218dc26084cf098e107c2a38a191d36282c6d5441f898e3a9420f84911439107e50b8ed3098e3a9450b8ed30982107c77186310c6e151c2458ebc883f36242238a23142e3b4c26784c11e0a11e455a84311d8e107c6d5849b1415107e0188293046611e402b841f0c6218dc2a680e500f221d491288d3187637ac251830710c636740829413061238d2511ca171da613347854a179ce2285a510c05500ae359a50fcebd09163a9250ec4c11dc5286e0088dc49433286426c84cd1d91286676e84c11dcd285e319863725623c2c2728db4942b182c32847458e8a1d044dd445d86e61172504c86913b507d61be81f493771e2c3bd86828653008c4dd832906462822509c1550305283e0328e1c8dc31b8436d8682941b21649ac4a078bf20d12501c0990e220b5a203c19d080e298a06fc0df005527fe112820303b202d405b815493d73c8c286915493d30bd426a88ec8dfb0bcc07480330dfa170a2cad2110cd24d0495887ed011e011c78780bd255e183c53185951d15279e34e92908083010414d8eb50891157e082855e93c33e2c8d1847d23a9277e86e8f3b08fa435233bc6770d6e1ad4034802a9373010c065473f966e2b7c5a489b916990c3639f830c8197022c06549dd8c12193c0fd940c91ab1da42c985768ebb1adc11d86950f9a492c737870f0d051ae635c902680bb017446a401980321d72438c01910e1136e00c84da93b700649fb49d380322892259c019096503ee00c80fa8adb00642b649d1803249ba0d1c0190345272e00c93c4939300649e149c5803241723d0c0190f41270e00c8e6a938300649c549af803226ba4d9c019163d267e00c8afe92ab00645cb47d780321f5a1c8c0190721253e00c8ae0897b006425e491f8032390245fc01928c1)) (q (ReplayFast.packedGroup 6 0x28bc9ab8127093128be0068a4a910f1a7c44344ef8c2e0be416f800707b61274277928122221d545278b4b044e3924a84941d08bd13be00380f9008a0f6c2d28a2f04aa04ac046835509de030252ac06b114e0c947978c4d14a30ecc61b4a4f87f20fcc66b92f5190928be07c800702a64d9424e86a5145e4d5c525c0c70ef621a2518c2cd0cc128be0038a23808a354a330c153049e288a30bc0f907ff1274178c1f327a90a7613f89c90ee2083a104c41901aa09b41db826b062202340a980c1041227244e5820f03ba396c470851107fe4bca003c007146101f60a68223154a5112003c07d0cc2001c17894cb145e185c14e869305e2001c5138a47a1e60c62520c205071f07f40ee42f18cc20bc403e8007071e3aac52086178e6615442a580bd017e08a430b92ed01c2010c461841f04bd0bc614e807d0cc2282c178800702a628841c7935718a22a22515ca2b168129163aa8c96853b198403e8a0b05e2314414e8c969487073c0e3820e924f02f49b280c080fb0bc4847807d124d28d614684bf01de00d402a8a3480fb01f40038153145e10c47d082b50d261cc43838848945f035437b8a2e946700c4279492785e2249a03ec07d14651b6607986d880fb0bc4493800700fa290637b8a6e947f0ab497d407d80fa28c61788927211d01f633080bf00fa001c0a98733071e10c47d08eab04de02f40218a31061e21c2518d2ed245a153410281fd0c2e0772356c08d14624dea03ec661000e054c03e8047017a3aac00680c710d21de4222407d8cc202fc35682f1000e106403e82df05f242d483a8f39213e023418780ef1462408455084bf09a642bc8618711252e3b3430790bb0b062a6203ec661017e1ab4178908d212601f426a908680fb0bc4798800708321984356909305c6419c1878a31202a4234077846d210e1a3403e9077093a0ab41954a3d94f20fe4558486f8eaa03bc55646ad8cc21ab43838007071e3aac1908f6b0e611ab63308007071e3aac43780bd000e19841c7922d03fa0814976946705e23aac19086ad0086423c16f906d1e5a12fc07780bf0e662b1c95581dd0c2e2b1251cc00d018e1c0426d8236946f32b418e4a3580f2501c43a86551b2528863498707144128ce178908e943b0c8c1978c828db3010c36c80cb0fb90bc617a82f1143a45ea518c08d0716072403183b6944b2bec5124a218e5e106418886b7144128bea41831c944b45c4263916694431ba43d08288943f202c2de4a1d92f6287245ac5110a99221e37b873089870c848798eaa8643011c05e4007910e130c0038a1f06424bf451082df05f241d470988b49443287c97e84c3000e0c846f7909305c6419c45ac5891baa19c4334870f05221ba2261ca1f116a249c45a8007143e424c17190671406422c2618491210e27e62648a168987287c45a909305c6419c501908b211a130c50b48b5943e2a1400386e513f2504c45a82df20e1285e6538325188127e651089f8800f287c44392fd116a0b7c17c90751baa19c404682d31c26001c1908a85056a05ec07983bb072b0a042af819d2845001e50f888725fa0c840bd83db000e0b7c17c90751baa0234169867112e60e5415a8a84872b384c1ca855f0502089ca23400782f60f6c50f888729da4bf419090911e62424c8468007054a0b8c8338a03011a0b4c84589730986285c15a8bb2800f221c50f90911e62424c846908901de0b8c2799067000e2892515c3f9193528a63448e4493f327e416f82f71f352896501908a8d5b421c16f90688647015435682a5006a1a241914887916a0b7c50f8887282641c2443ca1f110d22d650f908e8daf0a0415a4323916a1b5c19192f8943f198450e941305ea0bc48bd4a1d85ba0bc48764a17872a52d2490c3bb29690c8650e8a1712420bd4190941322f50c8617982f5142e24847f38321144a0ac4542432192420bcc17a8fe7143e285ca08801321e23f6c78d82bb1fca11fc1904a278d263822512c6b702a6504438386930036025416a868323ee1fac1f54a1f943e2872510ce0925f9287e50b892105ea0bcc54282bb0dca287ca0982f522f5287e7048fe686ab3754046867106aa0b4a50bca17143b24848474a1792420b748764a0fa99a1ba24fdc2930501248616f82f1124241c24f4c18d01792486490897b8e0e29ba498cc4d064a3352493c2f921810d560a9802b050206841aa897292430be417890c08cc343dc3304911882e089c05b80b501e21dc403489c9041d043e087802a91e34f4c8ea45b98e6e16e22ebc1a30bad174e4e885d291c3044c0b3473f875a1cfa453d49b16190ea647483a90d661ba2450c075063a05ea447c7a513f5222e656840a834b0694444c1a10055220623e829713d101f60b882a100f921ee7ae847322c521ae2c987a890c713bca114209844e035410480f4909707f49c84843882e05641074837825a04e41f74835845603541074833859606949d2922c903b1a7400c48058b52171c2e48213015638ea18fc3ef063d1f76031805f041d1f5e10292af23fe1d04287429f88fe0a7c17242a780ae0a9c23c8171006201ea1f1c3e3041d180e28c86028f973c8ca5a83c312f91ee642b87bd248a206a3d1c095041d1dbe3ae94fb18011d769628d048e573a0c25480be8de70eec3eb46d981e60eda35ccc2b1e691a2e54f87968207) (q (ReplayFast.packedGroup 6 0x526a481c903065e335c1fa8c8492072a741fa8ab0919b0e0400348c787b6298a45dc45b266522760a9831d13b607f4a1843b992aa51241694323824e11b41dc8ad310f213bc19190ef05c645fa1dcc2df05f243248888f4b064643e2044c127000e2b8415786df0dce02240bd8a1d0673031c18e80dd063202440fe800702a609341c88955156e170422981448113049c57086e7018e099436f80070d32093451c808901f2285c248833914aa0e165018e0907710ce650b80070672280c704833c8113001c570824d024e1b9c0638265055e0a0c04483851aa61f8a43ccf6105c63cfa3f1d17b05c643b2277d0e705c645821c2cae1000e1b9c09380c704ca093451c86df1aa60ce627783ed0fde1982182cf8b04c72ad48a840899472049c23693512826030463e84310e661f8c2778089091a486c8678af51eba015413188bb120645bc8b48e1722c502262188a1728261c5404e8127219e0c140448f5c860b001c120832506122d2c642830521ce43a446384bf098e22748758da90a8a333a044c05518fa03942368089091e098c45d887d00f200d48ad42639c7a098c88d8385070e0d6c88940898112285c07280c708da47a451280fd0bba085c117915b00aa00d403c887510f2234c4668ae506712bd618490ec95e30c744ed820b01224dd416c4ae99ec20bec78d4a1d808a49a2191ca1d064a0c8a572c3251892310c718860495c3049c56c82b8947b28f41978b4b07f21e1c66b4ad986ee001a550caa1065e329a569d0c705c6434a568cfaf05f6434a567c08d12e60b4a566c2f71f7d28e663a845a93170c744ed82050632262c173835115c909f63a38a38824f001c093827d05560caa561d23306792b0681a81711ec12ae663583b31621299e0a9820503fa270c0ec498b8d3e51ca13ec27d024e0caa1cac6bf131509f613e812702f509f613e83951572299c13e83951fc22ae617c88fb85ee403a419c78d1c910f4e4198a3112a90e56136826b04de001c154827d024e2ae4003824d049e054c21887310e66006438381fd01b203841ca83910a9a114c7b788fb07a62bd255cc26d04d609bc003824d049e0aa413e812702a61cc433c870700320e540fe80d90722114c3c68e4909392ade55b8954828b051417c82f71fb10e561ca82df05ee3eda55bce1f146306845184ab582e24152553ca73065e2c32229c8a7065e268a1e2ca791eb90bbe12a812b08a60e7c31a868284fb001c093817b008a054c51782ee824f001c1e281270d320aac99086b701864b2c95980110d9a09f497d88870c26275497983b906ab34fc5ce41459f920bec8914127824e2a141aa83c514d2001c0a286a506aa0f14398870714ab43b41708fe0828b049c50b8355078a05144ea8a030773391c17d9380828b001c1aa83b90a821a7c39887070e0a051422d8153049a2a9c07a80d114a92a9e0a981fd01362956379873f8f622a920a2c3c506aa001c15483b90d3e1cc4383839508b61ccc3388431024e285c2a2851304aa04ac2af8281044e08ac008801d00d605143c68594828b001c34f839502a60514553881501f61e1c1708fe304361cfa1cacfc905c243821aac127150a049c1dc8007008a03cc1e282a914aa39242df878d03e645ec171951f072a09c41aa90ec872b095409588a7119e02346ea82d30ce20e52553cf3f02e2409252ac3b9000e0aa407980450a820954095815314aa09c454f8aa5a6561262198cccf16960cc46654a9f8f6205940c688ac94ab049c528d4b50931165653088a687ff294449843b9824e001c1ff83b901f10ffe9658f23092d0ee60038045024e09540958153055216941ed83ff093a218c724835507721e342df9281119e29541398f5b153e3c3c9638594953f01140628a7b031a08bc22f4a7b849e1bcc341883910821c4a53cc1712061289657d8a2522b1049e1e28007024e221c534cfe114cf0bec8bd4a5b800e4b2c4438a5b05f63f947ed8fdf1e360a942648b9c94b73d848bf91611fce45b415284cb173912868bd82fb1fca3f6c7ef87512a29049e06a82550256054c0228127008a054c517936505d90f1600382f905ee128434c82ab26421adc06192b30022012413e92fb078a221c1df8f251fb23ffc1508ae88943001c52d84a114ce0be417b8a850d9a3c94154838113530be417b8fd91f3242644d44a678942296c00381530d3e1ccc398870708b64bd42779333044e012452ec12f149f22fc07a44ef949e0c9453344a194b62a1427780f301e2296c2a082f905be095409580070552297425080b514f2080c0e0819d262606ec534806a94f3001c02282f905be09540958153041e1f7439b81550ee20d54035844d14d33d2c60888ce8943285c003804505f20b7ca1180c106aa022c0479107149e0c946218b3114ce12841fc8e6325ea314a527ca4f1695299e61e83f3166129762778a5b000e03cc078804502a61a7c39987310ce2297405a8a5f13921e4c724932c94c324c41928a5094bf0954095820f0ee2157a52ec007008a1a7c39886710e660954095942301820a040c683a1101618d252dc00705f213bc52d82f7110e403a52dc0d504aa04ac0a98045024f03cc52c826d145e3aac9ab80c10db227240ee8a6d024d296602280d504aa04ac95986670cd20034755935701820b6414e8063083d049e12a812b02a6) (ReplayFast.packedGroup 6 0xbd42bd8a990aea1a8a197cab1065e335a41ad44511b226444658339213a21bc4c247e585ea278219cc339199d05ce0b9950a8fc7454417a90808f9f0c1c01182cd13751f2633c87b28df71f243e78212897b011c493441f883e49ac32042e785ce0c62238c7070d05107e97691ef0a9e1bea1ffc02102cd0f4e83982e11f550f162388fa905c241c21c8ca9b065e319a19cc32f15550be600382f7902e1cca16fc40525e5094e15d8373000d02264a5898480df21ec8ad4007883e01bc00382530d324acc04486ed0d6e0ffa129c00700de094c1c892cb05be2ba41e9833885bf001c044806f05be4fcc96592b30cce003419c83c506390b7e129800700de4b2c04481532a963e8462781e5048a296c0798a5884a70b7c9f98391000e01bc965808906720bdc0f292b30cce0034129831c85bf01bc044954b1f42035417c84190722001c03792cb02a60bdc0f2804525660b7c0338ff90cd2023433187710056068410780f313c1107e0378a84872301bc1c88a84878b094c0f24391800e01bc4438fa0870b0a94514433980de0224aa542f785f20bdc7f98f2508fe404a171ce0906310b7e17182df05f24512119c41902aa20d2104c155275505161d98b0a80df0e140bd800704120abc43c83c5028a27541c282ab049a054c25e833911f621e4003820905560f140a9824d055e0e144ea8145097a107c568823315d201540448a8927e60c1c141831d13b607f404880dd04a604045188391119e4bcc553841d0d5e01bc3f28fe1010645a225ec6710d621b74578831d08a606060fe820b106e060220fc00704120abc1e282ab070a0934127815306721e1c51e84bd10d21b1c48143c5870a05ec1c2800704120aac126953687731d0c43486c705b10e1643c800704120abc155824f0112262c1dc81450d9a0ea41e2838513a90f1636682f905ee3ed479289a906d23f1c1c38c67064a30da1dcc98b10f2001c10482af049a0ee41e287e301e6486c00381531406023416989af224201ac20f8f611eae27e47ac441f94f20da40658972878b0ee443c87e3000e08241ed85a50772262c1578acf06d2426489083c500d50ee64eb82f905be21e488780f301e2082490d82f90112262caa68879000e093404682d30182107c0ce83b900ca261a4ebc0070112192417c80891316553443c89e09317001c10482ab1223054c517826491f71d0c4dd48cfa2ca0bec7ee489d83fe084407e4879800e0824044824f0b2b1cc439986710f0e366a277c0fd0422318a071c09101c5082627782090b2a29a21c2c089000e19241c28a168b2b13bc17c820911f513be104889d14aa082416f889d159912865a583f319090ee604683b885c721e427788cf08fe0b8a13ec4f7255d082613e8209000e093c04489d686bf1654035420989420be416f8209000e0934127808904fa244492482b906be451404682d3159e0674060491184fa0b7c10480891416504c7a2910d08fe43d23aec005041d1286104840104fa001c1548209049a093c04481530eba0954095924901e612840f2475d800e09f410480890e8219246b047418552093ca5a8e5b22aa019c4be87b1133e1d048f4834d12a91286a5a8e5b00ce2a7a13ec20901125532104c007011219240038089041212840a9824f1496099418e831901224fcc13e854b15420e4c74644a182a6093c5258265049a371c4ed4209800e0224324820887a7233c17d8fe508fe3f6a104c27d0412001c3ae89d5061e09bc13683d325e61282467d17f08fe45823aec089000e1924044800704fa08244ea830f04de09b41e982f905ee3c94809875d1fe611fc544475da0263c9407a8227175a11fc3248ff28413001c0a9824f14963aac126820926ae02f2104c00702a6093c5258eab049a02f4003824d04da054c1278a4b04fa09bc7558955061e0f4c17689c9025e0b6438786790832022411388cf249208240c78787122207943ae4939956a3e2a488c26d02a62724187826f083202241138a63041204640c795170d4618540f28c8e919f09b40a989c9061e3aac135826f08324d9411389cb14c608243d995170c8a084a466ce5b03c909f60a98007049e292c126898b02a6001c13e8089113a4d5c97691550c92022449c489d800e093c704480fa45245546b04127998e3f5a044c12701122a12191c1fd275d049e003812701120c8c1ffc32b02a6035418e800d10d2030c009939708b62922191c089000e4b2c99f8045257e4acc334812707fe375419142e385c643ba1ffc00d101e0c72044c089024e001c0a9824d07fe2b8437380c7097a05ec1138a5d117512f60a9889d025e276a1ffc007049a049c51c88cf15c21b9c06388cd01122b640938153097a099403583ff091e2444512912087ff02244668ad902a612f457081270dce031c132806b044e233c003824d049e0f6c07e8a63117e17041ff8a612936547c5604a6195b244821ffc1270dce031c132808915b2285ca0992930e6618648f390cf15ea0ffc88c911d097e447a467c007049a049c4678a39aa6e05ea467c2f905be2b8437380c7119a022456c812702a612f4132806b119e123c4888a2521c6504c8a848cf8112233456c8153097a2b8409386e7018e09940358227016a0b7c003824d07b603f406988bf0b82289451c88cf0773375438783b89473504c8714a2594c2)))) (q (q (ReplayFast.packedGroup 6 0x1d0635a912e826704cc015473f91e225c417a91b908ee3e2a397c7e518a1063e002818e87ff20e41ff42fb86f6094e4d4825305f6415237cd1311eaa11cc89b46bf8c6a1cba2b5cccf064a3122278c0b513950ffe38985d887c31fc485642df85be32ea1e9c18d01810d7e00d83fe86bb4cb4140425192fa396a108cdd5273507fe0ff821101e908ce055846883570aa40c681aa824f09441198649024d094e4d4817105f63e2a093c12704a62a12119c233024e0944aa68a85000e0d741dd82b912fa09c4139846903c908ce12883d30c92049c200835f08b62a1415a82512a9a52d411982e114060aec1e480c70a222ef21e9c127150a0944aa683d3000e0794a5a8b6e87a7049c1e982b486bf09441af8649000e0d7c02294f707c2105c1af812704a255342008a85000e13c4154816503ca396c5b744f187c20d7c09382512a9a2a146b083bb0e820ae21f0c35f04a21924003835f024e2a14128954d07c22dba1afc127150a0ad415d82512a9a0eec09394b503ca282c1af939c87c3049c1e9d4b503c90d7e6ea80470cd211021a4c0c710c2084a17cc2930abd09460938a8504a20eec3d582ba84a3001c0938a8513c2100417c825107a60aec9c983491c921e341af88868693049c542834907a70be4128800706de0f121a4ca5105710cc65a5832516610be6003837d024e2a1415a825108020aec17c939b04aa04ac11d8127000e201c408829306620a0445280110036034c11381c514bd0cc612a812b07360f0c063821285f30944399939a85e70ad415d83bb14a10b866c781fd05e5094617c8251024e001c046840505a50aa607980f1041d09460938a8505c222441288127150a0aa4170827104e610040038349142e03e42a285130d9a105c501823d07e20d744f0824f1eb6490484c8683107201ac1e9840b05a225542b5833113520c940548b3087a74bbc201920a84a3049c0038a8505c209441a4c08d05a60d24022955086930eec15d42e185c20be6003837d04a10bce9f486710abd0946128920885c3049c542800705c22dbc15a42e1824e37543388007106a524c200828100c6218a16fc325188909460938a85000e1c1ca08949105aa006c1f08e090e66199c34f800d10220ad415d821307360a02119c9f905e60b841e98a2508f23cb2093c12710f60c1c0118fa1145e4d5a093c87b1f420354093937f10f63e84093822b000e023411980c12846011c02182df2456094216fc87b1f4208ac06a8419000e4fcca6d831d126e23940f284f12a9508ce1838023038a02dc119425190f63fe404680c1008e079424c954a824f21ec7d080d5024e4bbc046812704a221ec7d080d514ee001a128c08d10f63e8409380b7060e008c113841901aa001c0e2820f0ee24b043388a64824f0944093887b1f42035400383490df20be45de93f31ff20b7c46842f984a2049c17c887b1f420354656831d0d7e4b2c90446bf9ff212621a4c87b1f420354128812705f2001c0638783132e503c13b83490d7e2ef4202836306de4bcc4be846911a11afe43d834925960be41288997018e1e0c7d080f9024e0d5420c80070a8248cc4d0880910261cfc109434984a20be49044251824e0c1c01180070a0a508c128834914720034481434990f6049ca11808d0182011402382510f06031c003850506aa0be420c840525e60d24aa581e51cb61ec4109881301660bd422ecf8b234611fc8f1434990f63e841a48783011a03040238541093221ec22e80068693049c003840510f60234060804714621e0c979849d13d509460038505011a21ec7d080d50832094442d8a29146d094643d80070f0609fc3388e0e824f2334003840b07c20b2c166887b06aa3e8406a82f9060e008c20c80f901ea1b3411781270c26031c3c18861281e084c35f87b104a2552c72d8a3d24124b2c8ab42518a8248cc90492cb04a226841a4802a824f21ec7d080d5119a001c20582cd05f20c1c0118997024e3fe452a831c824f001c904837b06de4b2c24c954b112a40240938a3d02e232fa4cbcfa101f20d541e7899711ae4b2c09384ab2a96150491948cd800e102c1f083df05960b341ee887b1f42035420c80c12846011c5258a5901e6083c46687a7077e0e9413b87ce919b059443d8fa10832031c3c183a1042621842a288cd2a95296643d8fa101aa10642d28a310fa6184c063886104261ec424e8fd0949721ec7d080d5060e008c525831d0f0629563a389ba949721ec7fc81e5136e552a37cc7a7077e1be251ec2f305f607949658fef29ae48ea51cc85b0a9128c66b084972a951afe18380230832084c18e85d90d7e09fa514c29304fd11767fc845d265528967d182e120d527e678b82dd07a6551c78a49e186f60dc415d4181878e06023d6ca750f5a1a0a4ebcab919b125364a68f20828b31940a28cd093ab088453949a99ffe3c824c8d05b207e11fc7954127824e0beca9d498b808a4c124a5c54b0ec1240e3bb886891f7177c2bbc1190aed206e553895b08a6206c1c848d991b23ffc78c48dd9fa6236617d9150919f0ecc62e489583ca2c0241ac3df038a102a40dd44511ba225419c88351035221e87182e11fa5196632c846690f7094c3d5c37d000d0b8e06382e28bb31ebc3d586828347068c2ec4837a55620da43cc70d042521be82a82f5203520de2988ada8aeb) (ReplayFast.packedGroup 6 0xb763c687a883273e2c8f190c1032646e2129c13b1ee1082635987b283a30fe41f98c888303326c1fa8c7a828b0fec5804127900e3da2013c7a502cd003658188cf18e5001e006832b06aa051409380270d26001c15683cd05c5001e1aa8145004e0034093800703a206043738a890412107c155837b10960c5a104c1270dce0d549768145004e1a4c006800728a60824261854b0c820ac48f79155066106061aa81d1028a031c0c0922c828b049c16e86e7018e094c006800708022a9c0e8922d06320364156826b08a641946f3814485bb074409380270d26003420082dd055a291a16ec00d080207449768a8904a60ac48aa92ed024e009c349800d078a130c4a542af863205ea129c1d1004e049c1558693148e0d520e8c027144e049a0a2d0e305ba1ae2013c027001a3e82013c0272412051412983cd060a001a013c007028a094c2ac81d1004d082619482ab008a2874a65820884a705141e482af04a64822157c00d154e001c0938145001a0d5412986dd06520bd46f381d11d56226c3a184b284a7003412982af154d094e1aa8007024e0aac9f9814506f61b9c0068a1d03ae2a9c006945d0a9e47bc38d414584a60f1c0a28253000e0c149044145828a094c11680c706aa003409380071d56379c0c1820b063a0ab40c3425384a600345539209055f001c1b782fa84a7001c00680c706aa3aac6f38145024e094c15782ad063a4fcc18c81fd041603740038505001a049c1978339091e2a849198dc7017e514c4f89309106216dc90d800d0aea02ca19cc00d000e514c326432f801a049c7168a890fe2486c39f42af801a0bd45534253855601141294145824e0514157920906aa031c0938145055a0c7406c820b03fa001c0068de70306049c0068355028a0ab49f9895b06722a9c46583bb001a049c36283910f7a1ee44cc89652a1a03bc55185231559094e9828318828b094c0a2920884a7031c1aa800d000e094c7558de7030d094e0a283550562003412a826b10350516093800706f60d5406382ab063a212c0068aa704a6003419c895b024e001c1bd80c705560c744258aa701b20c6488580dd0416536c20c832907e2011450e814506c6100c20485c1023a198c1a48861065e114c2ef86711c9e1ecc2b38a9886ab00340bd425384a6236216cc7130d0507161b882b0804f02fc006c127004e00340e28a8483ff1a4c97d8782801b0b640068027024e001c07c86cd03fe0f7406a83df092215041aa9209067a0dbc95f8363246626fc008888d06350f7e00683dd01aa009c09383df063a1adc54186ec85b3049c01386f112a2031c00680f9092215041ee90ff067a0d5204ac09505b10a762d28182838b1bdc6b8406b8086061a006c3dd01aa10640138555024e001c0358227016a071405b829d063a4ed400683b880d70f7403586f71ae2049a035c3dd01aa009c09392b528464e6c09380070a0a023403586b7188e09fc2268a390fdd113609386950dd501ae18e91d900d61e0a14ec6b70fba0a721efc00d25510f760138a84841b00141094037917e4cd2013c037078e00dc6768037078e009c01b822b000e0f7402181d106f60ac412a812b041a09b406a83b7042a4d5c015800d10d2222c04592d8841b00dc003812707ba0dec15886b704190f760c3803686e31adc2af4331a12e0b747a1420da0c208ac94392cd056208342af430586f6061a17bcf2115ba3fd2088c6350e6100de00382f7006d032e3498a0e806f00dc065812702224822108c1710bd9044606a82ab27e609945de86e7018d032e01b9209006e2022035c7470f9d00de093806b0dce00dc06a8007060a08bc42f93391f76075c63e9423028a084458083c9000e049c0eb8c7d2846051436e86e708320ac417a826b0086032c2268111111d0c16093806b0dce00dc20c83050a8e4bb49f987490cb50c16093806b0dce3acc36e8037004e4d9463e9423028a1cbc58083c926ca0bd4021889f124e0b3c25941458556532c4aa406b806e035420c8127018e09949ab82ab055a09b403594dd045e1f4c75983b70a86455417a87f1160101ae01b80c704ca09ac09382ad05564d5c06a841900d6144c90d86d905ea2c0c182854124661f8c58788cb024e1b144538723028a2c1439d8757131a259431d91a3064b131c8e54305806e031c132812704de0b7e34a86e880d700dc063826504d6049c15682ab1d56249c021804705ea2c0c21188a7028a14bc4784037824e1eac01b86e72a9a01ac42f8211824e3acc00387f126723eec71681d7284501ae09380370dce55343d581270dce3acc36e80070e5e1fc4002939b01e6151c27e850529160a441ef83dd05621f2c11940378f5601ac0938305075a15ac01b854511e6084201bc305075a15ac1178a17013a001c44e83db0b4a1cac98f8c2903ae2134409833106e223c416f8609006e0c9428c8c42806f086400383f11996335c39280368ad7031c09386c50ad620d428989310eb352b4a864305824e001c15886b7060a1d6490d85450a8655348aa87f08eb308bc12a812b07b61694395931f0abe075c41888130eb20e9a182c2550256031c9cd883501e21b6417ac6b905ea0c1241ad39b140623c4062845e90230c441584809800e0dbc03582fb85f623723f8d4e705ea261a3f7c7cf08151f963f587ef13a50b7e437812105bd)) (q (ReplayFast.packedGroup 6 0x5541c5412383fa4b92033c6b50465014e0038067052e1e2c3c6878705462e345738b8f17122e4442c82210bea44244b0890700a624447d082cf05ba2e0c11081e5088e048c0b884851709048e5c1893d085a2e12029c78d17122b9c3c38b8f0f161ed47d082cf075e014c12c92cb11a2127446c849880a711b41108b912212257448e8961127e251c2fa8b8f10b2014c215893d0b0e047c091817102d6154c35c8f8924aa4ec45c586ab0d52169a029c0e508da2e445c7849d0932144c2a08447170a1ccc5c3871f0e7613d48608f8b00a62262167c005229e0fdc93242a380ce001c70682a325960b3c6eb83af04b2396c0f28be0859f0a5c03382a30f16383406180112596127424c89b704b24cac2a08fa0852f001c033832b1bae2e020ffcf51229e44ac23f86d080cf019c00288e503fe019e0338fa1052e1a6437682a18d6e229214bc007052a2e02033c06709220a5c95a8fa10a8201d442687aa852f019c24784910d8a001c14a89e5171a2b9c5c78fa101ca15042b58b85170e0a1403a871f17220cac1d789c51471019e236800700ce4b2c246829513ca3e840728297119e0e647bd90b1235a015c3a14297971e1a5c9659331090214ec4844067800e019c95a80f91229019e24a846d000e108c14a89e515ce0a5c7d080f90b4a0ebc4748f5b0c26019c79186e127de0b3c1cc80430e350a5e003846d0656108a14ac297052a0a8414b49158c4e3804545491197062e3429a8b8e92133dec85891d5187e4372211d0812256108c6494903a5c22aa23a5c4a50d050a2e1458c5e89031a5c97d447b8e9612047c4847b1ecd1206240847d234123c626491c68987130c8a148e78bb20e92472c6950f8e1f343c386be84d31c2c387826891bb044c1ad48d98a824caa10ac215066523461b58428919f1d149314133828604ca29dcb8d0a260e6429d9263150123364a788c98a820312456c6a10b3210f214ac2951e6922265da932285970fa41f582cb1111146e81d904f0afe414226bc5330a35086e10d8b6a85d734dc175433989ae0ce23d0c2030f41229648880ec913b001410a43ff90820ffa44ac517182d148e01581138226148a250c4a117dd044608887329117217c51648718fce129236ad20111ce1b542638fce8da71b4c43846d19706300c3688c00815b3b3433c80ac910f1c2425d4879911642c240dc78512111c2638488788a4b149440d484b80ea221a292d2ab158e149468647eb8a3a1faa3bbc81712111bde8cb884b23850fde2aa807501da4d5c37b94730eee21a41fb489182a60a22445c8ed23251bee387870b0df520264048a8e910f4d5c07645b78b6616dc2c68831267121ee80291bf099e474236ad2011f951b4e36a86d319a921c63698ba890df001c5f0485b83fa1442426c0ed15864d5a403c393100d212e2659006909306a46fb4835a01606bc8284827a5da4bcc45743af875e2e0240ec78b2551195e33886690dd90b3e3d388e90cae0b3c79143af979e0ebc576481b958a342c2938d269027303c4928c0c9013306c29d8c1c900f37dc0d494ba8fe3411c80281af22dd1fbe501920c8fd72c8467047e3840a48b23e7d15b1926423a1fbc85b07ed1f2e34986ed0ce235c2151c2a318b11ee6434831c8da71b4c3678baa82231a6c40581108f5b17642f547ab800e2f8a3d0c1fb03b11e0e23e8a348d5b363c35647738532207200cc29900311d1e14c88708e87001c64c473f8d7a488a170c30f05c11cbe0a989fe8e571dcc4ed47258f62267a375c299109113063f584c08db3217450a45e180ca178214cc299065119ae2e2858d0cd212ec010866b0af104ae12a812a8bab00d42ea461f90aa209a243c4190c3d021611a80848583001c16044178a6a121a1cec417073919ce01e89148caf4e3c4564075800e01d225fd12b227612fc8a0463ba28218ce7e984c52275189e4ce91a3201e135c8ea432b86562e022bac57509aa189a2bad13f097e451a2a7c5750a9d13668d1919309b2467a2f6c3d5232510063b58400861b0e9c9c78770857b232448e830d27660af424f87128aeb15d426984d9226117ae9c789c08ad744d47a880570ad5177e7598649057515d68a3912709be450a2b5d15122563d4484091350d1e11cc4514567a10212d48954559899244f22a7d153225a13548a14523822e083a282c153117d130e7ea84c5227913061a983e8841319e438782090425003e8ef90bd236a003c7c344778c722db423b44b3823218ca23bc6570bea17dc5b24475800a0a42229cf7d02e24122226c7ad0425107e79b8c2688031da408e43fb845648aa1fbc7a10ffe084a04bc097096d0fd605a80b700550f9e1b18c1a87bf51445f943dd8b8e186a14bcf51052e42021e6c3f717b50f161a589ce876b00141344391825e04f401543719eba45e4240916e86df04e4096802a86572fc41da8aec85272724195412b82560a4a1b1cc1318110d5664083f3168d026e101809b0ee107760a989a703b90d261a58972868f0d2c1f34339897e4002198c21d1a3e344c2f58b62843b0874260432f865e2c9c2f98b28865f17dc1a342fd86e6543a175cb9314220bac17e90748657069420543058cce19cc3cb42fb9e7a0bec8de84811ee50bee23a84771f2101ae03589ae85eb1cdc3b8820883a3074459f83f5169d0b8e169835f0375) (q (ReplayFast.packedGroup 6 0x4ec66445618f6e1b4445041578ac2011c0ab86a50b7e030a0abc15700a6158411581570312169490d82ba8ac308ac2b081578276055a2f7cc270bde3032301c4e5099e472a167cb9b174e2c9416744c189821a0a167cba317561b4c4d5415782ae0f1c115818319924924333825b1149055e1e3822b0306055c9b992d31086295c167843b0456060c11e8a13011a1b3210fcc070c062254616411d928e087c55540df8416047406f494784462c2a493cbdb17ca487c5f548b5817e073c4f447478dce127202cc07500b205ea380c26b27e5106603a817b0832084a37bc3291f420ddc34d873310161ffc3bf86f70e021d1c1b9836102f622d44a347478e660ddc7d0877f102a1ffc405869b06521bdc33887070e8e222c2a6474782f6249c3a346f7930a1a0c09582b48bff2fa45e78beb00ba2f6a111c22313a90d8e1b185ff185d14ce2998af286730ce437b48998b0244a241ec05711310d764ce835c801f20f400749a58c5218b43178d30933f00142de499da8ca111248cc12b050113d600284f490c724bc08e417f860a52942ed40bb82fe010c0be8135017520f67c380e92015203e48c89a481c70c3c07143ab907a125219cc33907550d3e11e834e8a3b218c50d42c78a3a0b1a15fc8af057d1ee614c87b885c30814170410f847e043a238c23d08e11c2e11c8a7a835703cc0d543b988da203a104c70b0411077611381dc869f0ee41a749978476297a177c23f05dd1a2e34a868a81f71a6c07d43c5880a0f122c8c47d0b210e1601a838485970d4c165498d954a0ae24c2c69312e31b7c3414965891e01a24a5c6df092e1b0415a45f18be246c454885271829251e18e82e7040a42e24a1c9c903bd0c7e135831e8c3b18745f145ef8bde2cb249fce091115249638389cf273d209e42681a9104d16be2d7820e916b0ab424e4813a7e605ea157c075055d14c6298881291174bb40bd483fa45a05ea299cc1b17a6261460f4415882a280a298c533124a14c45494533952214cc61645eba81e09d442085ea8ffb20c441f428b9c1a4bec1454125824a12723cdc223287517662ec89b28c9b0e941d188311475169e42a87568a5b142426b450b8a5a154215fc5090a16017c15f414f8f36053c6fe85a68a6f14dc3fe464b8652122c445854c8a5b122c45a43238c960c8c32644a5800a129228ac52b0a2a14b45654931800a0462287c0df0a1d17b62f690b090a7214c8584805800a2012328c85d0ca1233e42e93388dd71b340c1812d0272233a292d4b507df4bb429240dd9fa20374070846486b31bac1ac83ee8a4b14948aa8667175d24be2c794a4924f07f4327492181e250aa48ac7ff1016178a3ebc0050aed0e3e28787d7071d244620a94ba9217080c2ed43ef87de0c5a3fec7fd157a14cc2978aba92133d1c0748fc091d3423c64f915a91cb406c25a903a913b4fcc132854a909b4bb46fb88ae8fd70c4410e42c7858e1fac2978c56906f2274199421d92423c8a10dc21d109a086a292d2ed22aa1bac7c0831689af149441b84d691c308140fe81d891b30fbc91648cf917e4dfa450d091193e457a445c0df0a21135e26b8ac90a322b6a06fc0db01bd214e25a91928ffb14dc8f98ce28e2f1c5c2a5479f8ffa31e43cf8d488d7332e473444c58eb61ae20e5c1830387072c0e1820e8757463c2628ff0866317641d5421b843a086c198444d90621132426c3310bce18045ba48458c3e40e2226c8391082113241fc83910822114226481d8e1a4842394c0bf027a07244f44637839e071c31b4435886a1ca22edc9d10bb50ade15b80528ab32eec2ac47a397863d345f2461d96f62d0a1fcc3f917d9118e54880a316590fe666983f916910f86258861c86cb102c1b283e0812302443d142c588c6119433882c4900f49747e947d394562f82376c00717491b8600388a087670ecc63045ad9ea216b489546bb8506014a1c2c47f07091ae627d820e8d57214ca3446a98e124a5a32bcf6701d23fb2309c099100d17d615880528b5b11cc89a45878572014a050c0a10ad32cdc56f83b31699136626c84d309aa478221ac90b0869026e1d283a30bb2082c382809a8a7714ec2b484e109c6454a2b4cfd909be3f521f1c8e107c515662c3856909be15622c3d13122a6131c89f4575808a2eea2b4d12d099a449205dc18d017514ee898912d09ca3f2a27ac5bd1219121607787428637192489542c38d2e4962150c2c3048d09ee2ba91311de2449a12cd12b11da42020ffc8150e65014e003827b00a64b2c7068b8080a709ec15081ff00a608b40c4815702464b3442194871f42229412c831a83ff014c00381ff10be222ca4292df0faa0ebc3d28fa11f7615a44a18be083ff001c19581fe854309ec029853b093909ee02984f50de2207413d92cd024608b40c4884302ae24b4497427b89ea195c37880071f4209ec1d78681054226ea13dc05309ea1bc47d085870a86207445280ed04f612149ab458780a61bc441f8fa08ad74fe45c744f580a613d429dc5451f4113d60298fa10fa603b2242c6bb0cb5120634b8444884716b42bb43f7a64e0e6642e87328717129496442cf86362292151c135017d0a5e11e82691375014e14b8053259a3e84943822b02b2121c076429780a63e8412cc23d0246061c9bf928700860556046815482d708f4021808d2926) (ReplayFast.packedGroup 6 0x32f41d98b0688431e342214105884204146cf484990924bca310c1a920321882444c4f7242121c602b86af051a36ba421c0ef152520a67ae81af1e4111f623e89768cd7528c24e40ad8cd616342228013002a02b2268d1c909a24034394d1c909921ca48d04333811a49ea086c10d06651ca6a5191c9099a477a211c645101a1892086c10d08463692340c68110511c8e26a8722876f0014394416b806e05aa111c005076d04761bb805281b7036c83c40e38446047202fc05f01c51e6e31c8571006e1e6a385c24d0e150a2e141828a89e3089c2784835847a2882416c153128520a63d386f28d131b944b843e788621ccc9ea868907ce087a344c69d13ce03164a780c48af316d42d986bd08cd0466a5585c50cf2024c2bc8e8f023119de34c86768bab11fc34485d4870b138c1c245d5a80e00242ea482789920e12148c29100a5207e27b94668bdf118429e4375965617bc1ba92a08e5725f417783348ccb46947c7847323750dee05f817b000a07040e4812f06d20dec1948043138619941db807511b105860b083a28ccb1f7433288290e551d2e97d895111cd0e1601a83848e93167c7b8441fa6aa107a34fc69b122916be38282c8818722ec22d86cd01850766117881f26710256331809503b1103602682ba87c711b4248857d000e0a542b342e38b5e084a048c15305c602440d283e30819148e2da846a847f08fca5f80990a4502461af80908c6f286c31b80be889b11342d8468789c60f0233bc2ab0bd11436156850c853711b43d442118536084232ec88524d910d62488648870b11fc3a88687000e0e1432e84348b7f23c48f043d5a10240b4895915107aa45322dec0050b790e3e1c792108b7b203440085bd0e95066610281990ced0a8634782a08a1b1a5c2f4442382160aa21e8c00707a1083e211820e880b0aec02943d183c216fc59543598e9214346fb922c85cf1a7c1ac90f305cd0d661ac824d1f410d6634f8e0906b102f634f8299267e011439983d104be1c1c04687e7080a0b2c41680bc859709b413782cb0d050f46022869f07a2371c87988d8804f1524013481f8b8e12ca3ecc7a727c51f2e3828a6e801f001c007417584421f640ba43ab875612723dbc48f1c5916e63d285b886c7055414e812106c51dce33794268cff2f945f08bc3179e19fc5f4472fa332462426691948e47137c4c04717a256420435d81508cdf19bca0291a28def21e4375d2b923a91b461d680528cdf138426f900e82531ad4247812887ab161426f83d48c97046405845ed8c12158c4ee864f107244121cad4ad22110d76019898e865f1a0c43886628613338c559852719b50a3e002828f0612124437b4309851e1f2c14783c901950a3e1478dc70bda1bac37b8cb713ce011c325428f8bda0ddc1b08373051e0eec37586f7056a122c34d854d0e66533c413879306b90a3e2f6869b06f20ddc1b083730e661e4c40a880b0ffe078437586f7196e11141098011072a19bc14786d1000e2e345918a8116fa0cbc7d8830912111bae2a885ed8dd61bdc3998431299e217440a85ec8dd71a6c399885d102a24fc38b40df840a037a369c3c71f411b4638389251ec519be41c8395063a0b9c10283ea8bdb193c0fe877302f5020642b808083771b3407a80d5037515ae444856a84eb03b413a91d88ac3215c2b045cd809613021f3c22f18a90b4e16b82d30e1e4ff20efc213073627ea061c22703be04bc09e80c287a70f4c1f38bf48b7f16fca1f88348b7f40c47f081b122ed158642c8c308a5725a42f64517800e2fb2282c22f01ae150c07e44c18d2e1102243c4cd23150fce567819d29150f2e28b83ca87cf30042978bfe87a70f4c294852b18590f4e6068535181d019603281668113001c04443cd8a8a22e2044c03717a2300c5ff8aef011230021e5cbe5168a0fcc63f43758bf617ba1b1c00716550b3e1e68bf2853b001c01b8aec8457107402b8e208387150440f4155800e2f9a096c5a90d7a1db43d94037825a00dc05a80b7045604d40a98a12825b00dc09a8cc8818714140e1403782a6030c07c8155008604b401b4155818608ac14e40c3800a05540618053030e08ac0c4804302b24b3416781c500ea0bb2167c0c30702061a0f3c05307ae061a0aacced0187079c11580c302aa05f402583d301e9060e1b183e682ab030c0f383c70456060c96980ed060e008c0ac822b26fe121c02381548187030c0f3937301e24b7433785be83cf0f2c85381e701e20f2c1e3822b06ea0b3c2a194230b9a08aca36846503ca001c9528b82859f079c11582cf02fa1302167c3c70796079c1ba83ad0a2608aca3692d5254a0b3a1bac22b04720dd40228a13011a212a0f3c3c70456079a1e5c3c70ac20f2c4a283bd0b7e508c49688a48b9b05f44dc820e8b7f08ac3754561878e12641de8ff9114907160e282ba8983010c1e94477a25a252481743fb8e46404209bc3e708ee0d8c606404180ae010202ecbdd17f22f445fd805d17f9030e06181371d02173439740c382760fec061427f923646820abd2310981030ea7c81530b7e08ac1e38157008a030c1ba8a130cce006c13f88a482af055c1e385610b7e508c4db88a48d4b00141e94561878e1a940ab857d0796429c3c988a51ff207943e980070ac11a9609d85cd86e6061a192c4df0649025e2e680968b7f))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac2be817f020618ac6e88e7f1bf619cc765417f8c56382c6f08e890ce63bba081c4cf0f5502b6417818081073a8c20780830c5e18ac31686290d420b8405685dd02fe07c40818cf919d633dc52681eb033e15b44a781db08c2216a081c5dd1cea0784245810283e30b8473a862f0c5618b411481db033e07c4245853f261251d469741f18d4218ac3168cf5087a21ac21c928a82ff0b842ee8e750c5618b40c2817f0452076c957819f0a7e33d443585b282ff0b840c285dd1cea0784081c6a103e216cc815859308125292056c083081e0b843508efd0b3222b40818e4914da122c0088013002e3814056817f093e09e417e82e90a7e183425b42e981062094410862d0c520ba46a383f10ff2203c17542fd889a14f46f442eb80e218b43148d1b1122139a174c62d0c521e842d98cc284f31fcc40a881916b64d54175891882ff18ac316862902fe206479b93550f4216cc6a0417f8c5e18ac316817f0f2e37a43b3844d1b9e372c174417f8c5e18ac316853d02fe0ba430d417f8a7a18340cf8dcb0bb6269441c883b25be1b0c45783c9077e09e2056ca6d002e0054456848b0b321a840818db30c5e18a42cd88d5015a1724306861108de05fc3d2902b04161e8417e83730a2230543188b1b060224e473b42e19b660b842458491088215f42c984551ac635ec6c191f1084d11566ed8ebb089f24dc48086d11dd511066d982e11b6611047248e050916113c48289371d75113e24886751e0511067248491091636446b48d7b089e398448242e98a7e34ba170c6a1115a10f4220886b002e0b846ed81b11df90b8645686a10c5e18ac316862916a62d645aa8b57116a11840c285d281070b846d980831d46122c3a4408381064864749408381060b8690c8454810748642578695128e241445987631d62020c74a8705293a0b243ff880b02a6129417486ff0d7213e41704947926e35d23b1d2191aea48642e18762895f4864756844f120a22cc4a3408391fe243c317862b0106474c25784cf0dea0b2475349479d5a39343b1c3811be5109e22789371b2104263b18109084d250e382865b02dd24fe38183b4926f18bc31691cc9237137c3d549198c5618a46138611185d245601b80c8922700d401f8d6291f7121c92f897e91bb138c3d548d78c5627f460548b5a85a20c42f648918e3e35122b1c62f0c5226942b18d2c907f020c317862b099e255c41f48878cba361a436c5c7041920fe3158629099e473a41ec4cb1da1107e20f888b28cd107e00380bf0c5618a420f481189921eaa368c86d0ab51976317862d00ae11cc228448789924792192c325090e468a2dfc5bf233d091e14186d08013235c3f0890308da204424687ab048e00247aa8f4f09ba3c62123d07f1f3a13748424009801220f489b400980661a3c10082470012015c45891330cba3f32408c46d1dea1c5a3f0c46d0922140e502871688d3015c343421388d2140c10945e78be6179c61347c9a52e19c494b87c90bc51f763b786a28da704d40c380370da5119605584648f73274c96f42918dce0a423cdd1e70931175e015856f0bad1c4627892ee8e1f26843d54709940a1eaa18bc0d504d628041dd89cd04ca0c5c3dc869910211bee3cd87ba8d8f04ac48c868310d21c4a354c075107d02865d280a11345046613782ce800b001408c469f800a23720ecc00503b1024600280908cc3001486b42e3800a0b8a32dc0050d3d030e00280c2841f00141074637800a18da226c00508990cbe002832e8c97001432541bb800a06ea0efc00503bd02ee00280ba839700140e541c5800a071232cc00511690e2e002838a898b001426245e3800a1aa22bbc0051485019e0028066852f001414b455f800a221a089c005022513c600284f08a3b001437d44b3800a1c221f2c00511210446002811087b300142594209800a0822119c005046506ae00281aa8553001415443cd800a196217cc00505f10b860028a1e85a700143ee42cb800a1472055c00501550a26002865a84d300142f1418d800a0632127c0050abd08560028c288427001449b41c9800a0a220d2c0050fc1068600288fa830350342b18e5c80d700140e08391039202aa005c06b00160aea0bcc51b136a05c480e405d833a07d2005c06b06d6023402281790d021dec1c0837d05720b840d086710e1e1c44511870705a60b34136898b000a08f44e4806b044e298c27893650aee002c2ee8dcf287a070c1e681e500ba1dbc0c0917a834308f416b826f137505e6035808d047a0c146f4866305ae0aec127824d06fa19841f282cb057101ae0028053047a01ac13486dd137501ae345890d0eca1d9c34a875f1bd2014c0358213000a023411e866314921b1c1ec81f9040a068410a8343264209344aa8179034a4de2109c00500a624343b287671bd202341be866305ae2044363821310c2537405f4311800a0c4432d406b811a00dc05f8225047a01aa167d0c50f7107460e882cf16552426434935685230014148410d800a043235fc77f0f221a0a31ac5390a3e2afa162c4f7058918c60028cb70c621cca005c9c900150fae00286930f9a1f1c36e863509b61afa0d2c3eb034a080c10289648e471c8c8e284c723ad22de23988b691e30aac97d48d9a2b645ec50c908e91730d8c81648a18ec22f8244ac91317c1110e15592b48767) (ReplayFast.packedGroup 6 0x145c2fb8007075a0ec40a68bd510b20864090863d12c2224c0bb893d03da257c95181b702d20a0c1e4808717ae17543ac40a7878e027e0038aec810f001c57680070a2e04841d68859141a0ec404193bb278e25840a58149013e029c4f789ed17ae26544338877291a01e2041c85913620ec2030c3250b7d016e7b38f870b0a3c9a026c1670c6d00fe34a899f0d05000e6028a9700e62bda000c17f00b63c240268efd081e06d4000800300c215f42ce858f1bb6042401f84f711f63b42030c04d1dfa103c0da800100061f3403083b51002016c78486290106042404380fe821306d4000840f091e1ad444781a6810f013477e80010f9a01841da880100b63c2420781b50d6a1a5431584f70a863b4419484c913a2235c6924083809a3bf400087cd00c20ed4400805b1e12103c0da862f0c560f7404185c70c8e13241ec84ff1a110186207804d1dfa06d4000848f1c7613f40308547034e2bac32387690b1e2014423405b809a07fc77e404d836a103c02687aa8003000475d840f0302361c0d8817f00b639b47028e0d1dd608446ed836d1cae11248f6810880b706c470287691b0e05fc01a8181036238340ed8f031dfa11fc2c7808300b63c2434d8ef30f6a11249d888a90d4e489c23880871c71076e0bf8d871e0611fc0a8804d809a131c26f8ed1103e3c220c0c17f081e361c0d88f031c0a076c775818103e1076e0ed81f186f2376a0edc47f053e15f42c28efd0106016c0ff8f08836b000475d417f9d461a840bf41b19b0e0ddc7368381000e376c0c382488303160c47a899a82ff00040268ebb081e3a8c057c48b249101c60a9806a80b700ec92f848680071a5435a8d948003000c0008071088e07942138905116621fc6c38f031bb60a9c6cc8e6d06ee3812001c38106f21014000c071088e0004001876900b6104424a817f015e054c48f417f925635bc09340af8cb61ffc1da405b80b6040c0574127923e1a546cd893f0d05040e34a8594815f0004784405b80023c24026897b0e66107c2a085450a0d000e000807100b63a7477b8d830cba23fc48787cb1d96021c4bd8e32800301c420780011d461a3448d857d0006016c0578913086e23bc912865d1b06163c6c640af8b3a165c777400180e23a8c6c3800300021a3432e922511de25dc26f805b1dd6020e0268efd000a3b42001c0711d4611cc6c340018c5e18b434684c9090e000c913845111de0002038c6a100b601348f385931dd5016e026855300b6528c3508efd243249246ed846d0b02113c6c3405b9d46013402d857d0b0615fc2078ddb1dfa074c48a810c80b7020c2ad81091bb60db472b404d809a016c0818ebb00e2376c2c1855b010724cc47e888680e3103c11b808300e2191c0578eea8207103c11b808300e2191c0578eeb081e01c411b84f70106065c3228647012e02ac1e681ff08da016c0268db31bb63c242718432815f1714049864a8107016c6ed8db3009a23747848efd00e208dc38281db2612020c0268db30c5618b427081b116ba2d840568b5e8107013404185851df9020e02d8dda80e30134315862900e202bc67c82c90c5618a40388d3d0c5618a403880af19f201346d98d1f09c2040c0bf8082815f18ac314812700e22dd43178d33081e36cc2a080af1a3d040e207862b0c5218bc0388d3309ee18b46a0846d1dfa163c29e810312860ba20bfc071024e18ac3148d1f244209e2041c2e900e31eac6d98071015218bc3148c151b660134271808303020a6a038c083024e103c0268db300e220ac317862d0c522d8c5b88b6713c6138c0bf8a7d006e15045bb8ae316b210b45b5858f27ba2cec4de8b790f1214f413085ef09ee242a0bfcdb30c52049c5b180e5014a118a041c007024e2cac0bf803703e206d43d5804d1b66138413c80831d1212c43bb41f1824e016c0268db30c5e18a45b38d0b163607c427081211bc105fe0938db30c5205fa0dac05b1b6606bc0da8de083e3016c026842b0c5e18a42b185a11a5905fe2318c0c824f05fc0f8805b02fe078431586290d36205c39a81270e0a4da4170417f83fe1eac026817f1b650ba60268db30c5618a40bf8d1e85c309e468f42c9885a347a14dc04d107a36ca13cc04d1b66132c2708ed480b7016c11bc04d1b6620f43d5405b80b61f2c0f8c0830f5502b62f688310159076e34d880b0e59016e1b6805b0702076c6d98eeb1c0a395c0848de512750606258818083b716bc784418185923c220bfc4e31e11020e0268db309c61384786404d809a3a8c0418db3081e1a84236843d0b3215f43a48ddb1b0e3bf4781883f08f23b440c28eba820718ac3148d4f094e3532057c0a315a90136041846d1d460134350843d0982005c05787d10f9a1f1c3bc84b313a6014a057c08308da3a8c260801700261a8421e859910d6192402680af0c5a18a437488f30d6a1adc25d84b9089a0e4ca3187ef1222308c1ab854309f61aa2057c6a10e0a10f42e7881b0cb5013675186a1010611b46d9817f0206013476d88171ec608dc38183b511e501363a48dd1115a3b540d880070c5618a42728d7f01d202bc441888512b222c430385c30afa01346fd410388da1d240c088ad020637820c0c46d0c5e22b414d857d0b2620fc777855b126a243c32f80871e1a498471f417f9d461a84041846d0e9236cc4568649087a)) (q (ReplayFast.packedGroup 6 0x8de0fe86a8846315344bd888a844b04ec161421986c641420f8ca49275a1a220f6c3ff074907ae00387531085058e2da85b102c61eda08cc1190e65078626e87aa83bf202c10641dd81de16420ddd48b0375020e09085f701050756029837703aa001c9528b8083b7001c23d849d17c107567d08053114a1adc94e41cb8a6a1c9a01fc7c7096600fa0e0c6790406082c39b869f05a20fb20dfc33504e61caa0dcc3fd0f5504fe35b869305dd04c6113813102a60fd40f0813f105906dea0f8403069101e686582831ea20ac402a807910ea21fc46988f91c7a099c89a8655091a123c8959141036e11f203cc46d00f200c41c0902c836f4a4c25f41b592f64d5a0d8cf2726023e0a0cfc53d0ed240f20c0d0c1084a468a0bfcfed1ada426a0bbc20d13a2157a09ec41b083a460a09ac1eb252e018208cc02b017d0426391872e81ef22dc89a40e79ea244d423981e32255038e90480e31f523cd484d90c1214603a423440e391da3d9c8d1865723061a3c07b405f872e0e7c158405da33e23b485e405189221012011c307004621a2026c17d00a500ae07380510056205440b804d0702078405e817a809b017402f804d00a21aa202fc05d0056205c40a805104160edc520405d80a200ac40a881723f61aa40158817102a07841b6802b0d36205c3ff880b00a20ca438e892500ba08343bf886880bb1c1c34d88410eca0464238404d80561a6c40580510652504c12f87070e3a1dac238832f04de35e2015c7930055000600088728057013403a805108124ee401583bb27c605ea015c1350f0e001c02f8409009a01445d2805d02120de4520802b016747640bd402b88120134084837914820ddc3c38007026a2e9402e935501c6014412a82ad005604f435492f31e6e02cc0bb817f1926179c8f0417f932216148f04177a186161481040b380a20134204810906f2290405986a8827b202429940b3805601343c38007026a2e9402e80e325e61eac26f85be805704241568409009a0de452083770f0e001c09a8ba500ba038c02f828300a20ca43f9813d02ee1aa404692f32916198c13686f5005600b43d580b309a21d4415041778812290402891a5207e2a64354858125e6467479b859a827b01446e341098f0e001c09a8ba500ba038c02f804d08121dfc0288109008a05da084cba5021204f40bbc5590f5504261c18dc706b50176071804d05061f9c38e805d06da0d841ea40e380be1e448f3405f809a10249dc87910f0e04d40f09203000e0de41b6813d074e2e94222853b0f550136028804d0f56017c0bd81090679017e071878726aa013440c805f000e01443d586190f2201d44068801041a1e644cf86110bba29b49a287a90022238415d82b5075a0d841dd812b03be1c743d981090a164d7c4ad88cb0f7e2664475892681c704d403a935500a2038c3c38801101a08343cc85dd00a24d540bb405f826a186440c804d0f0e39241bb80070702238402887ab0d5201645ad8ba5095501360288801026a01d4308880d1b8e01340bd81c7039e038442687010aee0b8c032404d8f2201446e38a1b294601d44068801041a267c3089355026a038c19492b102fe153402f93bd07fe1c4c36387fd059e013202fc98b056a017c1dc849d151105fe3c3880d100208343cc85dd02ef1b14003895b0f762fb209ac409037e04d40bb8819044a1e8447081ca82ef014406483c7030d05a60f2849910dd058624882ba821f043c18641098c222d6c976823081cf01447d040a784161962028c0a7021210240b48a63033e039c0a9822711560fd402880b7006e03949aa80070f561e4c0aa85e70f0e166c5358477048e0cac5d2817704e20dac0b040a7821210240b48a63033e039c0a9822711560fd402880b701ca4d541bb80a705061e443c984450b36001c3d5815502ef405c28d85e702ee160c8cf4177a3363e14217842d1145029e0848409044e22ac0b48787080e039c0a983f5014e03c401b8275079d05a61bc80e70812054c0e08227021222ac1fa82d300a60e04158416780a61b9c202410981ce02d405b8153014e03c42bb86190c224d5465687710e6e2034400899f0f0e1e4410682f50f921cfc3cd892081cf042407381d50185052e19e87aa81cf039c9774109881222ea076ce8d0f55029e05380f881cf10248fd40a7816e029c3c98a6a814f052c084936301a603b40a9884b02ce039c0534167816a02dc25b881d0c22175c1d540a780ea1eac9b1814b10960424069820b040a02dc0538153117e02d41c8840102ce07741be88171006252c16c4167902a25a20a5d36301aa02dc0a9814b117d04269b180d5016e054c45f81090297522c1a8871c82134d8c05b80ed01a604242608e2d0293001c4504109a6c6034c076810908ce1b04189884a821351e46b0886e81db089c07640a7844e029c076c0d701f9029e9aa845e810f021c05383bb1f41029e05381210432021c1d6800707760efc28b85f70c7a2584449817701da2fc45c082a5072a2fca076c0a7075a021c1dd8517076207b410c85f702420efc31e895f254606e407688a504ee0e6c425897b01da155409081ad075a01d41bc877f0f221a0c3ef82cd041a408c2508b9f101a1d642fb875120b1029e0438007053a0ef45384087810e029c14e8fa0814f001c1d68bed000e3ca41d84087814e) (q (ReplayFast.packedGroup 6 0x44d402982ab21961abc02b80312436450407782830ea6033416090e3060e25bca4581eb07b607d203fc0310bbe014a03dc0310032453c26484df227645340478af904960ed201ed12b22a211b42b382590afa0c5426484df005e00f489d4031800e00c48408fd30032453c0298283100e0ac403d915100fe1a3c37e87e1034644ec895824501ed01ee00c914f0f563f4c9498733227618ec03d8d388063001c7e980af228203ac00c914f0062454402982ab01f22a4c17390b2815f00648a78435225600648a7803122a23f4c94992670f5501fe8a080f903d500c67e98019229e00c421a81e1228100c638a87088033006403f86c5080a00c423f831a806323140038c0080331b1400c80af020a44ec362801900fe45442028031030a44ac1c285751fa5041603f91510d8a041420280310916209c895403180fe454436291350932095c0188fd2820b1b1400c80afa28201fc0f5915080ff1b1403f9141015e041424e89e70c661eaa082c07f22821b146818a44815f1b1403f8d032282001c03a8a450032127411b81c5064101fe057912b08fe01fc3628007020a3f4c05e8be1003205ea082c00700a60a0c43280e90baa132c19b8730815f01fc007864880ff1b14202403da29a00144b589b48063219492480af23ce006489a857d06f6262c02b902d21c600c411a8321017e01fc0d681050b264522017c0191ea211b4072848f0136124489a91512256015c0178fd30d761a1a017c019092244ac04d91510d1a3d44247913500ae04f42a0846d01ca1eac26f84c9229a44ec04b921124664ac415486f521c6171401e82352292432c17f828d10e21abc8ba8d6b243a155c4b640199ea203948a78053056600bc04d85410032454407980f105760ae43d58045022a1264895898d265a1b0426f84c90e22453489d8a2315f2023c04b922d132d045643280af23ce44d427980310b3e40b2017c0530576127492d8fd3005e0bc48a8402fa282001c92d8fd3093a01d4017802b279e3c3c07ac8c9043d00be92d8fd3229e45043aa8007093a30cc1be94a322421fd48a640199fa6453c7a8809b22a200641c2912a8033453c7a8802f01ca026c245915109e644d200ac0150d2a006400e892d05061adc19680f50dd204fc2d684ac81eb001c00c801d125a0a0c236832d0ace005600a848101ea007449686b705020cb401087930e66124414184bd001103d634a86b7002a108437440198afa00741968015007a08ec34a801908021dec3bf8293068500662be8015090208ec34a86b7003a0a0443480190afa24b4141832d007a26d408d80f50dce002478f890c81eb1a5435b823b0dd204fc09387cd007e0ed481585730e1d00666e380f50d2a1adc00e828101aa0cb401e823b08b603e4200801912121f8418886e881eb0074496832d0d6e0a0408a86950afa08ec07a811d02361da44848bf70015047608a89b481eb40b407a84771292226207ac0d501ea24c208ac57d002a120207ac22718f900f601e80e78556047201ed23703f600f43e6869501ce40b4031820b04061adc11d807504ce0a5c4cf80f51212093c0ae878d07ea0d8a01ec6950d6e1ba42369237007a1234248810b9ea2420489a914100ae121201ec69525f60a0c35b923701ce042c7a880070d2a1ba4236902d007a44ac2b3857d136a161409081150b3652948a68611165500f634a86e9091e001c236902d210244d402b803c82171a5435b86e908da48dc38b869525f6169435b86e9092a0a0c07392370416042c004854f04f6514c35483830ed64342085c11108620e8439f40e7a46e014c08580e7246e08ec36282830556001c0ac81470096123424885a502b6002448180750e2a08dc5498a711522143c1428a8c82b705640a384910b4a018c10581fb02b5051e031820b03f6051c11181750b4a1aa20e2d1e90be105d60a381590556042c0738063246e082c0fd823b02b60f8c1fa883682b7088c354414782b21b9c00382ab0506047c0739237041607ec0a380f5001208dc0ad82311205056e11b846d152629c454a8a9110aa1fec0ba912b09a609620acc00705560a0c91b820b0d6e17344328f51210244ac37482610d2244d445b80e504cd039e13992370d6e096c155820303f605640e2815b006e018c1058075245a1ab413a9481106a0894281886501cd09d6141897b001109ce91b818684cf01d414486a884c31a5403186b70dd252048199255027d078e394905a815b182405641a38346124416e41a383c612440d141e38d2e486c24881e3115a0dcc1e84219879207520d1c6490d2e3e4a03dc4910d2e10f43c280ca807b00f41a0807a827f52d4188852481371a6c87981b5001e1ccc04d813f02cb1a6c398870503fe06e209fc48f00a61504079802b0b0e10144c694b5008a0594352409b80a6003c24c86e70d361cc438287030cfa1ccc21894cf12f600dc0ff8237005604fc4788381049a1e4c1b587ab0136508c0d1821b0431026e04d86ed0da904fe405802b0932014c34d90f312f600dc3c987ab07fa0434a11890905623c7c09f8280801f1ccc00780518f263922007c69b0922122c3998051051e09844f381ff046e00ac003845b269a0dd400742618f26479a12fc02b0e6508de1fb873310ba2054327897b046d091e3498399264e38240ff824684931b9c0ea42478c9e) (ReplayFast.packedGroup 6 0x408c03d8b9f035a1bea017c733195a1a4c01786db052220e41f2402f8e6620540da809b00620444359879300561dfc0a9802f0f5600f40cd88b8807b1bfc72184c301f6086a018c73312f6168c40a81b5195a026c349880b0f26205c01587ff0efe0e2c0df8153094a1bfc4668d970f56086c018803d079647420e6c00717dd07261bc86c8838b0794036833c83871dcc2f18060835b17740d681b58a8a19420d6c21b1cc618742f98b9e833700dc3c9889e83332544198419789360b1a0c2d433263218fa0c1c8d91fc105fe14e838882eb00442f54155840605520aec69911e1056e14181d482b325143a54027804e08320abc6950b7905560cd8198828f054c0ab41438532282209ec76d041d02ee01b80ba81df18e405140a980aa2a540548a7e81c317e447140b98ce212cc2ed40858a260b1c931853680fb023405c406d89ee151c04b81970c8e191405583cc809709442144049a96a05a2009c143002500b63d386e30391005e03e817a80270de40ea80490096010c00b801105760ac412a86b701c204f407c86cd010e0a040aa85170032051c009836d1119004e043804301f21b140038049009600b400b8013002215844798bc305ae0e445958bf10bee21bc289829d2a16258c4c48961120e104c0ea8283000e27dc5f780ef0b4e1eac21684890e3243d40bf816d00da0c2c454808518d1051e043829d0a26075403a80070dce1b942a0809b0ac22f0c3d5950b0bb21dcc19e895d032e0af45f2413d81c201240ea82b104aa0aec362817b0a2e09ac082813d0dce256c9098146827b075402482b102f609ac00380170026004400c817501c22a24025813d03aa012415d82b102f609ac09f40e183aa012415d82b10096010c00b80130022056c0bd826b01c205745448159027e1d820aec1d500920aec14180070086005c00980110dce08dc0ba800881c3075402482bb0022004c00b804300960ac40ad817b02ba0384133815882bb075402482b10576004400980170086012c0ad817b04d6001c0ae854b0dce1f840bac36f1749057611b854a82b71adc0ea807501f2021c282854505021eac0ad83eb1b35056e3b9833d0c8a092c25c85490cd209a20acc1d500920aec158817b04d6041412a86c5000e256c07b89ad028f04e404f413d8aa21d8209bc7730f5504a656187aa824f03841ac410b89b21baa083c20d052e4b7a07ac3090c6a34342908ac681df1ce439e872117850356362847f1e9101f604381d500fa0f244ad407d800e021c28b83ad03aa0f1c1dd809f020a2a1c043800700fa020412a93f30be1021e03a81d50e42099412a810701de042c0448127000e03540158b2b04de4d5c07287930f221dfc0aa90d101ea021a085c037020e03bc00380d500562cac08594dd15de300c07b87930aca0552083c78701a903be06a807503aa04dc077802b04ca09bc9ab82990252041a09bc46d000e03540158b2b03aa01d4132826f26ae039414c81270f261e443bf81550d06021c166851327de4c3a094c51d09b5047601b80070239049e0ea80d500ea1c8401b80070f0e04765d2801881ab0a7406a810b03aa01d413282550e42001c3e181150f3a511407b9062822b001c5f840ef800e0a7403a810b04ca09540778bf081ab00dc00380d515d9041e117826504de4d5c7258a23052e0aea06ac78d00ea07549ab826501aa0f2414483d681ab055403a81b5000e045406a8107000e04dc595812103aa189482c876f0dce360482b40d583aa01d406a92ef016e29ac11380d504ca09b414c92ef07ea24c49b2871102aa09bc0da87dd0dce070a08ac1550f5610b408e8007030611b40ea807504ca09b49ab80d50532045411387112a2e4bbc06e866d273202dc8cf823f0666212208ac0070f5611b41e980e516561894043838d1c92075403a8114823b1eac117846d023a4e64725411d82aa10b40ea807504ca09bc9ab81b5000e0a5c13f8bee82371c7c49c411585120aea085c07503aa1c84082c007179d03de42a8bee81df07345f7407d80fa0202075c00701d60eec1e383ad018601d401580bd02f6213c533831d04aa2bb49678bce81d70f24061895a819b507422240bd800e2fca057cfc3082d0296a0b871f0c3d028e00383d280ff001c298407b86aa2f9a03cc7ff03bd015605180a5165500f65cf803188be45ba017c0370dd9007e060835f0d4900667a88019229e01fc895801f005e19dc8658055051a00f48a8803103ba4502018c07f225600f48a8801f0032453c017867700621054408913a806301d400f8019229e00bc33b8031008a01fc895800705fe0c645e28473226a01e489d808f177604a406080f304fa02aa03cc03d22a201fc408912a807b00648a78103005f007c03f912b000e00c400c914f10ca00bc8a880bd25224cfc1238443282644ec37390cb05fe1e0c03c8bcd179221145e5402f8f561c54018801f008a01fc8958315099200bc5dd913a803f1eac4328019229e00c414a800700fe007c01e8f93210201fc895801f22a2220403d9140803f00648a7801f2282040c123809b0461007e03f912b000e420414a801f116223dc348851308fa134c25f85af229901fe0188019229e486c03f846d091a042c00c914f00fe1234018921b2282014c938800710ca02bc8a89291048e0f9c03a852c815f00648a7807f091a)))) (q (q (ReplayFast.packedGroup 6 0x4c4cb403b80ba0064042803b00b7040c953403b800e0174120829500320214248848f08da00ec25a82db0afa043403e80831f16016c0d884c9000a3dd2041c23b0d6e1afc02e8dbf116221f412082950032029426f80b317ee203404140b3a36a37d482840a5a37237d482a40838d2a36fc458887d00ba090414a801909924bec04190451bea46a2041c4b300be2e9203ec05d00321a543af800a807701f47b3400b814a001c02e8295092211b434a80b300163d9c7c584b505b6286426f857d1e423e1ca5280ab021a06c2005c0b3014a001c02e8295010a08ec248848f08da1a540198243116221f400580e30ee600ec6f492fb174a2fbc13585d90d9a42ca01dc57d0b3a12d44728df52305002e02e8295000e00cc12188b111ee029435b823b0d2a002c03e84b50d2215f43cb94a5021a1d94351803b0106015c82082112365020e2be835d1c5e05e4822842315f2023c0bb407d8066001c8d191830d1e015c03e874306fe03948ad808312ce467c19f918a8017017414a80070066090c458887d0d2a4bec05580c72306015c6fa8743207603940038013028204bc0058ba502f601d418f40c7800e12d416d857d0f2e37a409a40b3814a017414a8491091e11b434a8f352146426c02b90c10d1a02cc1e08d6b0d0e137c264857d1f5242f48558de9294a48442e58541019102ce84d800701ca03a47d487ab09be029c85e80ab83ae074c1c140a7a1361a3426f84c9217a42ac00280830b9642dc6158c9511c9029608189c6810b1bb4042809580ba17d2042c05d0b821a5411c837d06d607bc0ac88e70746040c126867904161dc40a18059074607ec36681bb011e07b2041c59d1136485a03ece2f207501a613d808f1de900a6853802880bb07541e38029800e00a404280690fa20eb434a86c5013e28fc02e849100fa12a4a5180f880fb10ac595817b055e256c191807d0f8217742cc8e0113322a3c4a081210b15017604281d50dbe1a543e88a3f005201a403d805d02f60abc9f980bf025101762a2927f0a0a4c7c254822f092a1694418892f26f2148a014c7d100d20dcc0428377000e1a5451f80950d8a2cac014805d0a260eb404f85170eb2045202ec00717de11b41d68125092a005c04f851701f2027402e808310a5017603d800707760de45f7805d014e1d4c05286a2814f2fbc03d87530a2e14bc0c040a5825a24bc400880d03b10176003810b0f9e01743a981b320a902561b98069000e2cac042848d09220de404a916f208e1fc40d994a323a10256003807f01f23c3c46d821e810b1eac1bc8373010a4b9ca3c859907a1021600387d10d2a1ba404286b500f62fbc04a81490a96151c46780a510dd02563e8806906e61a543748bef06ee1ac435a88f302a601ec0ab83050afa0254052c1bf130d02563e988e8810b0de41b083770fa21a5437486b10d6a1acc377837300d201ec04a808524c602940d1939b0f56029c31083e9035220bc0e140a797c201bc4f981d10f260d8a042c7d101090296309867b0a1102563e88505010b1a54377881280d31f4404a802b0d161bc414186950dd21ac435a86ef11e60de41bb837300f6029475980690452157430a88ab11861d042bd4069810a029c4618a4103be01a40988550814f02142be860f252e19ec295409586f20dcc04a87a102a60d843e88695014e06641e740a7812a02961b980ea812b025405381d50d2a1f440558095055a0dcc1b0837700f60eb436280a50a9a525432287d103d5029628980b50a8a0294132834f2769029601583f327361eac5f78517022a029405e40ab812a0754156837302a60de44618a4112ca029c055822711560fd2055ca410a9a08a40e480b2814f150429f8016812b029c05b80951d06005a04ac1d5014e02dc0e7802b055a0de41b083730fa2005ca0e936b1bd247d404a82ae814f075401583bb055a0dcc0a9837906c21f4403d8695019a125406381c7039e24bc05580df0756029c2d2886307e9029e05381cf02a6069404682ae81bf073c0a9845701be54242bb8dc700c9031e52088c7177604240639228819b0ab41b983790d2a123446080cd2946230c52080690262005a058cb9f0df6408a010c5c50162008425b41eb817e01d401584f4800b163c0024195808606520ecc0c70419058e42f87a502c60764106408980da261a03dc1eb002e0754081897b005e02240f5854725da097c1dd837700f6508ca6786d681130754081802f01f20ddc15a8255141625ec0f583c9077614946b0808883d71a6c399885d124607aa0f9c45b05f20ad20f5c28f1c121aa4399885d279106e6055821282334b3411941099d06135c0844103820600bc08c81030dbe07fc0f586e703e600bc19489530d7e1c140dc41eb83fe1a54399881703c31e4c8f392dd07a1077e1c7810883bb0ecc01b8a98837f1c7c05e41b581f613420d6c00717de021c23686810b722f9428f867e821304243d541ab80a6066e3f487ed0f7103ee3a881cc8137182428284b680630d1c0e8402f805e026c018402f92f61ccc1b088170ffe0fa440a802b005e00c42a0800f299e04443e584990bc201eca11803d08d616a4711407b8e66205c40a807986f20f4201ecc7d035500c630b802f805e0dcc399802f06f20d843e886c512f632b401588150f26406403c81b50f3200c41b190308063) (q (ReplayFast.packedGroup 6 0x1141dd83c9007200a41bb807b044e00442898037037600d49cd80ff0f561c7c02d40458052056c2b54029805600a201cc403004e0674061836112e500d61bb807b27362fba014c011000e145c01383ad0a2600dc0ea83c90776016c3d58aed282e17e411089610d56265408a882328d5009e01b809f004e00dc0158733000e00d405a804502b600a401c8227003a004402783af174a2fb45f98be3127217e44dc806b072219941698894809f02d405b802b0e661dc415489b9127101165f7802b296d00e65f7802b03a62fcca1b803700561ccc49c809e806b056c01b802700561ccc003802917de4bbc06880d3072202f404f811b0f5500a693889e4804f001c0158227003a00445f7802901e202dc05a825f02a6145c05e87ab0bf21c7c8a98577038e1cdc013886f2a76019c37c4027805202d405b815301e2097c01580bd17de1eac38f80110a2e17e48a985770e6e02742898037013e0884503895f122e13a401390e5046a3d5400e9131006a071c0ea815b044e0394236854101061cec6ac8cb50d8a433415d84a326560b4c4aa9137020208aa014c02b006e030c1f8840315da2fbc00885130a2e02f43d5822101c21f6c5ed4027804e08f41138011006e00ac04381bb1406100c0ce80c307e60aa407880b712de16246ea811306960704032892105222184104402783aa0ae415d824d010e08f411380370376100c0ce80c305a603c41f984f1073a024200ec02924321a8400e802f0346009c8f38e4924120dcc45d807d17dd009e07281a3003a00bc2458029008a10ec2cc8593007203940d1801d005e122c90c8027005201142a087ab09ca013c80692b1011e207474580c0809f03940d1801d005e122c01480fb008b0ddc0c9403981ca068c00e802f091648642cc80270f56134426690451eea28cc8d44029a4320074245802f0346101472480510b3200440728027000e0f7c28b40279f0e41448ef91e1146646d200fc7a5033d007600e947906e60de445683d0803b19240d184048023150c2a2801f004e007402280290f5601e4059804f005a1924029894d056e3b0415980110502199c338843d089a02b42c694b10071004600880630b6e10fa059c02d00521eac022801f0a8a07143b940798f5600a4022801f0a8a01e401681e5058a0cf203cc5450c9200a400e8404809f15143248029003a150c8aa82b6807b03dc5f840298a8a00f447981a3003e150c5de8303005100f60ea87ab003a00b436e81a3003e49c419e885f00ea00fa014c14b005205ba016c73300532054467401d8a8a00a400f822f0a86007401e88ad008a00b40f240458a8a21ba01ec37300f100e63018684803b007c1bc837307a208bc00f815306ee0de42a288ad009e150c01c8a4f003a057c2bc4039803e07541b9837907760ddc10c85450052009c117854310d6013c1e88645007220040f940398b1e054c497844b0072166ca1886228073171c2e4856f041a22fc09e402d88b61192013c01f045e392a00fc1d50a8a033403a8027003e22749ab86b7052e0b7a013c0cd045e151439980cb102a3ee200fc0cd0a8a03242ef80271d5e00b447986e90d6a007c392803d13b200e201ec0c9004e0ac4022822f24e203342a28eaf005a1ba400f803d0d4a080c47986b50d66150c90882070d160c9c81e403d816a055439b82a8803f03342a280c9004e3abc016854311e648446ea82b1008a177c938822f006e00f400f836b03d900f637486b511e64d5405a87ad007302cc00c402d819a15142a180f10192009c1588039034e217c0228075045e00dc016801f016a517c0d09271035a21ba01cc0750a861e340b1402d819223441584027819a01d4064927108861adc0138011008602dc140803910be1b8c01685490fca274401e840b190d00e606686b70a8a0b7a013c0270d2a0332013c0cd0d6e110c03a80c924e203c411785450a86144c7c9885f004e02d44cb81e91f71009e35b8443006e31f4a1186a50182009c04687e513a24e6c01c8b2a819b03242a285df0572150c8aa81688193150c2a2802906ee0ad48aa80c7a8f205a2059c037114e051400689870e3e275a058d2192325029e3a49192810b001c04240a58d2e36b204bc05d0561021644b8bee80130a2c0044083800e2f9201ccbc317c62fac5f2803917b502063d587511d2d01f61b1825c80b730d457b808117b101061c39114801701740028037030e0a8c02e80050246061c01b8491091e11b402983810506040c071833d06fe0db442486a8800b017401d805d00320214073805d0032021402d807d000a1244247846d0082017400c808500b61244002848f08da0a54071877306ce2064005404180a60a5407187c5241200640c180411656030c47080591749010600c81af10523ea47f68ff51352010203ec0050922123c236805d00321a5436280530506040c37386df24e202140ae837f06da001c07181830ee619bc19e807517de2124005814700561f7c4068ba5041a09ac3cc90b30a8a02c2002c24900ba001400c8695010a4bec0ae823b0056001c0058ba517de09c41a6826b07ea42ca002c05d000a00ee3738052800b1244247846d00ba006404286b700b600ec07382951e6a428c84d90c1000e015c34687ab09be132405390bd215603942a080f101e62be404780051ad6025c919922d0b96) (ReplayFast.packedGroup 6 0x44b3406580020c82031c0010dc1016e0a989ba80a3054c3a2404f80024c12023c00102f501160a989ae8083054c4a74037800242ca016c001017d009e0008a86803b054c34140138002152a008c54d00030104000822700890006028801d0afa004c01681d500ba0a0c008804100f600041bb83730f2a1e4c3c08153018a0fe407f8f0f009e424c1729160803b00b40ea83bb00021694016805d00220104013801d058e00dc99594b5093a011c35081f700460bb201bc02d03aa01741894013803a00dc00987ab0a5e2c32009c01300b6018c654405b80260074297806319a9004e032802d00ba0eb400e800100261eac297852910de126c035844700b62dca009c8570442019401683ad00ce18fc0c2896112be26544c187c10f7e01a4009806b805a0174000907a80d31ed4034882310ae075400e806b0a5e1d3c3fb8d1c80d700b41dd879e80d31e4c028406780ca0144016805d075a007400085fb01de17f42f2849b08b2115c223805b1a3a3464529878f0efa1a0c25880c480cb010422f801c80c70864016405b90ae053a028c02d00ba00446f6805080af1d8424a886e808b0074000804480a300040ed4041800212a4000802d008221bc07c805d0cd5013e0008370805b004c02780110002169400c80070059013e02986e70576014c00088330e8d01162d283db000e085410f40318d2a3e4a017c0010aa1009e00e8001032d0076013801d00f60734000805d29da0ddc00e402780621a3c0178241003a01ec0e6800101ca009c009808711be03ec236821d0402015c8d74027804e0752018c01d00f600048ea402f80ba007600080f9008a0754141801d053a00c40008007002611b4017871b10f206544b4404583aa0a0c00e80010062001c009846d005e1bda00ec053000203e4022829d006200640e680010b4a0c4c0038013010e00bc24b94b5003a05c4825802d06d22232022c0190002011407c85a5000e004c373802c808b1a640008da080630a7490c80010e3500b65f7809d000200dc5d28be3005a0114045808d011e02d40c68b2b042e08bc5f6852f0bf60d1402d91c112be01d408f92a323d23e340de934d06ca00c2022c00107b600dc5f189f517de0b2c028805b0a3214bc5f2850517d900b601b832b062e27d40278045005a074c2bb81c7016e035c45f92b10b8a1d32016c03706560c5c027804517c627d45f78f0f284600b40288bed0a5e016e000871b0539013e2ee80371786104c1958be313ea2fbc01e809d0002022c04680b5031a2cac10b822f17da0d14297895d12be2474951801300ea0a748f48be5003a1e8c067816d02e2111c63481bd093606441f881f117b50116022804324ed011601b832b062e3d6c4fa8045044e00ac2bb81c7016e06dc39988bf0de6522c1a687af0e1602aa022cbe317de00040608047005a145c14e852f0e3500b601b804513ea08bc0008bef002200b42d2850526f206347ad8be50a32464c00e829d02e2014482686cb09be013c2294051872204cc44f404f845e00042d2818d0a0a03f418192b1013619a436c8796808b08bc0008bef002200b42a7827b00d203f4282809b06064ac479786790db22432020c46d002500e6289873300fe00d611b8ad726d900a66b0849310dd004e043800101f2000401b886f000e01d45f7817f0052017400992630106147c3b0871b0856029a009c1d50052017436280010b4a00dc0bf800717de21bc22386b509de085c117851710b214d43218961120e120c21580131d5e009c1d4801913be1c6c1b48041179d004e437800717de000401486b509de08bc28b853503aa017401b817f00ea4554a5a82711cb647a43d8871b0026043a014c86f000200a406381d50626455406b807524523c3c23d402980020f6c2d2800717de0754437802b0f561ccc33080bd06261c7c8aa82fa804f025c15a401d80023dea008c00101f10016236806d03c900060ea8007007200044bd8005004e00dc00885710052144c5f7803d008a1c9c4b08aed17e22f844ca86cf0f7a2f3c18b801d1e660f143c981f9040a116c479883700f90076289800117de009c01b80110ae2001401c804515da2fc45f0872712c2265401e86cf0f7a2f3c18b803512f6007416a948b11e60202022c0110a2d00060148787000e009c01b80110ae201145f68bef000a2f840e5895d123a00a465693571786104c5d285a3006a00f45958513013e2fc45ed8191009e0c2c000927d02da02bc5f4404f803a144c7a290f508e643f43d184f71022440a022c037002200145f7803d0a26027c28b886f2a1625844ca948d17e100d65f7801117c22fb45e1873d00ee0452002c035006e001201cc787005100d601a83770052150400e878706d626344be811c806b007404382f28053009c00e80110a2600dc2b880070a2e02f45f78087165646142fe895d123a00a42a080830f561c7c30286c502d2111c3d1402990de00a404e800717de02f400e87330f561c7c19e80890ee500a63d58087005221bc28980110a2e02f40138007165646144af89170bfa2fbc38f84eb0e6600d439e8bc2806b004428b8513017a009c0038b2b230a258c4c48f5f17de03543ab4029817a009c0038b2b0022145c289918512c626244ae891d1ebe021c5f7801d0a82020c3d5873b0e3e1d5c36294af0f45009e043802b004e))) (q (ReplayFast.packedGroup 6 0x14e4016814d0a2e05cc08f80090556004438d40018002003c0038bef15da000c1c08f4900420972000c019000e01443c68be100020a1c009840d03c900460088546803b020c023401b8036011a00bc3ef008d00564578046802703740234011a7e6011a001c00329b100369f180468017036402340099e6a000e0ea802b001a006412082bb056200240068241057600a415886b700060b7c3e687c700b612cc01287aa8007000c08180308007003412080170022007400182b10062005401d848f0016004c002827a8027010c047807126a1002e018801d00060044313848f006a004a001c01d0006261c018886f0016015a008c003001a0a0c1208007057600a4008800d04820aec01482b10046000e00b8003008601ac027820b00f9000e120800d05620aec3d5801d000613542719005001621bc00a82f6801300ec00240038f56001c5f7871f001a090415d8017000600ec3728009001a090415d803b05620016023826b0099000e0028002802f003400b82630101008e236845d002a261a00bc00d002e0204010c1710031005e0068033050609041588007048622a49138021002e008c01b802f0062002c43740318482003415d402f88da27cc0178031048a078a01bc0330506090400682b1000e090c458887d20a600c40a880371cbe21bc2479036806311b44f98015802a396c4be8241027e00c2017c46d13e6455412284ed1f2a197c82240238052414a010c68f00660a0c0038243116223dc010802309aa411a011c47d208d008681d801d801a090401482ba802f00341208f76801b0de4006807b000e1eac1418017089222a445e802307760f2400a824100ba0dcc15a845d02d2076c02482e50afa1a8c3b4812d004200e46f4888900c245ec00e87eb061e00bc0e785770b561f5a017c42310da188a010c07b067a1dcc27b8020802f003403d8023234500360038bef0f561c7c00b800d0179000e017800d000500d627b833c8047090401482b504aa001c1dd83c9075a00f40408115259e041200ed117221e35548e5401583aa0054014803e802b075402086c5067600541e483bb000e00f408280811c56045200ac041008e0d9c12082b104de09ac1b6876b0d2a040c0c3801d0046374ca4f8117002a09040038ba50f0e059c3e687c70f1a16ec09f8bf317c201dc03789870fea00d2016c02d010101060ea803f84825312011c353003a008c16687e3275900de60c8f66800b0014017c02f0146029a000c02f00020212014c02909220754246800717de00dca0a80810856009c5f2852701621c6c156806301b2019470040298c9202540148e5b22aa1a5c2f480a50a1a04fc02592550ed6164c020877501160ed2014c1a3014a143435b85cd030e011403a803f0a1200a438d86970bd209ac0bf404580ea029435b803f057e17342868007008a1c6c04040358bfe2f9a016c073004d00ae000800d0e65004686088ed234500363d5802d001a00ac01c805d002201ec9aa8007006a01540134035836a403a016c02b0f261e44016843d00ce014a016c00d0056004440a93550f5600b419e400da6aa00b401a8137001a1e440f0400d801a00d642e864f03fa25ec03e400d86e64c5400c80350f264d543c3800d06ce193201ac79310ba4d5401a93110f0e0064006c02d03ba15a4453800d174a01fc30083fa80cf39240b0403583aa09ac023402b8f56001c5f793550056174401a8127008d00d601a802d1cd2003c3c380cb10de0ce43678114805724a42e8802b26aa00b44c987aa80a3001c5d289cd008d00ae015860b0022203432981fd1bee01f2008c05100ce004427d841500f900ae0158b9480cf182c6fb807880a32034400812b00a2267c3c890d10f26021c01580670c1601e6049807c80cf0f84008405189f22abc3058010809b001c0368ba4808b2fbc5d88ba0800b01143d580050176094c03d833c800b21bc116800512ea45f40c5876108f61ad4479875b00f10016022817d0da6019c43787ab04a6014403d822d000a01343b940058c82001403a8474809b0014479804c80a308b4417870d29e64c44026c75b098a14043ae404584a604ec8c0822d259a0114320931510de1a2c0f28305046501161168139008a1b4c09d9181009a217c4ba808d0f0e188c009805101b501361c08031045a062415d804c81234bb4023408d82321ad435e87d481070f0c3ec4035806a0002040c06d013d006e00d817480f306e40c740778cd2020a01fc7cd007d016602c81d480db07541e381e702460754023807500fa0c74155826d030e01e4036809900ed01e60ea807d008e01d418e826f052e07540238075063a0aac018407783aa01f40c3816b0506003c03b8161067a024203bc0071c02009a014c077011a21ba007c23700031ccc015802d02ca1ccc01580290002279c007802d0f5607fc43d40298e6600ac01480a3005e032c01687ab000e21bc8028bef21b20202014c07b03aa01e415c802f02221e9472d80290d3a1e144bc407980f20752048c46d01da123c0714039805600b2000c0010071023600085148117054c0cd408982a606aa043c1530d7d005e00080168107054c05c4081800202a201fc153007d000e000800280ff0004050407d80021aa203cc15307d501de00080f480db054c1b7406b80020eda02cc00100b101a6000841880cf) (q (ReplayFast.packedGroup 2 0x1c0018bee8003000400c8075009a001402c85c1001a006c105800b0746255402f400180ea00740828001007621bc36e878b000e009c004877b10be003c3d2878d00d2041c0448017003d003e0038bef00262fa47bf8be50122434400a4009800e2fbc000803b10de01d400e80270f0e04140408bf310a2) (ReplayFast.packedGroup 0 0xea806d00020174000837700f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36102 : (runProg 6 (evenMask 217) (s36102,get4 s36102 0) p36102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u122 Z3209 122),Z7013,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4282 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5379 u86 86) u120 120),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2366,Z6212,Z2366,Z2366⟩⟩,⟨⟨(R u1 Z200 1),Z3372,(R (R Z7233 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z969,(R Z4768 u86 86),Z969,Z969⟩,⟨Z1837,(R (R Z5656 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2538 113),Z6504,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z406,Z3647,Z7462,Z406⟩,⟨Z1095,(R (R Z5002 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2015,(R Z5783 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2727 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z612 u68 68),Z3817,Z7734,(R Z612 u68 68)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2143,(R Z6006 u68 68),Z2143,Z2143⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6867 u68 68),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3235 63),Z7051,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4482,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),Z6300,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z261,Z3460,Z7258,Z261⟩,⟨(R u24 Z987 24),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1873,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1873,Z1873⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6550 u44 44) u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z472,Z3683,(R (R Z7638 u44 44) u108 108),Z472⟩,⟨(R u24 Z1183 24),Z5053,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2037,(R (R Z5808 u102 102) u120 120),Z2037,Z2037⟩,⟨Z2768,(R (R (R Z6726 u44 44) u68 68) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z656 79),Z3874,(R (R Z7760 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1387,(R (R Z5261 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),Z6907,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),(R (R Z7140 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z864,(R (R (R Z4544 u32 32) u96 96) u120 120),Z864,Z864⟩,⟨(R Z1761 u102 102),(R (R (R Z5455 u32 32) u96 96) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2478,Z6336,Z2478,Z2478⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3521,(R (R Z7285 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1037,(R Z4869 u102 102),Z1037,Z1037⟩,⟨Z1926,(R (R Z5738 u32 32) u96 96),Z1926,Z1926⟩,⟨(R u113 Z2636 113),Z6588,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3713,(R (R Z7668 u44 44) u108 108),(R u90 Z504 90)⟩,⟨Z1254,(R (R Z5138 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2063,Z5853,Z2063,Z2063⟩,⟨(R u127 Z2846 127),(R Z6783 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z702,(R Z4014 u102 102),Z7799,Z702⟩,⟨Z1428,(R Z5315 u86 86),Z1428,Z1428⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨(R (R Z3095 u44 44) u58 58),Z6942,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3316 u96 96) u120 120),Z7185,(R u65 Z127 65)⟩,⟨Z937,(R Z4638 u120 120),Z937,Z937⟩,⟨Z1808,(R (R Z5601 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z6444,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3585,Z7423,(R u79 Z346 79)⟩,⟨(R u24 Z1079 24),Z4916,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1942,(R Z5757 u102 102),Z1942,Z1942⟩,⟨Z2687,(R (R Z6635 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z555 79),Z3760,Z7695,(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5160 u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2109,(R Z5958 u68 68),Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R Z6837 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z722,Z4166,(R (R Z7844 u44 44) u108 108),Z722⟩,⟨Z1482,(R (R (R Z5363 u32 32) u86 86) u96 96),Z1482,Z1482⟩,⟨Z2350,Z6155,Z2350,Z2350⟩,⟨(R u127 Z3151 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3213,Z7020,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R Z4302 u86 86) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u90 Z1545 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,Z6218,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z221 65),Z3412,Z7239,(R u65 Z221 65)⟩,⟨Z973,(R Z4789 u86 86),Z973,Z973⟩,⟨(R Z1844 u44 44),(R (R Z5662 u32 32) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2544 49),Z6519,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3656,Z7471,(R u1 Z426 1)⟩,⟨(R u24 Z1130 24),(R (R Z5006 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2024,(R Z5791 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2738 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3829,Z7741,(R (R Z616 u68 68) u108 108)⟩,⟨Z1345,(R Z5201 u86 86),Z1345,Z1345⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R (R Z6012 u44 44) u68 68) u108 108),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 Z3005 122),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3242 63),Z7079,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5409 u86 86) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6311,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z267,Z3488,Z7266,Z267⟩,⟨Z998,(R (R Z4854 u32 32) u96 96),Z998,Z998⟩,⟨Z1893,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1893,Z1893⟩,⟨(R u49 Z2596 49),Z6556,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3689,Z7646,(R Z484 u26 26)⟩,⟨(R u24 Z1192 24),Z5066,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2041,(R Z5813 u102 102),Z2041,Z2041⟩,⟨Z2776,(R Z6745 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z660 79),Z3879,(R (R Z7771 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1392,(R (R (R Z5265 u32 32) u96 96) u120 120),Z1392,Z1392⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3261 127),Z7154,(R u65 Z69 65)⟩,⟨(R Z888 u26 26),(R Z4554 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1770,(R (R Z5460 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2496,Z6408,Z2496,Z2496⟩⟩,⟨⟨(R u15 Z314 15),Z3536,Z7305,(R u15 Z314 15)⟩,⟨Z1048,Z4879,Z1048,Z1048⟩,⟨Z1930,(R (R Z5743 u32 32) u96 96),Z1930,Z1930⟩,⟨Z2655,Z6604,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z513 15),Z3721,(R (R Z7673 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R Z1260 u26 26),(R (R Z5144 u32 32) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2078 u102 102),(R Z5860 u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6790 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z708,Z4034,(R (R Z7809 u44 44) u108 108),Z708⟩,⟨(R u90 Z1435 90),(R Z5323 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2328,Z6132,Z2328,Z2328⟩,⟨(R u122 Z3101 122),Z6971,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3320,Z7192,(R Z139 u68 68)⟩,⟨Z941,(R Z4682 u120 120),Z941,Z941⟩,⟨Z1815,(R (R Z5606 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2526 113),Z6462,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3603,Z7436,(R u24 Z365 24)⟩,⟨Z1083,(R (R Z4926 u32 32) u96 96),Z1083,Z1083⟩,⟨Z1948,Z5763,Z1948,Z1948⟩,⟨(R Z2694 u120 120),(R (R Z6654 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z565,Z3764,(R (R Z7707 u44 44) u108 108),Z565⟩,⟨(R u90 Z1322 90),Z5173,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2115,(R Z5963 u68 68),Z2115,Z2115⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6845 u68 68),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4212 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1495,(R (R (R Z5367 u32 32) u86 86) u96 96),Z1495,Z1495⟩,⟨Z2354,Z6174,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6993,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3218,Z7032,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4354,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5388 u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6223,Z2384,Z2384⟩⟩,⟨⟨(R u65 Z232 65),Z3432,Z7245,(R u65 Z232 65)⟩,⟨Z978,(R Z4795 u86 86),Z978,Z978⟩,⟨Z1856,(R (R Z5711 u32 32) u96 96),Z1856,Z1856⟩,⟨(R u49 Z2551 49),Z6534,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3666,Z7486,(R u65 Z441 65)⟩,⟨Z1168,(R (R Z5011 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2029,(R Z5797 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6702,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3858,Z7746,(R u15 Z621 15)⟩,⟨Z1366,(R Z5207 u86 86),Z1366,Z1366⟩,⟨Z2169,(R Z6019 u68 68),Z2169,Z2169⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6881 u68 68),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),(R (R Z7123 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4528 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1733,(R (R Z5415 u86 86) u120 120),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6320,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z272,Z3495,(R (R Z7273 u44 44) u108 108),Z272⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4858 u32 32) u96 96),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1911,(R (R Z5727 u32 32) u96 96),Z1911,Z1911⟩,⟨(R u113 Z2621 113),Z6563,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z492,Z3697,Z7650,Z492⟩,⟨(R u24 Z1201 24),(R (R Z5091 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2045,Z5824,Z2045,Z2045⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6753 u68 68),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z689,Z3883,Z7780,Z689⟩,⟨Z1403,(R Z5278 u102 102),Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R (R Z6082 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6928,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3266 63),(R (R Z7163 u44 44) u108 108),Z88⟩,⟨(R u90 Z910 90),(R Z4594 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1787,(R Z5470 u120 120),Z1787,Z1787⟩,⟨Z2504,Z6418,Z2504,Z2504⟩⟩,⟨⟨(R u79 Z328 79),Z3555,Z7349,(R u79 Z328 79)⟩,⟨Z1069,Z4890,Z1069,Z1069⟩,⟨Z1934,(R (R Z5748 u32 32) u96 96),Z1934,Z1934⟩,⟨Z2665,(R (R Z6611 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z525 15),Z3735,(R (R Z7680 u44 44) u108 108),(R u15 Z525 15)⟩,⟨(R u90 Z1267 90),(R Z5148 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5866 u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u24 Z2872 24),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z714,(R (R Z4078 u32 32) u96 96),(R (R Z7823 u44 44) u108 108),Z714⟩,⟨Z1447,(R Z5342 u86 86),Z1447,Z1447⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨(R u122 Z3112 122),Z6975,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩⟩,⟨⟨⟨Z158,Z3326,(R (R Z7197 u44 44) u108 108),Z158⟩,⟨Z951,(R Z4735 u86 86),Z951,Z951⟩,⟨Z1821,(R Z5620 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2530 113),Z6478,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z383,Z3633,Z7442,Z383⟩,⟨(R u24 Z1087 24),(R Z4944 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1998,Z5770,Z1998,Z1998⟩,⟨(R Z2698 u120 120),Z6660,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z579,Z3773,Z7714,Z579⟩,⟨(R u90 Z1326 90),Z5179,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2125,(R Z5986 u68 68),Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R Z6853 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4264 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1500,(R (R (R Z5371 u32 32) u86 86) u96 96),Z1500,Z1500⟩,⟨Z2358,Z6194,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3222 122),Z7047,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4438,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,Z6255,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z239 65),Z3452,Z7251,(R u65 Z239 65)⟩,⟨(R u24 Z983 24),(R (R Z4802 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5715 u32 32) u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2571 113),Z6543,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3675,Z7633,(R u65 Z450 65)⟩,⟨(R Z1177 u88 88),(R Z5024 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2033,(R Z5802 u102 102),Z2033,Z2033⟩,⟨Z2756,(R Z6719 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z645 79),Z3863,Z7752,(R u79 Z645 79)⟩,⟨Z1375,(R (R Z5247 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u122 Z2179 122),Z6042,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z7130,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4540 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1737,(R Z5434 u102 102),Z1737,Z1737⟩,⟨Z2454,(R (R Z6331 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R Z294 u86 86),Z3501,Z7279,(R Z294 u86 86)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4863,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1920 u102 102),(R (R Z5734 u32 32) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3704,Z7660,(R u90 Z499 90)⟩,⟨(R (R u24 Z1207 24) u32 32),(R Z5118 u102 102),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2049,(R Z5835 u120 120),Z2049,Z2049⟩,⟨Z2806,(R Z6762 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z694,(R (R Z4005 u32 32) u96 96),(R (R Z7789 u44 44) u108 108),Z694⟩,⟨(R (R Z1416 u26 26) u32 32),Z5303,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2241,Z6095,Z2241,Z2241⟩,⟨Z3089,Z6935,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3272 63),Z7168,(R u1 Z100 1)⟩,⟨Z923,(R (R Z4610 u102 102) u120 120),Z923,Z923⟩,⟨Z1797,Z5591,Z1797,Z1797⟩,⟨(R u49 Z2511 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3572,Z7368,(R u79 Z340 79)⟩,⟨(R Z1074 u86 86),Z4896,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1938,(R (R Z5752 u32 32) u96 96),Z1938,Z1938⟩,⟨Z2671,Z6619,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z544 79),Z3746,Z7690,(R u79 Z544 79)⟩,⟨Z1280,Z5153,Z1280,Z1280⟩,⟨Z2096,(R (R Z5934 u44 44) u108 108),Z2096,Z2096⟩,⟨Z2912,(R Z6831 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z718,(R (R Z4148 u32 32) u96 96),Z7830,Z718⟩,⟨Z1470,(R Z5351 u86 86),Z1470,Z1470⟩,⟨Z2345,(R (R Z6150 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6980,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z164,Z3353,Z7228,Z164⟩,⟨Z964,(R (R Z4757 u32 32) u96 96),Z964,Z964⟩,⟨Z1828,(R Z5650 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2534 113),Z6494,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3641,Z7451,(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1091 24),(R (R Z4955 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2006,Z5779,Z2006,Z2006⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3799,(R (R Z7724 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5188,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2134,(R Z5994 u68 68),Z2134,Z2134⟩,⟨(R u122 Z2994 122),(R Z6861 u68 68),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R Z5375 u86 86),Z1520,Z1520⟩,⟨Z2362,Z6202,Z2362,Z2362⟩,⟨(R Z3200 u58 58),Z7009,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u122 Z3210 122),Z7014,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4284 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1532 90),(R Z5380 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2367,(R (R Z6214 u44 44) u108 108),Z2367,Z2367⟩⟩,⟨⟨(R u1 Z201 1),Z3376,Z7235,(R u1 Z201 1)⟩,⟨Z970,(R (R Z4773 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1839 u44 44),(R (R Z5659 u32 32) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2540 113),Z6512,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3649,(R (R Z7463 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1096,(R (R (R Z5003 u32 32) u96 96) u102 102),Z1096,Z1096⟩,⟨Z2016,(R Z5786 u120 120),Z2016,Z2016⟩,⟨(R u113 Z2731 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3823,(R (R Z7736 u44 44) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u90 Z1335 90),(R Z5198 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2145,(R Z6007 u68 68),Z2145,Z2145⟩,⟨(R u122 Z3002 122),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3237 63),Z7064,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4490,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),Z6302,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z262,Z3462,(R (R Z7260 u44 44) u108 108),Z262⟩,⟨(R u24 Z988 24),(R (R Z4851 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1875,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1875,Z1875⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z6551 u44 44) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z474,Z3684,Z7641,Z474⟩,⟨(R u24 Z1185 24),(R Z5057 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2038,(R Z5809 u102 102),Z2038,Z2038⟩,⟨Z2769,(R Z6728 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z657 79),Z3875,(R (R Z7761 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1388,(R (R Z5262 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6908,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3258 127),Z7145,(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R (R Z4546 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1762,(R (R Z5456 u32 32) u96 96),Z1762,Z1762⟩,⟨(R Z2479 u44 44),Z6338,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3522,Z7288,(R (R Z299 u86 86) u102 102)⟩,⟨Z1044,(R Z4871 u102 102),Z1044,Z1044⟩,⟨Z1927,(R (R Z5739 u32 32) u96 96),Z1927,Z1927⟩,⟨Z2645,Z6591,Z2645,Z2645⟩⟩,⟨⟨(R u90 Z505 90),Z3716,Z7669,(R u90 Z505 90)⟩,⟨(R Z1256 u26 26),(R (R (R Z5139 u32 32) u96 96) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2065,Z5855,Z2065,Z2065⟩,⟨(R u127 Z2847 127),(R Z6786 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z704,Z4018,Z7800,Z704⟩,⟨Z1429,(R (R (R Z5316 u32 32) u86 86) u96 96),Z1429,Z1429⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨(R Z3096 u44 44),Z6943,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,Z7186,(R u65 Z128 65)⟩,⟨Z938,Z4658,Z938,Z938⟩,⟨Z1812,(R (R Z5603 u32 32) u96 96),Z1812,Z1812⟩,⟨(R u49 Z2522 49),Z6454,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z349,Z3589,(R (R Z7429 u44 44) u108 108),Z349⟩,⟨(R u24 Z1080 24),Z4917,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1943,(R (R Z5758 u102 102) u120 120),Z1943,Z1943⟩,⟨Z2688,(R (R Z6636 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z556 79),Z3761,(R (R Z7700 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1319 90),(R Z5161 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2110,(R Z5959 u68 68),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z6839 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z723,Z4174,(R (R Z7846 u44 44) u108 108),Z723⟩,⟨Z1490,(R (R (R (R Z5364 u32 32) u86 86) u96 96) u102 102),Z1490,Z1490⟩,⟨Z2351,Z6158,Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6988,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u122 Z3214 122),(R (R Z7027 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4303 u86 86) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5385 u86 86) u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2377,Z6219,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z225 65),Z3417,Z7240,(R u65 Z225 65)⟩,⟨(R u24 Z975 24),(R (R Z4790 u86 86) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1845,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1845,Z1845⟩,⟨(R u49 Z2545 49),Z6520,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3661,Z7472,(R u65 Z434 65)⟩,⟨(R u24 Z1132 24),(R (R Z5008 u32 32) u96 96),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2025,(R Z5792 u102 102),Z2025,Z2025⟩,⟨(R u113 Z2739 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3830,(R (R Z7743 u44 44) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1349,(R Z5202 u86 86),Z1349,Z1349⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6014 u68 68),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R (R Z6876 u44 44) u68 68) u108 108),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3244 63),Z7080,(R u65 Z34 65)⟩,⟨(R u79 Z789 79),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,(R Z5411 u86 86),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6312,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z268,Z3489,(R (R Z7267 u44 44) u108 108),Z268⟩,⟨Z1000,(R (R Z4855 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1894,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1894,Z1894⟩,⟨(R u49 Z2597 49),Z6558,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3690,(R (R Z7647 u44 44) u108 108),(R Z485 u26 26)⟩,⟨(R u24 Z1194 24),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2042,(R (R Z5814 u102 102) u120 120),Z2042,Z2042⟩,⟨Z2778,(R Z6746 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z669,Z3880,Z7774,Z669⟩,⟨Z1393,(R (R Z5266 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2230,Z6076,Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6914,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3263 127),Z7155,(R u65 Z70 65)⟩,⟨(R Z889 u26 26),Z4570,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1782,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1782,Z1782⟩,⟨(R Z2501 u108 108),Z6410,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),Z3545,(R (R Z7338 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1063,(R Z4880 u120 120),Z1063,Z1063⟩,⟨Z1931,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1931,Z1931⟩,⟨Z2658,Z6607,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z517 15),Z3722,Z7674,(R u15 Z517 15)⟩,⟨(R u90 Z1262 90),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5861 u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2855 u120 120),(R Z6791 u68 68),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z710,(R Z4038 u120 120),(R (R Z7810 u44 44) u108 108),Z710⟩,⟨(R u90 Z1436 90),(R (R Z5324 u86 86) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2329,Z6134,Z2329,Z2329⟩,⟨Z3106,Z6972,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z146,Z3322,Z7193,Z146⟩,⟨Z948,Z4694,Z948,Z948⟩,⟨Z1817,(R (R Z5607 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2527 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z366,Z3613,Z7437,Z366⟩,⟨Z1084,(R Z4934 u120 120),Z1084,Z1084⟩,⟨Z1950,Z5764,Z1950,Z1950⟩,⟨(R Z2695 u120 120),(R (R Z6655 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z568,Z3765,Z7708,Z568⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5174,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2116,(R Z5970 u68 68),Z2116,Z2116⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6846 u68 68),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4218 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1496,(R (R (R Z5368 u32 32) u86 86) u96 96),Z1496,Z1496⟩,⟨Z2355,Z6182,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6994,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3219,Z7034,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4426 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5389 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z6226,Z2386,Z2386⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z7246,(R u65 Z233 65)⟩,⟨Z980,(R (R Z4796 u86 86) u120 120),Z980,Z980⟩,⟨(R Z1865 u108 108),(R (R Z5712 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2568 113),Z6535,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3670,Z7579,(R u65 Z446 65)⟩,⟨Z1171,(R Z5012 u102 102),Z1171,Z1171⟩,⟨Z2030,(R Z5798 u102 102),Z2030,Z2030⟩,⟨Z2750,Z6703,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z622 15),Z3859,(R (R Z7749 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1367,(R (R Z5211 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u122 Z2170 122),Z6030,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6886,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z7125,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4532 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1734,(R (R Z5416 u86 86) u120 120),Z1734,Z1734⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6327,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z273,Z3496,Z7275,Z273⟩,⟨(R Z1018 u88 88),(R Z4859 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1912,(R (R Z5728 u32 32) u96 96),Z1912,Z1912⟩,⟨(R u113 Z2622 113),Z6564,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3699,Z7653,(R u90 Z495 90)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5093 u102 102),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2046,Z5828,Z2046,Z2046⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6757 u68 68),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z690,Z3884,(R (R Z7782 u44 44) u108 108),Z690⟩,⟨Z1404,(R (R Z5282 u102 102) u120 120),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R (R Z6083 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6929,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3267 63),(R (R Z7164 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z913 u86 86),(R Z4598 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R Z2505 u108 108),Z6426,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),Z3557,Z7351,(R u79 Z331 79)⟩,⟨(R Z1070 u86 86),Z4893,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,(R (R Z5749 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2666,(R (R Z6612 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u15 Z531 15),Z3739,Z7683,(R u15 Z531 15)⟩,⟨(R u90 Z1268 90),Z5149,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2083,(R Z5870 u120 120),Z2083,Z2083⟩,⟨(R u24 Z2875 24),(R Z6826 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z715,(R (R Z4080 u32 32) u96 96),(R (R Z7824 u44 44) u108 108),Z715⟩,⟨Z1452,(R Z5345 u86 86),Z1452,Z1452⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,⟨Z3115,(R (R Z6977 u44 44) u108 108),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z159,Z3327,Z7199,Z159⟩,⟨Z952,(R (R Z4740 u32 32) u96 96),Z952,Z952⟩,⟨Z1822,(R Z5623 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2531 113),Z6482,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z394,Z3635,Z7446,Z394⟩,⟨(R u24 Z1088 24),(R Z4945 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2001,(R Z5771 u120 120),Z2001,Z2001⟩,⟨(R Z2699 u120 120),Z6662,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z587 u44 44),Z3774,Z7715,(R Z587 u44 44)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5180 u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2130,(R Z5990 u68 68),Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z6854 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1508,(R (R (R Z5372 u32 32) u86 86) u96 96),Z1508,Z1508⟩,⟨Z2359,Z6195,Z2359,Z2359⟩,⟨Z3177,Z6999,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3223,(R (R Z7048 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4442,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5399 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),(R (R Z6274 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z244,Z3455,(R (R Z7252 u44 44) u108 108),Z244⟩,⟨Z984,(R (R Z4827 u32 32) u96 96),Z984,Z984⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5716 u32 32) u96 96),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6544,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z3677,Z7634,(R u65 Z452 65)⟩,⟨(R Z1179 u88 88),Z5032,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2034,(R Z5803 u102 102),Z2034,Z2034⟩,⟨Z2763,(R Z6720 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z646 79),Z3866,Z7755,(R u79 Z646 79)⟩,⟨Z1376,(R (R Z5258 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R u63 Z3024 63),Z6902,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),(R (R Z7132 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R Z2475 u44 44),(R (R Z6332 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3505,Z7281,(R Z295 u102 102)⟩,⟨(R (R Z1022 u68 68) u88 88),Z4864,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z1922 u102 102),(R (R (R Z5735 u32 32) u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3706,(R (R Z7662 u44 44) u108 108),(R u90 Z501 90)⟩,⟨Z1235,Z5123,Z1235,Z1235⟩,⟨Z2050,(R Z5840 u120 120),Z2050,Z2050⟩,⟨(R u63 Z2814 63),(R (R (R Z6774 u44 44) u68 68) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z695,(R (R Z4006 u32 32) u96 96),Z7792,Z695⟩,⟨(R u90 Z1422 90),(R Z5304 u120 120),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨(R (R Z3092 u44 44) u58 58),Z6937,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3291 127),Z7170,(R u1 Z102 1)⟩,⟨Z934,Z4622,Z934,Z934⟩,⟨Z1798,(R (R Z5598 u32 32) u96 96),Z1798,Z1798⟩,⟨(R u49 Z2513 49),Z6434,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3575,Z7371,(R u79 Z341 79)⟩,⟨Z1075,(R Z4898 u120 120),Z1075,Z1075⟩,⟨Z1939,(R Z5753 u102 102),Z1939,Z1939⟩,⟨Z2681,Z6623,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z545 79),Z3756,(R (R Z7692 u44 44) u108 108),(R u79 Z545 79)⟩,⟨Z1287,(R Z5157 u102 102),Z1287,Z1287⟩,⟨Z2105,(R (R Z5935 u44 44) u108 108),Z2105,Z2105⟩,⟨(R u49 Z2926 49),(R Z6832 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z719,(R Z4154 u102 102),(R (R Z7834 u44 44) u108 108),Z719⟩,⟨Z1471,(R (R (R Z5352 u32 32) u86 86) u96 96),Z1471,Z1471⟩,⟨Z2347,(R (R Z6151 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6982,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z165,Z3355,Z7229,Z165⟩,⟨Z965,Z4762,Z965,Z965⟩,⟨Z1830,(R (R Z5653 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2535 113),Z6496,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3642,Z7454,(R Z403 u88 88)⟩,⟨(R u24 Z1092 24),(R (R Z4980 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2007,(R Z5780 u120 120),Z2007,Z2007⟩,⟨(R u49 Z2717 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3800,(R (R Z7725 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R u90 Z1331 90),(R Z5190 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2135,(R Z5995 u68 68),Z2135,Z2135⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4276 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5376 u86 86),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2363,Z6203,Z2363,Z2363⟩,⟨Z3201,Z7010,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R (R Z7017 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4292 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1533 90),(R Z5381 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2368,(R (R Z6215 u44 44) u108 108),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z211 1),Z3378,Z7236,(R u1 Z211 1)⟩,⟨(R u24 Z971 24),(R Z4781 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1840 u44 44),(R (R (R Z5660 u32 32) u96 96) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2541,(R (R Z6514 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z415 1),Z3651,Z7465,(R u1 Z415 1)⟩,⟨Z1101,(R (R Z5004 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2019,(R Z5787 u120 120),Z2019,Z2019⟩,⟨(R u113 Z2732 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3826,Z7738,(R Z614 u108 108)⟩,⟨Z1341,(R (R Z5199 u86 86) u102 102),Z1341,Z1341⟩,⟨Z2154,(R (R (R Z6010 u44 44) u68 68) u108 108),Z2154,Z2154⟩,⟨(R u122 Z3003 122),(R Z6870 u68 68),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3239 63),Z7071,(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R (R Z4514 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5405 u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),Z6306,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z263,Z3465,Z7262,Z263⟩,⟨(R u24 Z989 24),(R (R Z4852 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1886,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2577 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3686,Z7644,(R Z480 u26 26)⟩,⟨(R u24 Z1186 24),(R (R Z5062 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2039,(R Z5810 u102 102),Z2039,Z2039⟩,⟨Z2773,(R Z6729 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z658 79),Z3877,Z7764,(R u79 Z658 79)⟩,⟨Z1389,(R (R Z5263 u32 32) u96 96),Z1389,Z1389⟩,⟨(R Z2212 u44 44),Z6066,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6909,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3259 127),(R (R Z7147 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z886 u26 26),(R (R Z4548 u32 32) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1763 u102 102),(R (R Z5457 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2494,Z6402,Z2494,Z2494⟩⟩,⟨⟨Z300,Z3528,Z7290,Z300⟩,⟨Z1045,(R Z4872 u102 102),Z1045,Z1045⟩,⟨Z1928,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1928,Z1928⟩,⟨Z2647,Z6593,Z2647,Z2647⟩⟩,⟨⟨Z507,Z3718,Z7670,Z507⟩,⟨(R Z1257 u26 26),(R (R Z5140 u32 32) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2074,(R Z5857 u120 120),Z2074,Z2074⟩,⟨(R u127 Z2849 127),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z705,Z4022,Z7801,Z705⟩,⟨Z1430,(R Z5317 u86 86),Z1430,Z1430⟩,⟨Z2326,Z6126,Z2326,Z2326⟩,⟨(R (R Z3097 u44 44) u58 58),Z6944,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,Z7190,(R u65 Z129 65)⟩,⟨Z939,Z4678,Z939,Z939⟩,⟨Z1813,(R (R Z5604 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3595,Z7432,Z353⟩,⟨Z1081,Z4920,Z1081,Z1081⟩,⟨Z1944,(R Z5759 u102 102),Z1944,Z1944⟩,⟨Z2689,Z6647,Z2689,Z2689⟩⟩,⟨⟨(R u79 Z557 79),Z3762,Z7703,(R u79 Z557 79)⟩,⟨(R u90 Z1320 90),(R Z5164 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2112,(R Z5960 u68 68),Z2112,Z2112⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6841 u68 68),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4190 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1493,(R (R (R Z5365 u32 32) u86 86) u96 96),Z1493,Z1493⟩,⟨Z2352,Z6162,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z6989,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u122 Z3215 122),(R (R Z7028 u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u79 Z752 79),(R (R Z4326 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1553,(R (R Z5386 u86 86) u102 102),Z1553,Z1553⟩,⟨Z2378,Z6220,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z226 65),Z3418,Z7241,(R u65 Z226 65)⟩,⟨(R u24 Z976 24),(R Z4791 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1847,(R (R Z5709 u32 32) u96 96),Z1847,Z1847⟩,⟨(R u49 Z2547 49),Z6522,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3663,(R (R Z7480 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1155,(R (R (R Z5009 u32 32) u96 96) u120 120),Z1155,Z1155⟩,⟨Z2027,(R (R Z5793 u102 102) u120 120),Z2027,Z2027⟩,⟨(R u113 Z2743 113),Z6695,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z618,Z3831,Z7744,Z618⟩,⟨Z1363,(R Z5204 u86 86),Z1363,Z1363⟩,⟨Z2167,(R Z6015 u68 68),Z2167,Z2167⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6878 u68 68),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),(R (R Z7113 u44 44) u108 108),Z35⟩,⟨(R u79 Z791 79),(R (R Z4522 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1723,(R (R Z5412 u86 86) u120 120),Z1723,Z1723⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6314,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z270,Z3491,Z7268,Z270⟩,⟨Z1005,(R (R (R Z4856 u32 32) u96 96) u120 120),Z1005,Z1005⟩,⟨Z1896,(R (R Z5725 u32 32) u96 96),Z1896,Z1896⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3691,Z7648,(R u90 Z488 90)⟩,⟨(R u24 Z1195 24),(R Z5084 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2043,Z5819,Z2043,Z2043⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6749 u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z671,Z3881,(R (R Z7777 u44 44) u108 108),Z671⟩,⟨Z1394,(R (R Z5267 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6915,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3264,Z7156,(R u65 Z71 65)⟩,⟨(R u90 Z904 90),Z4574,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1783,(R (R Z5462 u32 32) u96 96),Z1783,Z1783⟩,⟨(R Z2502 u108 108),Z6412,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3547,Z7341,(R u15 Z318 15)⟩,⟨Z1064,Z4883,Z1064,Z1064⟩,⟨Z1932,(R (R Z5745 u32 32) u96 96),Z1932,Z1932⟩,⟨Z2661,Z6608,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z518 15),Z3724,(R (R Z7678 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1264 90),(R (R Z5146 u32 32) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5863 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u24 Z2866 24),(R Z6821 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z711,(R Z4058 u86 86),Z7813,Z711⟩,⟨Z1440,(R Z5325 u86 86),Z1440,Z1440⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨(R u122 Z3108 122),Z6973,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩⟩,⟨⟨⟨Z150,Z3324,Z7194,Z150⟩,⟨Z949,Z4696,Z949,Z949⟩,⟨Z1818,(R Z5608 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2528 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3620,(R (R Z7439 u44 44) u108 108),(R u24 Z369 24)⟩,⟨Z1085,(R (R (R Z4941 u32 32) u86 86) u96 96),Z1085,Z1085⟩,⟨Z1977,(R Z5765 u120 120),Z1977,Z1977⟩,⟨(R Z2696 u120 120),(R (R Z6656 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z573,Z3767,Z7710,Z573⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5177,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2121,(R Z5978 u68 68),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6849 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4261 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1497,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1497,Z1497⟩,⟨Z2356,Z6184,Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3220 122),Z7042,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R Z4428 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5393 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2387,Z6227,Z2387,Z2387⟩⟩,⟨⟨(R u65 Z237 65),Z3437,Z7249,(R u65 Z237 65)⟩,⟨(R u24 Z981 24),(R Z4797 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5713 u32 32) u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6539,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z3671,(R (R Z7613 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1174,Z5014,Z1174,Z1174⟩,⟨Z2031,(R (R Z5799 u102 102) u120 120),Z2031,Z2031⟩,⟨Z2753,(R Z6714 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z630 15),Z3860,Z7750,(R u15 Z630 15)⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,⟨(R u122 (R u90 Z3011 90) 122),(R (R Z6896 u44 44) u108 108),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3251 127),Z7126,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4536 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1735,(R Z5417 u86 86),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6328,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z275,Z3498,Z7276,Z275⟩,⟨(R (R Z1019 u68 68) u88 88),Z4860,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z1918 u102 102),(R (R (R Z5729 u32 32) u96 96) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),Z6570,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3701,(R (R Z7655 u44 44) u108 108),(R u90 Z497 90)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5101,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2047,(R Z5829 u120 120),Z2047,Z2047⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6759 u44 44) u68 68) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z691,Z3885,(R (R Z7787 u44 44) u108 108),Z691⟩,⟨Z1414,(R Z5284 u102 102),Z1414,Z1414⟩,⟨(R Z2238 u108 108),(R (R Z6084 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6930,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3269 63),(R (R Z7165 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z917,(R Z4602 u102 102),Z917,Z917⟩,⟨Z1789,(R (R Z5587 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2509 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3559,(R (R Z7357 u44 44) u108 108),(R u79 Z334 79)⟩,⟨(R Z1071 u86 86),Z4894,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1936,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1936,Z1936⟩,⟨Z2667,Z6615,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z539 79),Z3741,Z7685,(R u79 Z539 79)⟩,⟨Z1273,Z5151,Z1273,Z1273⟩,⟨Z2084,Z5887,Z2084,Z2084⟩,⟨(R u24 Z2878 24),(R Z6827 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z716,(R (R Z4145 u32 32) u96 96),(R (R Z7825 u44 44) u108 108),Z716⟩,⟨Z1454,(R (R Z5349 u86 86) u120 120),Z1454,Z1454⟩,⟨Z2343,Z6144,Z2343,Z2343⟩,⟨(R Z3122 u108 108),Z6978,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨Z161,Z3351,Z7200,Z161⟩,⟨Z960,Z4746,Z960,Z960⟩,⟨Z1824,(R Z5640 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2532 113),Z6486,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3637,(R (R Z7448 u44 44) u108 108),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1089 24),(R (R Z4949 u86 86) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2002,Z5774,Z2002,Z2002⟩,⟨Z2700,Z6666,Z2700,Z2700⟩⟩,⟨⟨(R Z588 u44 44),Z3793,Z7716,(R Z588 u44 44)⟩,⟨(R u90 Z1328 90),Z5183,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2131,(R Z5991 u68 68),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1509,(R (R Z5373 u86 86) u102 102),Z1509,Z1509⟩,⟨Z2360,Z6196,Z2360,Z2360⟩,⟨Z3197,(R (R Z7004 u44 44) u108 108),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3227,Z7049,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z4472 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5400 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),(R (R Z6276 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z247,Z3456,Z7253,Z247⟩,⟨Z985,(R (R Z4838 u32 32) u96 96),Z985,Z985⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z5717 u32 32) u96 96) u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z455,Z3680,Z7635,Z455⟩,⟨(R Z1180 u88 88),Z5047,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2035,(R Z5806 u102 102),Z2035,Z2035⟩,⟨Z2765,(R Z6721 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z647 79),Z3868,Z7757,(R u79 Z647 79)⟩,⟨Z1381,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1381,Z1381⟩,⟨(R u122 Z2181 122),Z6052,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3025 63),Z6905,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z7133,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1759 u102 102),(R (R Z5443 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2476 u44 44),Z6334,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3517,(R (R Z7283 u44 44) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,(R Z4865 u120 120),Z1023,Z1023⟩,⟨Z1923,(R (R Z5736 u32 32) u96 96),Z1923,Z1923⟩,⟨(R u113 Z2634 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3708,Z7663,(R u90 Z502 90)⟩,⟨Z1247,Z5126,Z1247,Z1247⟩,⟨Z2051,Z5843,Z2051,Z2051⟩,⟨(R u63 Z2815 63),(R Z6777 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z696,(R (R Z4007 u32 32) u96 96),Z7794,Z696⟩,⟨(R u90 Z1423 90),(R Z5307 u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2300,Z6108,Z2300,Z2300⟩,⟨(R Z3093 u58 58),Z6939,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3293 127),Z7177,(R u1 Z104 1)⟩,⟨Z935,Z4626,Z935,Z935⟩,⟨Z1799,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3578,(R (R Z7378 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1077 24),Z4909,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1940,(R Z5754 u102 102),Z1940,Z1940⟩,⟨Z2682,Z6624,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z550 79),Z3758,Z7693,(R u79 Z550 79)⟩,⟨(R u90 Z1315 90),(R Z5158 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2107,Z5947,Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R (R (R Z6834 u44 44) u68 68) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z720,Z4158,(R (R Z7835 u44 44) u108 108),Z720⟩,⟨Z1478,(R Z5353 u86 86),Z1478,Z1478⟩,⟨Z2348,(R (R Z6152 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3136 63),Z6983,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨Z167,Z3357,Z7230,Z167⟩,⟨Z966,Z4764,Z966,Z966⟩,⟨Z1831,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2536 113),Z6498,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3644,(R (R Z7456 u44 44) u108 108),(R (R Z404 u68 68) u88 88)⟩,⟨Z1093,Z4984,Z1093,Z1093⟩,⟨Z2009,Z5781,Z2009,Z2009⟩,⟨(R u49 Z2718 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z594,Z3810,Z7728,Z594⟩,⟨(R u122 (R u90 Z1332 90) 122),(R Z5193 u86 86),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2136,(R Z5998 u68 68),Z2136,Z2136⟩,⟨(R u122 Z2997 122),(R Z6865 u68 68),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4278 u86 86) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1523 u26 26) u32 32),(R Z5377 u86 86),(R (R Z1523 u26 26) u32 32),(R (R Z1523 u26 26) u32 32)⟩,⟨Z2364,Z6204,Z2364,Z2364⟩,⟨(R Z3203 u58 58),(R (R Z7011 u44 44) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3212,Z7019,(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4294 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,(R (R Z5382 u86 86) u102 102),Z1536,Z1536⟩,⟨Z2370,(R (R Z6216 u44 44) u108 108),Z2370,Z2370⟩⟩,⟨⟨(R u1 Z213 1),Z3380,Z7238,(R u1 Z213 1)⟩,⟨Z972,(R (R (R Z4788 u32 32) u86 86) u96 96),Z972,Z972⟩,⟨(R Z1843 u44 44),(R (R Z5661 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2542 49),Z6518,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3654,Z7466,(R u1 Z423 1)⟩,⟨Z1129,(R (R Z5005 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2022,(R Z5790 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2733 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3828,Z7739,(R (R Z615 u68 68) u108 108)⟩,⟨Z1343,(R Z5200 u86 86),Z1343,Z1343⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R (R Z6011 u44 44) u68 68) u108 108),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3241 63),Z7078,(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R (R Z4516 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5408 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6310,Z2401,Z2401⟩⟩,⟨⟨Z265,Z3467,Z7263,Z265⟩,⟨Z990,(R (R Z4853 u32 32) u96 96),Z990,Z990⟩,⟨Z1892,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1892,Z1892⟩,⟨Z2594,Z6555,Z2594,Z2594⟩⟩,⟨⟨(R Z483 u26 26),Z3688,Z7645,(R Z483 u26 26)⟩,⟨(R u24 Z1189 24),(R Z5064 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2040,(R (R Z5811 u102 102) u120 120),Z2040,Z2040⟩,⟨Z2775,(R (R (R Z6743 u44 44) u68 68) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z659 79),Z3878,Z7770,(R u79 Z659 79)⟩,⟨Z1390,(R (R Z5264 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2214 u44 44),Z6069,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6910,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3260 127),(R (R Z7153 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z887,(R (R Z4552 u32 32) u96 96),Z887,Z887⟩,⟨Z1765,(R (R Z5459 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2495,Z6406,Z2495,Z2495⟩⟩,⟨⟨(R u15 Z309 15),Z3533,Z7296,(R u15 Z309 15)⟩,⟨Z1046,(R (R Z4873 u102 102) u120 120),Z1046,Z1046⟩,⟨Z1929,(R (R Z5741 u32 32) u96 96),Z1929,Z1929⟩,⟨Z2652,Z6594,Z2652,Z2652⟩⟩,⟨⟨Z512,Z3719,Z7671,Z512⟩,⟨(R Z1259 u26 26),(R (R Z5141 u32 32) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2077 u102 102) u120 120),Z5859,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z2850 127),(R Z6789 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z706,Z4024,(R (R Z7808 u44 44) u108 108),Z706⟩,⟨(R u90 Z1434 90),(R Z5320 u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2327,Z6130,Z2327,Z2327⟩,⟨(R u122 Z3099 122),Z6969,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,Z7191,(R u65 Z130 65)⟩,⟨Z940,Z4680,Z940,Z940⟩,⟨Z1814,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1814,Z1814⟩,⟨(R u113 Z2525 113),Z6458,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3602,Z7434,(R u24 Z359 24)⟩,⟨Z1082,(R Z4921 u86 86),Z1082,Z1082⟩,⟨Z1945,(R Z5760 u102 102),Z1945,Z1945⟩,⟨Z2693,Z6648,Z2693,Z2693⟩⟩,⟨⟨Z562,Z3763,Z7705,Z562⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5168,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2113,(R Z5962 u68 68),Z2113,Z2113⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4210 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1494,(R (R (R Z5366 u32 32) u86 86) u96 96),Z1494,Z1494⟩,⟨Z2353,Z6164,Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z6990,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3217,(R (R Z7029 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4328 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z6222,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z227 65),Z3420,(R (R Z7243 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z977 24),(R Z4792 u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1850,(R (R Z5710 u32 32) u96 96),Z1850,Z1850⟩,⟨(R u49 Z2548 49),Z6526,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,(R (R Z7481 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1167,(R (R Z5010 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2028,(R Z5796 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2744 113),Z6696,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3854,Z7745,(R u15 Z620 15)⟩,⟨Z1364,(R (R Z5205 u86 86) u120 120),Z1364,Z1364⟩,⟨(R u122 Z2168 122),(R Z6018 u68 68),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3008 122),(R Z6879 u68 68),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z7114,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R (R Z4524 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1729,(R Z5414 u86 86),Z1729,Z1729⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6318,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z271,Z3493,Z7270,Z271⟩,⟨Z1011,(R (R Z4857 u32 32) u96 96),Z1011,Z1011⟩,⟨Z1897,(R (R Z5726 u32 32) u96 96),Z1897,Z1897⟩,⟨(R u49 Z2610 49),Z6562,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3694,Z7649,(R u90 Z491 90)⟩,⟨(R u24 Z1198 24),Z5090,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2044,Z5823,Z2044,Z2044⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6752 u68 68),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z688,Z3882,Z7779,Z688⟩,⟨Z1402,(R Z5274 u120 120),Z1402,Z1402⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6921,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u63 Z3265 63),(R (R Z7158 u44 44) u108 108),(R Z87 u68 68)⟩,⟨(R u90 Z905 90),(R Z4590 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1786,(R (R Z5463 u32 32) u96 96),Z1786,Z1786⟩,⟨(R Z2503 u108 108),Z6414,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z3553,(R (R Z7348 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1065,Z4884,Z1065,Z1065⟩,⟨Z1933,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1933,Z1933⟩,⟨Z2664,(R (R Z6610 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z519 15),Z3733,(R (R Z7679 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u90 Z1265 90),(R (R Z5147 u32 32) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2081 u120 120),Z5864,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2871,(R Z6822 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z712,(R Z4060 u86 86),Z7815,Z712⟩,⟨(R Z1445 u96 96),(R (R (R Z5341 u32 32) u86 86) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2338,Z6138,Z2338,Z2338⟩,⟨(R u122 Z3110 122),Z6974,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩⟩,⟨⟨⟨Z156,Z3325,Z7195,Z156⟩,⟨Z950,(R Z4710 u120 120),Z950,Z950⟩,⟨Z1819,Z5612,Z1819,Z1819⟩,⟨(R u113 Z2529 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3632,Z7441,(R u24 Z372 24)⟩,⟨Z1086,(R Z4942 u86 86),Z1086,Z1086⟩,⟨Z1978,Z5768,Z1978,Z1978⟩,⟨Z2697,Z6659,Z2697,Z2697⟩⟩,⟨⟨Z577,Z3769,(R (R Z7713 u44 44) u108 108),Z577⟩,⟨(R u90 Z1325 90),Z5178,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2122,(R Z5982 u68 68),Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4263 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1499,(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),Z1499,Z1499⟩,⟨Z2357,Z6190,Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z6997,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3221 122),Z7043,(R u65 Z22 65)⟩,⟨Z758,(R Z4434 u102 102),Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5394 u86 86) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2390,Z6228,Z2390,Z2390⟩⟩,⟨⟨(R u65 Z238 65),Z3451,Z7250,(R u65 Z238 65)⟩,⟨(R u24 Z982 24),(R Z4798 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1867 u68 68),(R (R (R Z5714 u32 32) u96 96) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2570 113),Z6540,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3672,(R (R Z7625 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R Z1176 u88 88),Z5016,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2032,(R Z5801 u102 102),Z2032,Z2032⟩,⟨Z2755,(R Z6716 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z634 15),Z3861,Z7751,(R u15 Z634 15)⟩,⟨Z1371,(R (R Z5236 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u122 Z2172 122),Z6036,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3012 122),Z6898,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),Z7128,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4538 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1736,(R (R Z5432 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6330 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z284,Z3500,(R (R Z7278 u44 44) u108 108),Z284⟩,⟨(R Z1020 u68 68),Z4861,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R Z1919 u102 102),(R (R Z5730 u32 32) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),Z6578,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z498,Z3703,Z7658,Z498⟩,⟨(R u24 Z1205 24),(R (R Z5116 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2048,(R Z5832 u120 120),Z2048,Z2048⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6761 u68 68),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z693,Z3886,(R (R Z7788 u44 44) u108 108),Z693⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5289 u120 120),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3080,Z6934,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3270 63),Z7167,(R u1 Z92 1)⟩,⟨Z922,(R Z4606 u102 102),Z922,Z922⟩,⟨Z1796,(R Z5589 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2510 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3561,Z7360,(R u79 Z335 79)⟩,⟨(R Z1072 u86 86),(R Z4895 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1937,Z1937⟩,⟨Z2670,Z6616,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z543 79),Z3742,Z7689,(R u79 Z543 79)⟩,⟨Z1274,Z5152,Z1274,Z1274⟩,⟨Z2086,Z5915,Z2086,Z2086⟩,⟨Z2880,(R Z6829 u68 68),Z2880,Z2880⟩⟩,⟨⟨Z717,(R (R Z4147 u32 32) u96 96),Z7828,Z717⟩,⟨Z1466,(R Z5350 u86 86),Z1466,Z1466⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,⟨(R u63 Z3126 63),Z6979,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z162,Z3352,Z7227,Z162⟩,⟨Z961,(R Z4752 u86 86),Z961,Z961⟩,⟨Z1825,Z5643,Z1825,Z1825⟩,⟨(R u113 Z2533 113),Z6487,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3639,Z7450,(R Z401 u68 68)⟩,⟨(R u24 Z1090 24),(R Z4951 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2004,Z5775,Z2004,Z2004⟩,⟨(R u49 Z2706 49),Z6667,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z589 u44 44),Z3794,(R (R Z7723 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5187 u120 120),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2133,(R Z5992 u68 68),Z2133,Z2133⟩,⟨(R u122 Z2992 122),(R Z6860 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1510,(R Z5374 u86 86),Z1510,Z1510⟩,⟨Z2361,Z6198,Z2361,Z2361⟩,⟨(R Z3198 u58 58),Z7007,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3233 63),Z7050,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4478 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,Z6298,Z2397,Z2397⟩⟩,⟨⟨Z256,Z3458,Z7255,Z256⟩,⟨Z986,(R (R Z4849 u32 32) u96 96),Z986,Z986⟩,⟨Z1871,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2574 113),Z6548,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z459,Z3682,Z7636,Z459⟩,⟨Z1181,Z5050,Z1181,Z1181⟩,⟨Z2036,(R Z5807 u102 102),Z2036,Z2036⟩,⟨Z2767,(R Z6722 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z648 79),Z3873,(R (R Z7759 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1382,(R (R Z5260 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u122 Z2182 122),Z6054,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3037 63),Z6906,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),Z7135,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5454 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2477 u44 44),Z6335,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3519,(R (R Z7284 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1025,(R Z4868 u102 102),Z1025,Z1025⟩,⟨Z1925,(R (R Z5737 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u113 Z2635 113),Z6586,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z503,Z3710,Z7665,Z503⟩,⟨Z1251,(R (R Z5127 u32 32) u96 96),Z1251,Z1251⟩,⟨Z2061,(R Z5850 u120 120),Z2061,Z2061⟩,⟨(R u63 Z2826 63),(R Z6782 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z697,(R (R Z4008 u32 32) u96 96),(R (R Z7798 u44 44) u108 108),Z697⟩,⟨(R u90 Z1424 90),(R Z5311 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2315,Z6110,Z2315,Z2315⟩,⟨(R (R Z3094 u44 44) u58 58),(R (R Z6941 u44 44) u108 108),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3296 127),(R (R Z7183 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z936,Z4634,Z936,Z936⟩,⟨Z1800,(R (R Z5600 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3579,(R (R Z7389 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1078 24),(R (R Z4910 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1941,(R Z5756 u102 102),Z1941,Z1941⟩,⟨Z2683,(R (R Z6634 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u79 Z551 79),Z3759,Z7694,(R u79 Z551 79)⟩,⟨(R u90 Z1316 90),(R Z5159 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2108,(R Z5954 u68 68),Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R Z6836 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z721,Z4162,(R (R Z7843 u44 44) u108 108),Z721⟩,⟨Z1481,(R Z5356 u86 86),Z1481,Z1481⟩,⟨Z2349,Z6154,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6984,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z194,Z3359,Z7231,Z194⟩,⟨Z967,Z4766,Z967,Z967⟩,⟨Z1834,(R (R Z5655 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2537 113),Z6503,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3645,Z7459,(R (R Z405 u68 68) u88 88)⟩,⟨Z1094,(R (R Z4991 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2010,Z5782,Z2010,Z2010⟩,⟨(R u49 Z2719 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z603,Z3813,Z7730,Z603⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5195 u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2141,(R Z5999 u68 68),Z2141,Z2141⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6866 u68 68),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4279 u86 86) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1525 u26 26),(R Z5378 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2365,Z6210,Z2365,Z2365⟩,⟨(R u122 Z3208 122),Z7012,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36102 ok36102)
