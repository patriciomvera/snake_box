import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 94569274638352) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339946054) (lf 94564443078700) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028053) (lf 122608834625604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268778631) (lf 734172511369134104) (lf 10268778631) (lf 10268778631)) (node (lf 3020251149) (lf 702645111196188696) (lf 3020251149) (lf 3020251149)) (node (lf 16711885013) (lf 963886881375436864) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084797) (lf 666607516205088776) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 136352529449080) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 864783497901375516) (lf 16443138197) (lf 16443138197)) (node (lf 1990887) (lf 122609640030271) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 972858889278554132) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 105564055928896) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 837769597523804214) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 4228349988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522875) (lf 1044928579018194986) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1315075282931302404) (lf 116559775629328) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8929206034056162730178) (lf 1135001672419770412) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 129749620613188) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 107212585041944) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191345281055680184474) (lf 1135012667536048192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 972852292208853000) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312403) (lf 1135014320024813612) (lf 10537312403) (lf 10537312403)) (node (lf 12953510057) (lf 783712104586002460) (lf 12953510057) (lf 12953510057)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 93462515236900) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 14227865635) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178125514752004) (lf 105564391473216) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211023) (lf 120952655151140) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 134148203774012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 107215269134371) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 100063074762768) (lf 127005875314855) (lf 127005875314855)) (node (lf 990910679573217428) (lf 95665028595758) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872496543863466164312) (lf 972888576562495562) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537246859) (lf 116561320050716) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 837753101091291160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832803997) (lf 119860995293274) (lf 14832803997) (lf 14832803997)) (node (lf 2105583) (lf 1062926485121433612) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 116558702313500) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 122604942295052) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 118753161936932) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 119858042503258) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 1004423674323501094) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 990910671452045380) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 105557411520528) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 138552693194768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571222) (lf 9298023806540972556346) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 1099000919121363032) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140973581) (lf 107213927809068) (lf 1140973581) (lf 1140973581)) (node (lf 1369155863667130384) (lf 1135023664531472408) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 12987084341976450662432) (lf 9298276023513268551766) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 8707754992490189996044) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 963877535123947578) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311931) (lf 837764099965665324) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241449) (lf 122605479100436) (lf 15638241449) (lf 15638241449)) (node (lf 3244337) (lf 1062968266563715108) (lf 3244337) (lf 3244337))) (node (node (lf 1564833) (lf 783709901133381648) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 7896026213243641315372) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 1004418177570586674) (lf 16846315699) (lf 16846315699)) (lf 3514795)))) (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 6510092321) (lf 105564391079952) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 981901278542774316) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 115461539381316) (lf 16712114389) (lf 16712114389))) (node (node (lf 11342651529) (lf 878296495538143256) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964965) (lf 783718704340123672) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133398278219) (lf 1117009268706312256) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 972852292208590856) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161207443) (lf 878304193461829676) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 981877088213221404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 74773166325768) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 990873288056537108) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 100066833203254) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314407980) (lf 12818350116) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408193) (lf 8707908131370195288106) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1116987273641295888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206034056095482002) (lf 7084387489496965791790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 134155384815684) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 1135014318682636312) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 9297933715856727310360) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810525) (lf 14227996750) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 1098953083654275080) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268876933) (lf 107214061289518) (lf 10268876933) (lf 10268876933)) (node (lf 1581225) (lf 954865386053386268) (lf 1581225) (lf 1581225)) (node (lf 16443580645) (lf 1062924286098661384) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 97860561813540) (lf 3424537) (lf 3424537))) (node (node (lf 33537319477269) (lf 14228676720) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 11275075662) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 129755190755364) (lf 7449927727) (lf 7449927727)) (node (lf 3293515) (lf 990907372917112892) (lf 3293515) (lf 3293515)))) (node (node (node (lf 81373256810629) (lf 89620666875920) (lf 81373256810629) (lf 81373256810629)) (node (lf 6715398561535624495238) (lf 116561117970448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098999269854716052) (lf 864791191529979958) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16712130793) (lf 1044946171204460618) (lf 16712130793) (lf 16712130793))) (node (node (lf 11611119757) (lf 981891931620196380) (lf 11611119757) (lf 11611119757)) (node (lf 4362461229) (lf 864774697781821464) (lf 4362461229) (lf 4362461229)) (node (lf 1826911) (lf 14227996768) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 765688906493804556) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 981891933365026870) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 8043744272225569259548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 990868890211549196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 134148203773988) (lf 3326245) (lf 3326245))) (node (node (lf 8117288054694580748428) (lf 136352529055840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908953) (lf 136350717116512) (lf 1908953) (lf 1908953)) (node (lf 7986896979) (lf 105014769451050) (lf 7986896979) (lf 7986896979)) (node (lf 3440987) (lf 1044956066809086020) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 13086867472) (lf 13355901063) (lf 13355901063)) (node (lf 129204361732267) (lf 119853210615824) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769431) (lf 116560715710522) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 1099000919389798492) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214731785) (lf 107214867333178) (lf 2214731785) (lf 2214731785)) (node (lf 11289920813158002606098) (lf 9150548914451132366872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876647) (lf 136347495825504) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 81368424153108) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330573015638421438472) (lf 102265521045562) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738221912093) (lf 963864889532268588) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 1004413777510744084) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 1098999263142838308) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 116558433288208) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 7084387488397454164012) (lf 1810635) (lf 1810635)) (node (lf 68727597867123) (lf 1099000916571226162) (lf 68727597867123) (lf 68727597867123)) (lf 3309923)))) (node (node (node (node (lf 286739) (lf 3309941) (lf 286739) (lf 286739)) (node (lf 105563922071704) (lf 11275075600) (lf 105563922071704) (lf 105563922071704)) (node (lf 12470512451469747699730) (lf 1135023665873649708) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547861) (lf 120959097602116) (lf 16443547861) (lf 16443547861))) (node (node (lf 5033271307) (lf 878304192119652376) (lf 5033271307) (lf 5033271307)) (node (lf 4094009381) (lf 92369177919512) (lf 4094009381) (lf 4094009381)) (node (lf 51133398212635) (lf 9150548936441364922432) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 1098953083654012936) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 116561320181804) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 1134999475544096796) (lf 12282388647) (lf 12282388647)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7969939277134040809492) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 13087014990) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 864793394311331898) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 111063492804644) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 1044932977064706098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 864786790262095888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 134705007206611) (lf 864786792409727022) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 1004421477447696454) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 878301993364799516) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 783709905562746904) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 119853210615886) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256988) (lf 747674506507878412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14295408773) (lf 107214061436974) (lf 14295408773) (lf 14295408773)) (node (lf 2039977) (lf 9297996768450533867548) (lf 2039977) (lf 2039977)) (node (lf 7449944167) (lf 105012755988492) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 4563894308) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 117660831187030) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 14228455520) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407344877742) (lf 134148203995172) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539279) (lf 1044943972181000260) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617319431) (lf 94568939094032) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 105560632983568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426781003847) (lf 9150548930943806783542) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018089) (lf 1004421478253002834) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301739535) (lf 107212853608476) (lf 5301739535) (lf 5301739535)) (node (lf 7583834159) (lf 963853888912998424) (lf 7583834159) (lf 7583834159)) (node (lf 778319) (lf 138552693194864) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 972854491232043020) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 981870487116922908) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860044900) (lf 1062926485121916940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260711) (lf 1062958370958917668) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 136352529055856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127557845958792) (lf 1135043456814514296) (lf 127557845958792) (lf 127557845958792)) (node (lf 7718199347) (lf 1044940128319766570) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 1099008059235991620) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13745036271623) (lf 119859854393360) (lf 13745036271623) (lf 13745036271623)) (node (lf 6862972516324592599178) (lf 138546787385360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1549304248956297302) (lf 981886979791339578) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 14228676776) (lf 1812111379) (lf 1812111379)) (node (lf 16308953267) (lf 9298140881439586730008) (lf 16308953267) (lf 16308953267)) (node (lf 876579) (lf 122604673818632) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 1044916484390027284) (lf 17249050817) (lf 17249050817))) (node (node (lf 88520954912905) (lf 1135009371618508858) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696767532) (lf 1135001675372658732) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7181262891) (lf 1062972117538930708) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 765703200144965670) (lf 3359031) (lf 3359031))) (node (node (lf 1826959) (lf 83570400100368) (lf 1826959) (lf 1826959)) (node (lf 15906463885) (lf 864785691690139692) (lf 15906463885) (lf 15906463885)) (node (lf 1675405039932162148) (lf 122609103093820) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 783720896249823248) (lf 417827) (lf 417827)) (node (lf 118211795902611) (lf 94565516967980) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 127550328922180) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033385995) (lf 963859940656201752) (lf 5033385995) (lf 5033385995)) (node (lf 7315365933) (lf 92369178066968) (lf 7315365933) (lf 7315365933)) (node (lf 104576584825608357357961242) (lf 105560633245760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 74771354583048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182728842672787832836) (lf 94568939651116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581239) (lf 774704905331245084) (lf 1581239) (lf 1581239)) (node (lf 7047258149) (lf 122604673859592) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 91263491948580) (lf 3375377) (lf 3375377))) (node (node (lf 14698111123) (lf 138551552344142) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1116994973444538426) (lf 1630403) (lf 1630403)) (node (lf 15906676909) (lf 118760074313764) (lf 15906676909) (lf 15906676909)) (node (lf 3260741) (lf 118753161936956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 95665028186128) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510599237781) (lf 116559910404142) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926621122649) (lf 1062958370959122502) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9887652997286160605194) (lf 878307490923020316) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 61026049777679) (lf 819738702581776408) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103053766869) (lf 117661972037718) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 891789696731217932) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 16711688345) (lf 9150449837458353291292) (lf 16711688345) (lf 16711688345)) (node (lf 6912794663) (lf 1004400582834143244) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 120952453562404) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430036103) (lf 117659019247702) (lf 14430036103) (lf 14430036103)) (node (lf 7584194665) (lf 122606687125542) (lf 7584194665) (lf 7584194665)) (node (lf 3342675) (lf 1062960569982206020) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4765048839) (lf 107214061027344) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 119860995244048) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215052822) (lf 8043645209526441345082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 990910671653404760) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 11745222795) (lf 11745222795)) (node (lf 7583670289) (lf 981901277200597016) (lf 7583670289) (lf 7583670289)) (node (lf 12987084341976450695256) (lf 117655261151318) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445859000902036996286) (lf 1044912086343778316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48929945346057) (lf 878307492936286266) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998013082) (lf 1134992876326748188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1621361844068098148) (lf 122605478903828) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3244331) (lf 1062960569982205988) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 1135043458626453624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 9297942734051098345516) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443662515) (lf 105015306387506) (lf 16443662515) (lf 16443662515)) (lf 3408225))) (node (node (node (lf 1188963496369373188) (lf 13087146000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8633913991695749628042) (lf 6862891440528599253016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441764505) (lf 1135009369001033786) (lf 119311441764505) (lf 119311441764505)) (node (lf 9298289549712696230074) (lf 8117197971152999383048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422773267) (lf 11275206691) (lf 3422773267) (lf 3422773267)) (node (lf 133603213631667) (lf 1134990677303492632) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 14965833791) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 81368424349716) (lf 3195139) (lf 3195139))) (node (node (lf 14563877013) (lf 963877535526600768) (lf 14563877013) (lf 14563877013)) (node (lf 516155) (lf 116559910862894) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 105014769303588) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1044926379994939430) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 783712100156669968) (lf 2214830097) (lf 2214830097)) (node (lf 15906611341) (lf 864785692898099244) (lf 15906611341) (lf 15906611341)) (node (lf 16712114419) (lf 129757338239036) (lf 16712114419) (lf 16712114419)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 95668786282512) (lf 6509830169) (lf 6509830169)) (node (lf 12322848423038629232654) (lf 94565516820524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980582645) (lf 111063492804676) (lf 16980582645) (lf 16980582645))) (node (node (lf 11342520455) (lf 878287699444989976) (lf 11342520455) (lf 11342520455)) (node (lf 7315234859) (lf 702645112269930520) (lf 7315234859) (lf 7315234859)) (node (lf 14564368537) (lf 981901279884951616) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019293) (lf 8117233999950018412552) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013707411) (lf 138551552704636) (lf 12013707411) (lf 12013707411)) (node (lf 2007189) (lf 92369446354972) (lf 2007189) (lf 2007189)) (node (lf 1892547) (lf 1004379691844468744) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 990873288056471572) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 107215269527616) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 116560447733814) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 12818284580) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 1062942977796112426) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1315106069726666786) (lf 963864884028997648) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8043744303020015894674) (lf 9298276000423524368428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 129757338239044) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 107212585173016) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 954857689203441688) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224371956933029675162) (lf 9298276011418640646208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 990866690986770440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295408787) (lf 878301994572759086) (lf 14295408787) (lf 14295408787)) (node (lf 12282306713) (lf 7084369465202851627036) (lf 12282306713) (lf 12282306713)) (node (lf 7852564517) (lf 1044909887320481800) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 972870983906312228) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 14228414560) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1116998271979421760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 122610311200804) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 972888576092618812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 14228676643) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 864793387331960848) (lf 100617059360903) (lf 100617059360903)) (node (lf 9003002018649834406036) (lf 1116988373153349678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710259417176) (lf 1004421477716131914) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11610988683) (lf 963859940924637212) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 9297996766251510611992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053717661) (lf 119860995424346) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105567) (lf 1098955282677268492) (lf 2105567) (lf 2105567))) (node (node (lf 10268893331) (lf 107214598160438) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 116558702444572) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 909804096918732812) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 120952453627940) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 1135026965952036954) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638143175) (lf 119858042634330) (lf 15638143175) (lf 15638143175)) (node (lf 8255348851) (lf 1062972118746890278) (lf 8255348851) (lf 8255348851)) (node (lf 3277145) (lf 1044953867785797700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 105564055535632) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 117654187327504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061472918) (lf 963886880972783674) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973577) (lf 95668787241006) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 8043744270026546003992) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 119854284406874) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 8707836057283482812428) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054144109948558278664) (lf 981891933633462330) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064438813) (lf 864785697729937452) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016041) (lf 105013293121556) (lf 16712016041) (lf 16712016041)) (node (lf 3326257) (lf 1098997064119549988) (lf 3326257) (lf 3326257))) (node (node (lf 1826977) (lf 819738698689216528) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 819749697698054188) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 1004421476105519154) (lf 16309182643) (lf 16309182643)) (lf 3539297)))) (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 10805813401) (lf 11274928144) (lf 10805813401) (lf 10805813401)) (node (lf 63228026216531) (lf 116559776055340) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461525) (lf 122609640030276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 756688309476966532) (lf 878297595049787416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124898317) (lf 819747501359153176) (lf 33538124898317) (lf 33538124898317)) (node (lf 67626206978131) (lf 1135023667215827008) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889492573) (lf 990866690986508296) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12013756563) (lf 864785697394393132) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 92369446502428) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990851) (lf 122604673597448) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1044916484390289428) (lf 3293449) (lf 3293449))) (node (node (lf 3959644171) (lf 14228676686) (lf 3959644171) (lf 3959644171)) (node (lf 17248559265) (lf 100066833334326) (lf 17248559265) (lf 17248559265)) (node (lf 13429788191944845590572) (lf 14965833764) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 97861098766386) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1135001672419213328) (lf 1368103) (lf 1368103)) (node (lf 121510599237843) (lf 954865387261345838) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 909835982755938374) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 107213659275292) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 7084333434206809341976) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725987057755) (lf 138552693194830) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 666609713080860684) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14295441557) (lf 116561320198190) (lf 14295441557) (lf 14295441557)) (node (lf 1581209) (lf 837755299040804892) (lf 1581209) (lf 1581209)) (node (lf 16443613413) (lf 1062972116733624328) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 972875381952888868) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521677) (lf 136353670520952) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 11275206734) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 129749620613156) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 990910671452045372) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 107212852920336) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 963875879145439248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761367) (lf 116560447275062) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 1062972121162809418) (lf 17249018101) (lf 17249018101))) (node (node (lf 774704907278172292) (lf 89620667432988) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485265) (lf 864774698855563288) (lf 3154485265) (lf 3154485265)) (node (lf 794719) (lf 136353669906528) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7969759128750899150860) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 107214598307894) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 963856088607408156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 1004423672578670604) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 972886377069330468) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 138549404860512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1777801) (lf 138549740404832) (lf 1777801) (lf 1777801)) (node (lf 7986896947) (lf 105014769516586) (lf 7986896947) (lf 7986896947)) (node (lf 3490139) (lf 1062970465587003460) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 14228676624) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 119854284357648) (lf 102815948431499) (lf 102815948431499)) (node (lf 53332287348761) (lf 1135023666813173818) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 1062977062656868447) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 105564391891008) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 9298122867041077215256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 138546787516512) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 909808493555646484) (lf 8657969249) (lf 8657969249))) (node (node (lf 84122774184073) (lf 107214866874426) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311917) (lf 94569275064364) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 1062977062656868388) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 963853888912556048) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 954865387127128108) (lf 1941707) (lf 1941707)) (node (lf 68727597867109) (lf 12818350140) (lf 68727597867109) (lf 68727597867109)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 11275206672) (lf 303139) (lf 303139)) (node (lf 12470512453668770955282) (lf 963864884700430380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513108) (lf 120952655151172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 2885804043) (lf 2885804043)) (node (lf 3020201997) (lf 116559508078616) (lf 3020201997) (lf 3020201997)) (node (lf 50033349713947) (lf 9298122889031309770816) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 8560054936911655288840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496403) (lf 981891932693938220) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282290327) (lf 6420241642551826022428) (lf 12282290327) (lf 12282290327)) (node (lf 7315726437) (lf 122604673794056) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 8117540251321749930004) (lf 3260685) (lf 3260685))) (node (node (lf 12550643867) (lf 10939662414) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 116560716169274) (lf 581699) (lf 581699)) (node (lf 15906726061) (lf 122609103093796) (lf 15906726061) (lf 15906726061)) (node (lf 3178821) (lf 1062947375842623538) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 116559909863440) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510330785941) (lf 864786793483468846) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393833) (lf 990900776048754758) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 80999653353768227677749252) (lf 837759151358033948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 9150368770466037219352) (lf 3154468903) (lf 3154468903)) (node (lf 1567320846489067610) (lf 7516979278) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056891) (lf 765688905285795852) (lf 1056891) (lf 1056891))) (node (node (lf 7822122132367603810436) (lf 95668451278894) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2039961) (lf 954868684588318748) (lf 2039961) (lf 2039961)) (node (lf 7986815079) (lf 76972189581324) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 108856349261860) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 117658683834454) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 14228455536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946281) (lf 134155384815652) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 1062958370958917700) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 94562496643088) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 1116998268757737488) (lf 11342766217) (lf 11342766217)) (node (lf 47834326425623) (lf 100063075106870) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016089) (lf 1004423677276291154) (lf 16712016089) (lf 16712016089))) (node (node (lf 5301723147) (lf 1116982328255512604) (lf 5301723147) (lf 5301723147)) (node (lf 7583686673) (lf 83569326800920) (lf 7583686673) (lf 7583686673)) (node (lf 1827035) (lf 981902372954128470) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 1062926485121630220) (lf 2023615) (lf 2023615))) (node (node (lf 7896026202252887867526) (lf 1135007172595253302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 9150566931048665137180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860044900) (lf 1098955282677751820) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 972888576092618788) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 138549404860528) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 6862972516317008347180) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1062954526829281322) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 8707854113463434182744) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13745036271621) (lf 10939531280) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695816810658) (lf 136347495825424) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1549304248486510616) (lf 9298140900131284402234) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 630578717038575624) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 117660831776854) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 83570400690200) (lf 12550824083) (lf 12550824083)) (node (lf 106994141370981130044981282) (lf 122605479125012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634752) (lf 1062930883167944724) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10805780629) (lf 1135014320964337722) (lf 10805780629) (lf 10805780629)) (node (lf 11658900734477227884572) (lf 819750800967778350) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 109412288176133265261412394) (lf 1099000914557960212) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424567) (lf 891803990382575654) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 1116976278524854288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941725) (lf 954868685662060588) (lf 1941725) (lf 1941725)) (node (lf 1675407238955417700) (lf 122609640030268) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 819749693805658128) (lf 1368227) (lf 1368227)) (node (lf 133605361361107) (lf 1116987273641721900) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 127558314950724) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 963877532842246168) (lf 5033517067) (lf 5033517067)) (node (lf 7315234829) (lf 92369178198040) (lf 7315234829) (lf 7315234829)) (node (lf 104576584825608357357895706) (lf 1116998268757999680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 990866690986704904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243006692703223812) (lf 107213927350316) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499305) (lf 9297933718055750565916) (lf 1499305) (lf 1499305)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 990883183660941348) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 117661972848726) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1135009371954053178) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 118753631862820) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 120952453627964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 1116988373152940048) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704738771093) (lf 963865984212058158) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306077785) (lf 1062972120894373958) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887652997285959254020) (lf 89620667285532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 7084387477402337886232) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733455517) (lf 117661972168790) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 972854491231846412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 837769597188259894) (lf 3691175955) (lf 3691175955)) (node (lf 16711491737) (lf 963856087936253980) (lf 16711491737) (lf 16711491737)) (node (lf 16040927463) (lf 105012756185100) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 127550328635428) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 119859854442586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575395639430) (lf 117659019378774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8657969261) (lf 1004413778718703654) (lf 8657969261) (lf 8657969261)) (node (lf 3359063) (lf 1098989367538040900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 107214597963792) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 14227865616) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 864793389479493690) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1004423677678944344) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 94569274638371) (lf 11745222791) (lf 11745222791)) (node (lf 7583834129) (lf 116558433878040) (lf 7583834129) (lf 7583834129)) (node (lf 12986944728738600517664) (lf 1117010363385905238) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105473) (lf 1062926485121695756) (lf 2105473) (lf 2105473))) (node (node (lf 18143619751945) (lf 107214866595898) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 9298275991627431346204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016103) (lf 1004393986301149204) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 972892974139195428) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 702645106632753168) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 7084369473998944649260) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 122607492431922) (lf 16577880275) (lf 16577880275)) (lf 3440993))) (node (node (node (lf 1188963496839159814) (lf 136352529055760) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1417261) (lf 7084252369413516525592) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 1135009369001164858) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 8707493781512778776584) (lf 2072701) (lf 2072701))) (node (node (lf 5570256915) (lf 11275624560) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 774711505353801756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876163) (lf 12818571332) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 891794094777925652) (lf 3219847) (lf 3219847))) (node (node (lf 10805780617) (lf 981891934036115520) (lf 10805780617) (lf 10805780617)) (node (lf 516151) (lf 95668786692142) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 122606955348004) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 1062940778772856870) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 819740897712504848) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 864785693971841068) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104664576213) (lf 134155384815676) (lf 139104664576213) (lf 139104664576213)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 100066832859152) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 1116987273641574444) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641205973) (lf 111057050353732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268778629) (lf 107213659242520) (lf 10268778629) (lf 10268778629)) (node (lf 33538124898341) (lf 9297861658262689251352) (lf 33538124898341) (lf 33538124898341)) (node (lf 1117012018962530456) (lf 116561118232640) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 68727731888189) (lf 74770817515528) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 14161191059) (lf 14161191059)) (node (lf 16376021140) (lf 116559508111388) (lf 16376021140) (lf 16376021140)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 891794094777991188) (lf 3350935) (lf 3350935))) (node (node (lf 1946378251) (lf 1116998271643877440) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 963870387090407478) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630956) (lf 6375833636) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3350935) (lf 8707836073776157229098) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3244411) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 94564442800144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929188018558074372242) (lf 7084369475098456277038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 134153237332036) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 11611226252) (lf 774702706307989528) (lf 11611226252) (lf 11611226252)) (node (lf 9224371956933029609626) (lf 117661971955790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 1044909887320522760) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537345173) (lf 864786796906020910) (lf 10537345173) (lf 10537345173)) (node (lf 16711606441) (lf 819740901605031964) (lf 16711606441) (lf 16711606441)) (node (lf 6778560549) (lf 1044909887320743944) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 990885382684229668) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025429) (lf 14228676704) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 1135012670488936512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960527) (lf 127556167467044) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 990902974870536252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 138551552344099) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 102261024309264) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098997070630109332) (lf 1116988373153480750) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872528070710125199448) (lf 990902975072010314) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 954868684319883288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353181) (lf 1117012568583372890) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 8560036924712169029644) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 116561320263734) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232283) (lf 1117009266290393116) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577781927) (lf 1004418175020449804) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 127550328700964) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 10939662432) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564253833) (lf 1135026964140097626) (lf 14564253833) (lf 14564253833)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 1062968266563715140) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 105557613084688) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 117655261069328) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798001593970114710) (lf 981901279482298426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114248065300118170422165562) (lf 1062970465587028060) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 18143082815497) (lf 107214062026798) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439284424723) (lf 963853889584152600) (lf 32439284424723) (lf 32439284424723)) (node (lf 876645) (lf 1117012562409160794) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8707908114877520871436) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330573015638421454868) (lf 102265520914490) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570860077) (lf 94569274916908) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117020816129425576) (lf 122605479165972) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162419) (lf 1044956066809085988) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 837753097467133968) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 9150404810258172526636) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 1004423675128807474) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 3228021) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 14228455440) (lf 12953329821) (lf 12953329821)) (node (lf 50033618214931) (lf 116559776186412) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 118760074313796) (lf 16980549861) (lf 16980549861))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 837761899868667928) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398278171) (lf 963875879816708160) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 1044909887320260616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 92369446633500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990819) (lf 1004393985495842824) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1062930883168206868) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 117660831105102) (lf 6107389979) (lf 6107389979)) (node (lf 140750441922720) (lf 1116992774421282870) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314358828) (lf 108864469516324) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506497) (lf 972875381952970802) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 819750793317302288) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704738771155) (lf 954868685796278318) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 1004413780866187334) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 878297595318222876) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303820) (lf 7895990173451506008088) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555816989) (lf 117654187327566) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910172) (lf 666609715228344332) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 10537312389) (lf 10537312389)) (node (lf 2040001) (lf 837755300114546716) (lf 2040001) (lf 2040001)) (node (lf 134156258181349) (lf 1099000913752653832) (lf 134156258181349) (lf 134156258181349)) (node (lf 3522841) (lf 1044932977064558628) (lf 3522841) (lf 3522841))) (node (node (lf 33537050976269) (lf 138552693776508) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 117661972627542) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 129757338239012) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 1062977062656868412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 11275624464) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 981890277923356688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48934106587207) (lf 963870382258569270) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114409) (lf 1098989367538212938) (lf 16712114409) (lf 16712114409))) (node (node (lf 1171471) (lf 107212853477404) (lf 1171471) (lf 1171471)) (node (lf 7583686701) (lf 9150449835259330035736) (lf 7583686701) (lf 7583686701)) (node (lf 778331) (lf 138552693194848) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8707628891700623392780) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 100066497790006) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 9150548916650155622428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642343) (lf 1044957718492545036) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 990900775847247908) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 138551552344160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1908873) (lf 136350717116528) (lf 1908873) (lf 1908873)) (node (lf 8255332435) (lf 122606955561002) (lf 8255332435) (lf 8255332435)) (node (lf 3539291) (lf 1098999263142838340) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 7516979216) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882073) (lf 963872581281824826) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 107215269986368) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 981868288093667352) (lf 12550856883) (lf 12550856883)) (node (lf 942187) (lf 1135043453861691488) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 972858889278357524) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893333) (lf 1116994973108994106) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 94569275195436) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449960523) (lf 1004421474092253204) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 1099005860212703268) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 981868287690473488) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 837764096207568940) (lf 1663117) (lf 1663117)) (node (lf 13724936103172250681444) (lf 14965833788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 136350717116432) (lf 319523) (lf 319523)) (node (lf 120410953392339) (lf 963864885774172204) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 122610311200836) (lf 2023543) (lf 2023543))) (node (node (lf 5033287691) (lf 107212584894488) (lf 5033287691) (lf 5033287691)) (node (lf 7315234853) (lf 963862689435271192) (lf 7315234853) (lf 7315234853)) (node (lf 67626072694811) (lf 981890278326222912) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 8707628889501600137224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944596496389) (lf 94568939520044) (lf 15944596496389) (lf 15944596496389)) (node (lf 16577388711) (lf 6862963500321660567580) (lf 16577388711) (lf 16577388711)) (node (lf 7852597349) (lf 105012487815176) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 8560262109091584475156) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 13087146062) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 102265856458810) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 115461539381284) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 8117540267814424346674) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 963865983540641808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134704470319253) (lf 9150449847353957941294) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393817) (lf 1004423676470984774) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9887580933094851559428) (lf 878304192388087836) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567305453124927516) (lf 136347495694414) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056887) (lf 76969840771084) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 107214061568046) (lf 1237015) (lf 1237015)) (node (lf 12953395353) (lf 864776896805077020) (lf 12953395353) (lf 12953395353)) (node (lf 7047274567) (lf 122604942032908) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 111055640952868) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 117660831318102) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504384708614) (lf 136353670299768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211049) (lf 1004400584578973734) (lf 7584211049) (lf 7584211049)) (node (lf 3227987) (lf 990902974870536260) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617368583) (lf 107213926793232) (lf 2617368583) (lf 2617368583)) (node (lf 15637749927) (lf 1135012667535654928) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215151174) (lf 1135007169977909302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360920) (lf 1062972121699680338) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5301723143) (lf 1116999920441557020) (lf 5301723143) (lf 5301723143)) (node (lf 4362444817) (lf 1116976278525296664) (lf 4362444817) (lf 4362444817)) (node (lf 1827031) (lf 981902374027870294) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 972854491232108556) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 1135014320695902262) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 85769423945756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1621357445551800420) (lf 1099000914021089292) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326247) (lf 990902974870536228) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 138551552344176) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 7084333445201925619756) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 9003056061838852423768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 13087014928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 138546787516432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564384981) (lf 102262098362426) (lf 14564384981) (lf 14564384981)) (node (lf 16846250171) (lf 630578718649188360) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 119859855032410) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 1134990677303361560) (lf 16308986035) (lf 16308986035)) (node (lf 1892581) (lf 14965792804) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7969759133148945661972) (lf 3162371) (lf 3162371))) (node (node (lf 10268876937) (lf 107215269249088) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 837765199477293102) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 105014500835364) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 1062940778772791334) (lf 3506487) (lf 3506487))) (node (node (lf 1318945) (lf 1134990677302771728) (lf 1318945) (lf 1318945)) (node (lf 1810573) (lf 7896071249239915102252) (lf 1810573) (lf 1810573)) (node (lf 1675407239156768868) (lf 122610311200828) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 864785690750451728) (lf 1400995) (lf 1400995)) (node (lf 120410953375891) (lf 1135001672419639340) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 129749620391999) (lf 7986896951) (lf 7986896951))) (node (node (lf 9597722763) (lf 981891931351760920) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 1116985076766146584) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410684874907) (lf 1135012667535917120) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852565098911132447113276) (lf 1062924286098374664) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1243008891726479364) (lf 1116987276527599660) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499289) (lf 6862972507520915324956) (lf 1499289) (lf 1499289)) (node (lf 7315693637) (lf 1004413776705437704) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 1044926379994693668) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 119860995842138) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 116561118822464) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 122610042732580) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342661) (lf 127550328700988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 107212584542232) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 1135002771930857488) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206549) (lf 963865985285799982) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621024345) (lf 1099000917913403462) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9887652997286160605188) (lf 107212853329948) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 954865385784950808) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353243) (lf 1117010369560117334) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 990868890009763852) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 878304194132918326) (lf 5838659603) (lf 5838659603)) (node (lf 1116998272919339160) (lf 1116978477548552220) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16577798375) (lf 105012756250636) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 129749620326436) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663780156267462668) (lf 119857707090010) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1777863) (lf 1117010366607327318) (lf 1777863) (lf 1777863)) (node (lf 8657969257) (lf 1004418176765280294) (lf 8657969257) (lf 8657969257)) (node (lf 3424599) (lf 972892974139195460) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 102265520603152) (lf 10134560903) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 14227996688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061571270) (lf 864793390553235514) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 1062968266563772504) (lf 8389615675) (lf 8389615675))) (node (node (lf 95667109314694) (lf 94569275613228) (lf 95667109314694) (lf 95667109314694)) (node (lf 1369129474180087824) (lf 116558434009112) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 106390194929471084095537184) (lf 1135024762163822678) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 1098955282677530636) (lf 8658067577) (lf 8658067577))) (node (node (lf 48929945329673) (lf 116560716128314) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026797) (lf 783720904437121068) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257833) (lf 1004400583371014164) (lf 15638257833) (lf 15638257833)) (node (lf 3326251) (lf 990910671452045348) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 92369177477136) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 819749695416352812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243)) (lf 3473761))) (node (node (node (lf 1188963496839159812) (lf 138549404860432) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3020251173) (lf 7895909108658213191704) (lf 3020251173) (lf 3020251173)) (node (lf 14564384921) (lf 9298276008120105762874) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 666607514057605128) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 11275206723) (lf 5570453523) (lf 5570453523)) (node (lf 1466517) (lf 819747501627588636) (lf 1466517) (lf 1466517)) (node (lf 1876131) (lf 122608834625599) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 909808493555843092) (lf 3285391) (lf 3285391))) (node (node (lf 14563877001) (lf 105564055797824) (lf 14563877001) (lf 14563877001)) (node (lf 516143) (lf 95668786823214) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 105015306240036) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 972870983906459690) (lf 3440955) (lf 3440955))) (node (node (lf 6509830173) (lf 864776894657298448) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 9150449846254446313516) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 108864469516356) (lf 16980549875) (lf 16980549875)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 102265856147472) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 963886880033259564) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 122609103093828) (lf 16712114405) (lf 16712114405))) (node (node (lf 11342520453) (lf 774708756306296856) (lf 11342520453) (lf 11342520453)) (node (lf 24741897609229) (lf 774711505085366296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 116561118363712) (lf 1794139) (lf 1794139)) (node (lf 70926889558109) (lf 74771354386440) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013723795) (lf 878301994438541356) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 963862689703706652) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 105012487553032) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 972858889278619668) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 981884785599922230) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 14965768228) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375425) (lf 8707854088174666743850) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 1315106069256880132) (lf 94565516541968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 819750797209681966) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 134148203995204) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 1134996726496591896) (lf 11476885643) (lf 11476885643)) (node (lf 15839109290) (lf 9150359763266782461976) (lf 15839109290) (lf 15839109290)) (node (lf 9224371956382669815962) (lf 14227865678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 1062924286098440200) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108525703317) (lf 878307492130979886) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711606425) (lf 7084387479601361141788) (lf 16711606425) (lf 16711606425)) (node (lf 15906709733) (lf 1062954524547579912) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 1062942977795899428) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 14227996707) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 117659019165774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960495) (lf 127558314950692) (lf 7449960495) (lf 7449960495)) (node (lf 3260747) (lf 972892974139195452) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 107212584452112) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427527) (lf 105558351282192) (lf 127005338427527) (lf 127005338427527)) (node (lf 1098999269653364884) (lf 1135002771931398190) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130805) (lf 1004423676739420234) (lf 16712130805) (lf 16712130805))) (node (node (lf 11610988677) (lf 981874339434151964) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664227982) (lf 7896071238244798824472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135028616763703452) (lf 1135026967092887642) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 8707610877302113878028) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 963877534855512118) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949019) (lf 1135023664799907868) (lf 67623924949019) (lf 67623924949019)) (node (lf 15503777959) (lf 1004421473555382284) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 129749620391972) (lf 3309861) (lf 3309861))) (node (node (lf 720662262378037388) (lf 13087146080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637995657) (lf 11275206752) (lf 15637995657) (lf 15637995657)) (node (lf 7852679219) (lf 860285396771553322) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 1098997064119550020) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 107215269134352) (lf 11208417415) (lf 11208417415)) (node (lf 96218878664843) (lf 1117010363385823248) (lf 96218878664843) (lf 96218878664843)) (node (lf 1777753) (lf 116560715579450) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 1062972122370768988) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140957193) (lf 107214598897718) (lf 1140957193) (lf 1140957193)) (node (lf 11289668611578869858322) (lf 963853890657894424) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942181) (lf 1135026961187078234) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 81367887282196) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330573015638421454856) (lf 107214866743354) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 68723570860061) (lf 116559776645164) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 1004411578487455764) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 1062970465587003428) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 864774695634010128) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 9297978762848117375020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 1062954527366152242) (lf 2007157) (lf 2007157)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 12953329817) (lf 117659019165712) (lf 12953329817) (lf 12953329817)) (node (lf 12470512453668972421186) (lf 1117009267364134956) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549845) (lf 122610042732612) (lf 16980549845) (lf 16980549845))) (node (node (lf 2885787659) (lf 837759151089598488) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 864783497632940056) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626206978123) (lf 963875880890449984) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 1062924286098178056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 107213927071788) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503480342) (lf 1116985077034582044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8929278100447367282850) (lf 860285394489851912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 7969903248337021779988) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 10939531342) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1135007172930797622) (lf 1597507) (lf 1597507)) (node (lf 16980484331) (lf 122608834625572) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 972875381953036338) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 837765192095219728) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311307530389) (lf 7896071250339426730030) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150697582724241866934) (lf 1004418178912763974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559941) (lf 819744752848519196) (lf 15944059559941) (lf 15944059559941)) (node (lf 15839109260) (lf 783709904489005080) (lf 15839109260) (lf 15839109260)) (node (lf 68725718605853) (lf 1117010363385823310) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 7969660049559096819724) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14295474325) (lf 981891932828155950) (lf 14295474325) (lf 14295474325)) (node (lf 1384601) (lf 9150422815860589019164) (lf 1384601) (lf 1384601)) (node (lf 1892455) (lf 1004384090159480844) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1062947375842476068) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 119860995883098) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 134153237332004) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 972886377069330500) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1543577607) (lf 13087604752) (lf 1543577607) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 105559559241744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48934106587159) (lf 963870383332311094) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114393) (lf 1099000918181838922) (lf 16712114393) (lf 16712114393))) (node (node (lf 3154255887) (lf 89620667564060) (lf 3154255887) (lf 3154255887)) (node (lf 4362461201) (lf 9298023787849274884120) (lf 4362461201) (lf 4362461201)) (node (lf 778327) (lf 136353669906544) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 76970377838604) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 107214598438966) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 9298122869240100470812) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 1062954524816015372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 1044943972181000228) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 136347495825443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143113) (lf 138549740404848) (lf 15638143113) (lf 15638143113)) (node (lf 8255332403) (lf 1004421475568648234) (lf 8255332403) (lf 8255332403)) (node (lf 3178845) (lf 1062977062656868420) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122313) (lf 119857706909712) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 136347495694352) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769369) (lf 9150548933142830039098) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 13087604814) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9150566928849641881624) (lf 12282388627) (lf 12282388627)) (node (lf 876611) (lf 1135043453861691504) (lf 876611) (lf 876611)) (node (lf 8657838145) (lf 990873288056274964) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893321) (lf 1116999922454822970) (lf 10268893321) (lf 10268893321)) (node (lf 68723570745373) (lf 1116987276863143980) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255266891) (lf 1004423673115541524) (lf 8255266891) (lf 8255266891)) (node (lf 3326259) (lf 1099008059235991588) (lf 3326259) (lf 3326259))) (node (node (lf 1826967) (lf 83569326358544) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 9297996777246626889772) (lf 14832722061) (lf 14832722061)) (node (lf 1675407239156768882) (lf 111063492804668) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 138549740404752) (lf 352291) (lf 352291)) (node (lf 133605092925651) (lf 9150548925446248644652) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 127556167467076) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885902347) (lf 116561320017944) (lf 2885902347) (lf 2885902347)) (node (lf 4094009357) (lf 981877087944785944) (lf 4094009357) (lf 4094009357)) (node (lf 67626072629275) (lf 981890279399964736) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 801715505026449416) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182728842672787832836) (lf 107213927219244) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 954857689471877148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 74773166587912) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8707836061681529323540) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 136352529055822) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 102265856589882) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 122609640030244) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 108856349327420) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 95663954444304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134705007239381) (lf 9298023799943902789678) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926621122665) (lf 1044943972181205062) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887652990688889487364) (lf 864780749122306076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 7896026202248525037592) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832853205) (lf 981902380738756694) (lf 14832853205) (lf 14832853205)) (node (lf 1056831) (lf 76970377641996) (lf 1056831) (lf 1056831))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 3691192343) (lf 3691192343)) (node (lf 16711688361) (lf 864776897878818844) (lf 16711688361) (lf 16711688361)) (node (lf 7047274535) (lf 860280996711710732) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 118753161871396) (lf 3359007) (lf 3359007))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503909063) (lf 138552693555324) (lf 15503909063) (lf 15503909063)) (node (lf 70926084186217) (lf 105014501081126) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277139) (lf 1044946171204288580) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764917767) (lf 95668450738192) (lf 4764917767) (lf 4764917767)) (node (lf 15637749897) (lf 6443089936) (lf 15637749897) (lf 15637749897)) (node (lf 103367511432038939215151126) (lf 954868686601584698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1099000918718709842) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 5301985295) (lf 5301985295)) (node (lf 7583834157) (lf 963886878691082264) (lf 7583834157) (lf 7583834157)) (node (lf 70925010313249) (lf 9150566962934502342742) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958079) (lf 990868890010025996) (lf 1958079) (lf 1958079))) (node (node (lf 13745439023113) (lf 864793393975787578) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 1134992876326617116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361843598311524) (lf 105013292859412) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 1044946171204288548) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 1135043456478969976) (lf 778267) (lf 778267)) (node (lf 50033081278475) (lf 783720900679024684) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 122607492366386) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 9003074076237361938520) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188959098322862084) (lf 10939662352) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 756690509505986584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043093) (lf 1116994970223116346) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846119099) (lf 630578719186059272) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570224147) (lf 13087604832) (lf 5570224147) (lf 5570224147)) (node (lf 16308920467) (lf 1116976278525575192) (lf 16308920467) (lf 16308920467)) (node (lf 1925349) (lf 122606687084582) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8117333085738890510356) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 116561320345664) (lf 119307280490633) (lf 119307280490633)) (node (lf 532543) (lf 864786797241565230) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 122606686879780) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 972868784883269670) (lf 3522871) (lf 3522871))) (node (node (lf 2214830105) (lf 92369445945360) (lf 2214830105) (lf 2214830105)) (node (lf 1941645) (lf 8043645201829859950636) (lf 1941645) (lf 1941645)) (node (lf 136905641320661) (lf 129755190755388) (lf 136905641320661) (lf 136905641320661)) (lf 3506539)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 94563234840592) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 1116987273641852972) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 129755190755396) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403029131) (lf 89620398997528) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 1134999475275661336) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029675210) (lf 1116998268758130752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 909801896486141960) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268876947) (lf 1116999921515298860) (lf 10268876947) (lf 10268876947)) (node (lf 2039991) (lf 7084333436405832597532) (lf 2039991) (lf 2039991)) (node (lf 7315693605) (lf 1004418174752014344) (lf 7315693605) (lf 7315693605)) (node (lf 3227925) (lf 1062940778772611108) (lf 3227925) (lf 3227925))) (node (node (lf 14698373275) (lf 119860996104282) (lf 14698373275) (lf 14698373275)) (node (lf 178127595151426) (lf 105564391342144) (lf 178127595151426) (lf 178127595151426)) (node (lf 1957999) (lf 120959097602084) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 129749620391996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 107212852977692) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 864791188308672528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1098999269854716114) (lf 9150548926545760272430) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710259515480) (lf 1004418179181199434) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 95118293049483) (lf 116559172567068) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 7896044216647034552344) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353237) (lf 1135024768069632086) (lf 16980353237) (lf 16980353237)) (node (lf 2105591) (lf 1044912086343516172) (lf 2105591) (lf 2105591))) (node (node (lf 5838659591) (lf 864791194952532022) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 981901277469032476) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 76972189843468) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 134148203708452) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736230924) (lf 119859854573658) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1908935) (lf 1135024765116842070) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242088) (lf 1004421475300212774) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 1062964968028782660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 107214866432016) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 136353669906448) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8191327264458147414166) (lf 9150449853951027707962) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332443) (lf 1062972122102333528) (lf 8255332443) (lf 8255332443))) (node (node (lf 9346855575561) (lf 94569274826796) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155863667130412) (lf 1117009266021957656) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12987084341976450695200) (lf 1117010363386036310) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 8560181039900245147660) (lf 8658067569) (lf 8658067569))) (node (node (lf 48930482233353) (lf 116561320296506) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738222026781) (lf 819749701456150572) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016101) (lf 81368088805396) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 1044953867785797668) (lf 3211569) (lf 3211569))) (node (node (lf 1319055) (lf 774702701744422928) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 954863188103839788) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 1004413779524010034) (lf 16846315731) (lf 16846315731)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 138551552344080) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009387) (lf 8043483061248158040088) (lf 4094009387) (lf 4094009387)) (node (lf 136903762043033) (lf 105560633098304) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732084829) (lf 666607515668217864) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10134659219) (lf 13087604848) (lf 10134659219) (lf 10134659219)) (node (lf 2007219) (lf 837761900137103388) (lf 2007219) (lf 2007219)) (node (lf 1925351) (lf 122609103093823) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 945837291111677972) (lf 3293443) (lf 3293443))) (node (node (lf 7969714099905612644488) (lf 107215269396544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581247) (lf 1116988376374771758) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 122607492284452) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 1062942977796046890) (lf 3506491) (lf 3506491))) (node (node (lf 2214797329) (lf 85769423388688) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 9298023798844391161900) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662549) (lf 108858027065412) (lf 16443662549) (lf 16443662549)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p26122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f423d2c8150f491d8640a87608e232054388475f90461d7a3f2c8210fc91bd641086f48f6720843d946bb906e1aea3fbc83b0d751fae41c86ba8fd320d435d47e790621aea332c8250cc915ce3fb857289e71f9c27947e58fca13ca39ec7eb09e51cee3f484f283b31cec0ec47398e7a076239bc73903b11c0e39b81d880271c0c00946ff8dfe004a37cc6f900251bd637a8012869b0de41a6434986f20d221a5c37906951266266849888ab133c22a4457899e115a22cc4cf08b1100e268840288031344200440789a2101a1eec39507b90f861ca83e087b70e541ed4413872e104a26ec4cb09b9136626584d889b7132c26d50a18412428284bc381212d420610d9080a0c31354830507d870241f2845c39d211540f62a3903ca18b081c825505d8ae24172821c5e3208540261c89008a187147c114502d872640b27fcc3811ff10b0e1c282c284e308741384275843a09d2139c21d04e5127e269849e87cf0e6c1f3431787060c5a1adc38106b50d561c0835486a70e041a9424f8436093a125c21b0495094610d825084ef087413b4429873a10a2211c39d0845092610d824888cb1354232446389aa118a230c4d508c13f8e1c08fe285f7087c17d4279843a09e21ddc3990775109e1ce842688bb135422e445f89aa117a253c4d3094d128e26984a28943134c25044a589a61292852c3992149427e23e909e88430e74210506f843a41ba860c20d209d401626a90048627086c18950bf901217c285ec16521771f6c394c81b0e510b16124824f0a860b1285cc03f074d42de08e9055074d42d607a83a48f7f1f843df477390361dca859c26506a542c60c981c6a15f17c4856c3a70f362042855c0f3074942a6106838ca14f083c1c6502580be4092852c06b0a8e0eea851c0db01b200b2850c4cb0dde1372212c39d0849427e0a4908ca13b07ec1af909b830e06e239ac7910e69426684c8a0105ae284a84cc2d505b62db284bc66d06a94256137835489c3132c2704e83831e00b273cc7db1033206c40c4e759cea39c673c81b1036639c273cce83035a39e273fc5410ac939d673f8e75035e3a6a849c05f008a022a848c6bf0d8e1a9a1d2c391007e046c82a83a4884b178c212508f873a111205fc191017e071a846c4d50c520edc2314425821e10921abc38106ad1d762b5808f09e609843f587850eb9422e0828426a1130074011808aa10f011409990858042022a841c4d50909420602f824e8843134c26a8420a0ff15142a186d885d308641744c3585a630d283ec66d06ad41ee1ce8424a0f314d4029855700f241de3f9870b8faa1c2a83ac21b0a82092a1acc38106b141ce1c0866d06b141c60c981cca0df15f40548276858f0e14163506d8a2e155a835c2c320d316bc2d6850ea0cf0eec1e850658a2e0e92831c6df0d3141860a48460874700ec1d1505f83b607940bf505d842e026c131479b8faa1e6a82dcfff02351c8e3ea8722a0b30e440d7900920af40bc82ac79d0e4b1e14392467989fe140433c4fe58a8e3f92829c5270a8219a2828c6f10d59413e378838ca09b1b8c1c4504b89961bac26f504987220e8e28e83a29feb146c7fa5047873213541dd46518c92194436c5045813609823b2c8210ec93d267a485230a3e3f427a4cf470a363d22821c10f08510c361bd830ca0831c243ca503f806a0e8a81ec3111fc940ee2358ae0a07300b40c781f2a06f1f64398c82b0e6139ee2378e7a8cd319a4333850e849b086c1264fe584363f9281ac5290c9a1592819c189093540c63c687df8fc21f7a0e8c04701fe00b20e7c1cf03b6074280cc4f32032162a817c0f30239089e28c8226a05b14e402c83b48a0b029c282850309fe09e40cb802ca0570894814c077204f1d04384c8230e11409603583d0a0471ff43a150218426089a80fc68d0b15407637b8792a03709f4112439f87220e7a80cc7f910421f9280bc5b90b0d08a61098039045140562b48586874f0e441d35013819607040e181f2a0230e8c2c5900f8f2e1ff640a87fca01b1a3c2f9500b8b72155237ec6fd101e17ca114c2a104511e8e3d188210f254026290803f074d401e07a811ca00b18b40a88460a00707f40ec84dd0e6e20cc3eb5001823a3ffe3a2872190061c827fec72b0fc2207273dc37b026e186c18786430ee220cc40b458d8b1a0a541498e7a8b1b39cc14d8e8e8b13028406543138a8209541898067049d13962c684e50b113fee2b4858a9ff319d41aa4ff789d2155207fc10101fe07ca3a5cff70e951d561c282c48d630a3479246af8d5e1af435847058e0a1d523d0c7d50f411e7e41087a28def1bdc3cf4ff790421fb23abc8210ead3fd6347858a9fe705240f947b78dfa1eda7f8c53507651fbe2ab86fb8df61fba7f7c55709d617b23b5c6fd0ed51d9e3d288150f691d363a688230ecd1ea6411874c85830e1416047018e021ea27f6c6e50c7d3fae410874a8eb320543ac4fe98a6e155a38dc7dd100e1c6a7f3c14b029e00b20a1c145028600b21c6c37f07193f96035824e9fc708341c648278ef220cc4134ecd852a0a4c13e8ecc9fc33d8414d8eba9fbf07740f281cc9fbb077c0f381cc844b084c11249358d8a1af40c98356924f24d44c1886705a6249a49acfdd126a0b3c43c4fdd85a20b6c42c4fdb85a20b6c51d43a187220e827ecc2090711) (q (ReplayFast.packedGroup 6 0x1d2481051e78a4a46aa1d7c535075d479604d857107c1478e04880baa3c3170417551df8c7617c28eec7750e5605928edc5d70c2547661c0838323af043c2f182faa3ab1ff42c251d3a1861d0c3fe851f0b0d20de2e38836a3930e041c291c8a3a30e041c290f8a39f144c80b51cda202089a8e5c79b074d47260508270a38f046c7ff8226a38b14d402983b4a38700f48e0c11b237f3ffc81051bd8a6a41b28ddc5d101fa10428dcc225236f17c44018744a36b171c2f851b387060e148d8c05f0491462e236918aa35f0de432e87e6a297077c0f3914aa35b1dc43c351ab8082438e1cf90e3044946a610e821b0585445e20f84648bc3178488b51a78cba1a6a89ac02d214644d28d2c03d0441468e2fd860b20d131663aa82c704d208f42874a4398b61304593860918be12a42f386e7097e12dc6308c5906de196c5f48a4318ba43143ec880f0d2a15fc8d0c3f5055d446606b911889e71edc279514f840e03448a784e0a33f01e48ced0272041466e028803500f241041d0519982721b9c8cbc203232b059439487db09c1464e0cf86770945419637090648693061c32e8348a3231b8425584de861f18840a0830e9fc70b1c87586c11fc5463e1b7836717d9463625881baa31704e430c84568efb1dcc3be518985c6461e2f38304a30b12c45db51838a4a0e9a8c0c4e122f61dde3bb87e283a3028410e81d0a2ff12bc66650cd83fa062425690cd09b945f65f1917b826e186c187517985360a5475f51779ed60a4c7724fe188da32e2757c1b103663aba0eac61922d620743ef87bf09c2075422b4ee39fc20a541498ee2a2eb16843f3517382a21192878c20321e145c62558a84a2df196c86b516d8406059a8b5c6190c7d2f8609b813917c1458e09b9162a2d3063c0e35167821a04240f95165882a11728b1c6e7040611bc878516183260d62062c0c5025a073a89fc141227d1dee3bd8788a2bf02842bc8274a2bb064c83e515b81b6090c16351598086032a8abc41508c14556265846b0272414c270515380a208da8a8c2c103da0c5a89dd13b0371453e202914d8f5a1f728a5c0c9038d45260a88462a28f0b645b7506589ba419434c51458eee1fda86bc6e121ad450e85182c6a2830e741cd84a0a27f1884186513d8e721ec289dc7330efd44e63948736a26f011c065513584ce1d52899c415200944c638b879ca25f1e741d3512d8df61e52895d04d011544a683284dca24f1ef43ed47c78f8e1f62892c7330f19440687183a6a1ff4404132838d03b6077c87f512383be0e32890c7bb0fae138287dc18721f5447e0c78191005943ee1b390faa17706540e6416989c242ec0b4511d8d7e1b1c356511b8c4a1b6288cc5ab0809445e2ee86d8a22b083483851138aae444637d8740a21f1b04163510d8f1a442e3ef84e0a21319d41ac51078dea1cfc112507384ca437c0f390728b530d9c2d4510589621b8426f51038de2429a880c2650d7a1b041ac81e721bd43fe86f86c906b143f60c390fb8cba0d2a87cc57904e53fce26a8ff2a1ef203c3c450f58fd21ef422c50f38afe0fea878c4e12176059a835c6eb20d64312877c06f21db08ac12c50eb85820b1c2d68276a1d31494873c04121cb0e7c81090e38e921e72864c3892192059a870c677094d16a632e818706f212c437081fd09961f5c3ec87790e62203c1a58349037206ec34d86992022023c2b585c701e6161c3fc87570eca1f9413082e90c3e16a43f350df84ca1d5286ec19f09491cd639a882ea1b7096c15450d983be07b40bf50d7a0d6137a86ac5a10809126e32d849aa1a7147c15090c32046162a867c1fd219d43460cf86770949433e86290cda06e06ea865d03109bd4326395878ca18f1edc3cc50b38cb6126284ac0d10e0541ae34d9065901e1f6282cc3a70f361cea829c7030fad413602d805d03e541162938564a07f07643f55033803e022a815c521215d407e2938e7e902b196c40a501b8dc2404e25884dca0231a6428d869aa007011c809475d842e1d727f8c4cb20053fbe1c890109fb314547f742c584360b1241dc38520d520e6019902a906f148c80648358a36407a419c381216520c61c29094905700d483248298436414a412c3772099208e1c8903e904300fc82c481b8ae2411240ac4cd2065201e1c98ff0844f084c11347e1807e40ba3eac51920350b9e10c82e68443084c110425f842e097a131c21704c5098610b826089bf132c26f43af87260eba1dac39307690c3e1bd830e846f085411b4233842a08ca11ac215046908c610a823087bf0e541ef42238426088a12ec21704b90bae10c82ea8f970ddc7ec438986ee0e223c8c03f074110461cb841087630e4c1d843b387260eca207c397081d126e266849a880b134420247398f221ce23c7c7910f1d1e063c887808eef1e443bb472d8f221cb20ecc7e103b11cce3f087328f5f1f843d747858fc21f2a395c7e10e55004e3c280128ec71e143b147498f0a1d2238bc7850e2d1c363c2870c8edf1e143b746ff8faa1bfa38ac7d50e29201640388048f5b201c3d647bd90361ef2407c82b10511f1e41587c68ef720ac3bd47e790661f9a381c8330e051f1641987c48f7720cc3dd47ab90661eaa3bcc8330ef11dc641987709007200c40747d390061f4a3e1c8030f851e0e40187828ccb205433247d1902a) (ReplayFast.packedGroup 6 0x31cc63c84ad16611d666c18d7d0ece355c1818daf0a42171c3ac8d79239214bc6ba827b1b52159c347880c8ed3200c3ff4759860636bc2e385211b060d043ac800501fa3654049838106fe1a446cf81c508662ca41b68c568eb30d042e382eb0ed21d943ac88090be619ec34786911b52367c0e28b2720ba0fc46c847679b0635f408883050eda068c01f80f3023a1c7439087650f321d9c6bc834105d6139c1d34767a39209ec3b3476f85d61dbc39e4be985662c7258ac2b304e11db66c1838106fe1db48e48d7906822c54593860f16520da462b4b2787020dfc5f48b3106d62c9a5f4c38106fe0da41b78c60962b0e041bf8beb162a2fa4307836d17dd1db60798d8304e20e041c2827b0ece35e41a0876d0ba236541598c2b163a10c40d88d9e8edb360c079827b0ece35e41a0803f05d61db43b487230eb2047482e81b11b220fbc6cf47678a5e35d46d485670a3a1d9a049d0ad0be5015610a809300aa004a8cfc4f71b4b141c3094d8d8ace162a382c7050f39341e8e58752948708cc27582e88ae3341c2b8919e8ecf00fc1c0837f074e1e743cb87250ffa04742c581b106da0d9c6cf8a4318ad15c668391e91a6247646ca8d890ece48846ab85711af214bc6c191f11b5115c66838d8923d234c43b392211aae0e041c182fb01da47646ca85c51b1a15c46d48da51b051d9e8ec8d950b8a141c6ba8d7923f636a490b857187f20fc46cf8d91013615c424484130ece0f8290bd22b05fa355a8fdc5071aea35e42b591d91b2a17146c1868f051a20362f9880d0ffa3fd28f8cda51b1b363440851e99a0e47a42908d88a3d3341c8cfc2ff1b5d341e68385250a460bfc7124d07a1ce341a880c3a7201b403c2c34de780a2467a6e9c3a7218e10426c6c79b2011341e17e8d3d1ac600f46c6827b044a1d0c3fe8d071b9614bc6ba8deb1c3e159c6e3c58b0d260fd47084da58b8a4032683c271007a363413d82250e7e1d5c10a825b1a0d3636138838506fe47246e5827d056628645ea82db17ad341e15982a71036341a409d1e9102535d61c083852421343e2e085f09a0f0fc4701452f87020e142bc921084e314bc683851904e200cc68782270e8e1e6c6d28d3d245a48e2687c52f04e200cc0378d070a3235d48f882270e8e1c2c3cd8da51b1a485a41ac56b106909c66ba8383070a09c46878dc724421404128805f2461371e297803d0082358a693c09109120f82687c52f1a0e440411342719a1e09c42978d070a32374c6ec83a70f3a1d2411287d51b8e0a546934dd384e214bc0208dd89a1f09c46ba838107060e1427f850704a2008402f82fb1a1d349e1388d7507020e0c1c28de71ba6349c13c805f004a47ea90ac7f50e92088a902c2232046161a6e8c6fb201509c62978d751ba2481413d8271242a09f469b5215852614ba902cdd1240a14bc6838519042635d48f88375242a01bc112873f0e8e1d0437b870b0f361bec6d28cfb1bfa34f46c683930a6a486491483b500ee155c0ff81390dea037c07c80fd0e721f048c55215a40a14bc6838519044a4814880c52f1a0e14643a3879b074e35d490a8d149ba348142978d070a3248dc8808dd0a473341c29785191ba308943a187fd07ee3742880d237240a14bc6838519044a14bc68385192201473628c91cca46f4814916852f1a0e14641d3879d0e92481429782271a0d48b66ba922d0a5d4816902852f008248da902d2050a5e00e402083f71a794816683852f0a32481411152318a5e00cc0208d14a40b14bc02087430ffa37462978d070a32387c80b856b0ad24812683cd070a5e48e40208e169a0f374491c852f04421d1c3cd92311a0d374691c8d750a5e09ec13e82711ba148c691c92229b4b14bc01983a69a0f0e9c70b4c3381ce02da297c52f1a0e48c46c4452f9b1235d461992391b4a16e42898383070a017c128852f0aaa48fe3f9923d8f360e7a619cda907ee341c698803b1b111c3e16582d518651c26387870900ed48ee2dc829b0b0d154e2dc8552a44f14d42aa520da41a1fea6c6cd1500a637f2683cd891aea48546834aab85a60b6c5554d07a47235d48f892231b4a3634683853500a6208c3ce87950e1a1bec03b8555244e16e41fb8da8a47335d41c1838504aa41d291bd22d1ae948d607a811aa4671a4c6db5231808200d4683522f8a0e09e2916c27b04fa09c46e5522b81e603d46be91d91b2948a60478091240b372c9028e02a44f039c6985225806a0e9c8208076a3db0abc152857904f109c61c08383070a09cc8f68270a447488c28c85171b11488e70b85251b4948861c0838302060bea90fc13922d648767fe8164a4370b6c1698c2ca42701049099020a433014c03c521781ce01da90ac2532365371e11287d504f647446e352138e821bec8de5211814209e2907c08f016d483637d8554a41713fc12852098e8e1e6c41152078e92089a902c381070a480e2be80a904f148063df87eaa3ff00cc11351fd8ae20f7a885d10b0ee947ee128850105f547e62378cd2a3bf14548ef51138a32444c1134a6f8a464082531c46d08de298a533ca6713e611ac53751f7a04e089283cc5150c7641e28fac4d101ae07628e3c0f3238d477e2e391dea3e71bfc3a351f187060e148f7c54700d609428f6c4ff23d7007c1284db78a3e08948118ffa9aeb36dc8748d74a3d3))) (q (q (ReplayFast.packedGroup 6 0x18ec857444f84c6113c204843f0796098c2278409087e0ef43e682631cd2145470a8d211c6a014c59fc0e72449113e227848b80763852227ce690f9a385459f84231ca6171422785151c8e02441ca84d3074e1e4c3ce87490fca122c6d18b51052630225a8c27b218d122e2118e53072a13545a883d51949113e26a85370a6a37048528e3484c7098c3e691e1089e122c70a803b0a2e10847298091074e1e4c3d990f3045e37d2879cb3f0842394c1ca8b5121e603f46fa50f38f66108472984110ba237d61808de496a3103437a8b511c6a11340298e5b079634825a8c4d5214a37041e080511a412cfe1098da293431c5c897448b889e0244210848b0912382c28b803b074e1e7438b89a1017606cc6f94b178af216724d0c2931b2d122e26980ab03c607ac24581cd167d122e05583fb084206cc8f48df51b0d113e2108e3f1c0e145c01d83a70f261ecc879844f045e2d42227ce47084238fc725803b0a2e0e9c3c9839709aa12342458b171972329c4d0840b081a034c2278e43077a38b429a83ab0fca1bd42d2808f0ae710143d78572889f329c26a8cb919fe1324227844d1c5a100c1e087b114b634740728738962f391c05581e303d612ac2568b17039a2d1a58bc0ab03c607ac2cd81cd1be2364c14e8b16a1e702ac87951f188da155a8f4c4d319823024258859b198d478621080ab03c607ac6b78d69039235ac70dc48923c2134c59f42638f9a098c6b78d691c3602446ac8039218e1d1c38a80bb23c306cc6b050c78a3200e41124e1b84c60a4c6ac4ddf891208ba2a8c6fb0aa12d461808dde96930d0482e4263886a1f341318d8b1b46365c6c9851700760e9c24487930f6608bc1808d7e84c71f3421a843b1bea02ac26a81e303d6134c0e682631c1e382c7038e151bda12240d98b490c122d42131c0390a320e9c28c879d0e92098a6fac0390a320a746f68df51be637c424483a70f261ecc11783011bad3726863822e9b4f0e846e4879c8f9b386c3e6879d0e92369c0208e1b0a4a40823e6ce1b0f9a0e828ecd1d909aa32f42358ccaa3b313547f0c46f1fc143f602c853907651f862378cae8f9b01046d347c99cf2190a02ac5c70e4a14841c887e101e617cc2f881f70312173c17582e9095e12641b381370f921f343b987810e7245ec02a90fca39710bc21151bf89aa134c23691f8a2e7171c2f951718872420a8a9c139040611ac37090bd09b944b63d19048a20315a43da87b70f4a1e641f08003209142b628e839ea0f703b41d2505b80a21bd25a9c6fd0f312d462698b5108d22d4a41ac28f10693fa62698b47198e12b4666457d8a3a3fba229c7150e8e0892054c4d3015215f41f340d588a611441ff83fd207d034e06980d50de939de40c864295a72b4c2348ad495eb46fc08b4af189aa134c6d74a7f94fe2bd457684b115e12bd625684af15e9383630786cb0d861aaa6fbcdaf088d37be26a84d3095632da6d4c4d5197d046682a81189b3f0414214442389aa134c2114d4d9b3e36a46a644218bae1082211c10508453726392811c9b5f0e748214da98a2e0e9c3ce87491b512cc62aa8b3100ed36a68108d349b3f010469a4d958dc21a7a6c8cb471b1b12ac59f4d7d8cee067c1ac4abb86da0d9c55d4d798ad235d628e91008b9f173c32e82ea94ff29fc8b88a809aaf44b42aa4d4fa2ce10b483d4a6394c6299a69dc059046931ce14e8c728e271c843894d37882200341da4d31835a401a67dc66b093d31ce0d690010449318604880b6985706542534be98a6a014c1d94b158622093a521c53722a51ea629a85568f07154c11246f98f521be23b6d05b21851d6630686a88e7b18b48b945cb807200cc73b4585a18e0e9a2a9c7a90e8114be37784de87e30d9c2f94097856e025a1bac6e907120dce3b6863e86e30a541124097812e1d642b88d3d1ac600f46f583712042147c70f852f1b960a148d243719bd637646b180f3007a1cfc3a387410f661c8c37d811d023606c40aa8e1106e20c140798271086210dc7048e0d0ba210440ae846d1a2a095c9118fe91c2d0dc61c1837f067a182418243098a46171c81082e90eca1cfa119c3090e7e408427384e305d21d3411943099fd61d9452142e7962a372a15bd0e90eb108be07e822e84c70104112422f8ba2104a04bc759012e37ac69d80410a4a40843a3879b045e41246fb425fa3ea1faa117c0410a4a408439f852f1b921d5c138821504fa0acc40d83f11bdd025e3ac80971a7a0104292825f21c50236138821507020e14117822d0e7a1bd42b3808d04f1097e13d8285053e34dc8e88d4e812f1d642b890e91ac600f46ec8271060a025c1318e1f0a3e0a7c810873f0e821d5c37d825f1b9635d427b85070c2618c43268e170a6e154a12fc271068215ac159825e84c714bc2958dcb050a0d04079827107020e1415991a516ea1cfc198876523c2184a04bcd6304e20e040f081e9070a19ec04b8e1f0a5e1a946e58e1103960d040d88be8812f00f467d851f053e408439f87450e861d5c3b287830ffa025c6e58d8d1ae906a60ae8078812f03cc1388375068215ac12f826305d60dc41b982e70b0a0adc15a80970b96173c37681a9061240fa5f7c00f05d52fae3a3879b164d2cc61698234964f1494406c041074d1ffe2b5858a8edb1e3c40f47598ae236243ac8d308ecf) (ReplayFast.packedGroup 6 0x443e681ab04c610f47278e290b720a6c6bc42638b7215fc055829b055e30320d5c0110026098c14d8d930f9a144c07281ab0ad20e543e68513074e382c2f685c50b72405c3fc89a70fc906ae2b4809109a61e743cb87170355098e3e68011002610e41d9829b04c50ece28984e909de15a47038e430b720e8c31d85510f29098e00880130f9a144c07282631c7e381c1cb85b9201a0e8a131c6d10bce1b0c0088013087219543e680e5072a098c2898e0b0bda383c2e2863b202e16e43fc89cf0fc9098e2dc8d78846f0e5439f87470f360e9c7058e290bda17143f241c989a61d1c3a1871503571ff405d858b034619ec263413d8a6e014411a413b8a32089207dc37b0c361f9a07cc57904ed0396219842281bf14dc29a80579aee42946c7404b82f245c2009c0111ad2359401d87cd0a2e0e9c3cb87fd07e635c42b4923a802302ac3e684d503c607ac2648263002235bc6b48cf3039235cc1ca80910a2a359401d83a70f261e743ca8feb0f3e1c3438b86fb0026119c025805707c213c42b6856f01be359c85283c51ab6341402880e50dea41b403c8237027618cc31b870902c9037e6b98d6f1aca145401d83a70f261e7c04880ab03c607ac0e4846700ae0f842b7856d09e213b41ee804b0dee0e541ff80f901be0ed402983cb1a09037e28a803b074e1e4c1d580df0de903e66b780ab03c607ac0e48409088e386a06fc13d0a2a00ec1d387990fa6200c67984d50992134c6b5839d2086357407c80df0c3217c206fc4570f821ef439c87e90356135c25a40578096145401d83a70f32200c3c986f7072a33cc26a84c909a612242478d6b073a410c6ae82190b8e46d431986370fca15b41ea87eb0f7e037c22a845700ae0eca06fc4d5195a12b459d404b89aa14dc29a8d5b214a359a009cd731ade1f3436186d109a635b432a84490c76331466584ad1689004622782630f9a012c8e580110722145c01d801301be38fc72785c5074e1e4c07b87e50426364a07bc4d50a6e14d46dd90a51c59037e01d87cd0a2e0e448e584d5099202442068d011cae03dc41580df0f261e743ca86f71fd61e7c38687170df60f841ef80e5091e03ec71790a51b7a14dc0288a43046a466c2ab85550c36168c09b8637091503ee29a805307fa03ec1da440d8076349c093c7a3074d03de8e581268027113c131804b00221f348e584e9002638fc72b80910ada15bc07b81278796347a07bd1cb01ce03da07dc55700f218cc31b9201231503de06f803b0a2e0e9c3ce871701ca1e5437d8d01099202d40d3906d244a18cc31b804f207d037e28b804d01bd004e276844f04c6012c008803b0f9a145c26483a70f261e7437b87b30e2e049c67f8e4f0e5a34740098413001e003407b80fb081a1694072848d01bf037c912448da27a1012072c03b0356039405a440d97d21e9a009ccff0076145c1d387950df61e4c7f586f709d213542648661091a004c5f48e2d214a36ec0288a43046a466c2ab92250aaa186c2d181370c6e037c072903e8027198401d8517074e1e4c3d986f70f3a13c41c88701081a004c069808f0ae51c0638087a7877a38b2009c4d5081a1a1c0098e2d00a242946dd4573815615ca396c3cb009515ce2d283fb0afe15ca384c72d0fed1c0627684e91a6d1a1e20683ab0de9049e131844f0096004401d87cd239a049a207d2070f39049e131844f0096004401d87cd0a2e0e9c3c987b31bbe0bf46bf4011a396119c3e68e071c52382c28a85c5024e0f2c2f68011081e362a008c489072a349c3d387010f6e1cec00884128bdb135429b8535092336e48528e00881f33e43e686330c6e00e42e28d19081e481c3dc440f8ada13242b787eb0f7e1f7c244809109a6103c209800d027a03ec22c849109c2035465844918356039438480b4824f38a48e58e0b0b8a1f3428a8cf908ce13246c58213024e13a4113c5f10fde202a093c4890b8a14541ca8d270f4e1c0440187b70e7617b420784130a6214cc29a867f0d0e04f487a404b889e098c3e686c30da219540258e071c52383c31d82270fe636e409384911c1d049e29b82150c7614541ca84891c16108c65281270b821fc23f9ce291c1e18ec28a839509aa134c8528e010a6a12442448e0b073a410c2118ca51bb6049c2e082190fe31f9485f449189aa134c66b8ce508d605d4577448b8922123c81f42278f9a1b44361865509aa346401782271b7242941e842279c1e38a431d85150a6e01442ab87f30fe21c2c401807923b2122c21f404b84c6113c3e6851700760e9c3ce874900962cf431d82271b392cf601d8517074e1e5437d8b3d20d92bb626a8dbf214a38c2025c7cd009614dc29a8ad280971f34730803b0a2e0e9c3c9879f1c9e2d443ca86fb0f3a1c3437b839109aa134c8368caf194a1404025839d20860ea46f482190fca2bb46e28cb587a205d4129909295db0ea4269902d21fa11a423683d515da05d41e8404b9fd61f345698e3d208e0f040258b311a5932be73084d509a610fc72b8489198211a465b4b3d8a2e13ac29b853515a600ec8574ad389aa37148528e3c824f13541ea8cb5195e12b42358b3d024e2b4a652c4d509a6367a5a8c4d509a613b42e08d271b3e395a245c4d509a604146878428889f098c3e684d509a639a428a848b1c2a113c729839d2086472c6f28e5b0b8e)) (q (ReplayFast.packedGroup 6 0x35f24d3c0a1013a1d5244dc4df229a101a44cc5750a4e143a0a7c6d70d9e13540a7846300cb01940f94835863e0cc4125482b81e617b240fc53704691fd617e81ca8fe708040b247f1895a13723f7c8991136143a21cc46908711f0606885a1080d1ee605082768f6f1b0436486a68e5b062439647a783fa06e23d1c20723211cb60fe81ba89df0b5c16d8a2488731b9c8b544319c9e02a46ea44218b8e0ba20bbc6e7040644848c540a382ee0c241c980df0a96108428b8431000e0dc40d583b3087213bc6a38d9d1cbe39446f182130082174482c85670ad2028c72144ef8872152c21883710766001c2108517061213bc69c8d451a6a174407e844d0082374a277c4390a9610c41b883b3061206ac210851701be0fb487383931afe365c6d68d93043211342e880fd0ad213ba25ac44d237510e62a58439086310c425a84210a2e05dc39690ab1bc51cb625a842102ee145c57890b51ca1173607a80f31bc110c625a84210612145c01f83a70f261bdc06f8431076a00341d244318862004c21083090a2e00fc1d387950df6037c22685550b720fcc72a4431896a10c421085170b9a0224396907b0e011cb6210803f02ee145c1d387950df6044422080df09aa41b4384cbad08d22ec22e6c4b5084205dc1848517007e0e9c3ca86fb022213542e6870108822b5c56d846923791c0626a84d30c67175c21445cd896a108428b907a896b108428b803f074e1e5437d84b501be155225ac177096a108428b803f074e1e743a485b91cbe36741fb80091a8d12d621083090a2e00fc1d387950df612d423691bc896b13cc2188421061212d426a8253177112d628b803f074e1e5437d846f237910c60bb8309075210c2210c17706120ea42a583d10842135426984b51c16175c2148d8b01da006428c803d238213cc02f8700896b108407a8d8b0a3200f431984211b1612d4279805f0b9a1c060aa82530115173601e851901ea4702210c1771c1e0c2426a84d30a96001c1b881ab1a820ecc7118e0b089a108421e8e1507da381c24485b919a9108671184d50b7232ea0bbc54b02ee108471181ab02ee362c28c856d1c1603d401e85cd1a8218ce6398dec8bdb00f480090208b9b05dc21083f71c4510860bb8d8b01be0f2c2108d188aaf36445a044958f3a1d24004417787aa05dc69a830901be145c2a58007006e0e9c3ca86fb0aae1554372879d0e1a1e4c3d986f70bda03d423385e7099233d41e58d0b00a62fa490c83b5244a16840ab815b08a245ac0688817103e1ce43f384950b9a104a2f6c1770a2e15b42a58d45000e00dc1d3879d0e9200246cb45518f76205a0bbc3090aa205dc01f856d0a2e0e9c3ca86fb01be402c1fb8e5482ef145c26a854b06e2472c21d8d970082408490992090c62347c0bb84848aa3154418485170bda145c26a854b06e206ac21d8dad0082408490987470c621c2c242815502ee486469545ed807e03d41d3879d0e4a1d2408e85ed07f240842b945eda04236b22b9cda30362361a2a8c3090a2e037c2a5855106e200fc1d38dd10f29154628b90e70876154401a83cb1a15154628b80df074e1e743ca870d0df6155c31890830796055490c8d0a89e735dc28c8db921ca01046bb44ef89e6104225ac0431a81124626a864f02fa121222ac1c7098d0c2618480568863152c1e8405789aa015a184c551086200cc28c90210612113c1cb855108621d1c3cd882b09211086019851920160a543fa874902750c262a8843100661354269854b073a410c22a830915a610841d9842d06e2471c0ae8aec86131354269839d208611542b98551086247fc3a28803006613bc18487410df61cfc3b285c70a3212d406f84c90be217cc8e386370c6645ec2e787730fd216d42aa45738aa210c426a84d3073a410c22a91ff0e8a200c2e385190a960dc48e585f10c762bb2248c4d5092115b6216842089df03d407984ef089e178c22a448f9ffe123a2a8c3c109c513be26a84d301da03d4214844e89c7363c28c90e71c01135e888902088ab135422a44b589aa33f48528cf6891f00f408d448d8606110222acddd214a36d2227c4d51b7a4294717443986020dc2218c4d51a36429468640df81be10c402085ec8863138c81087470f3617b427183a6881b094c84043e79fd61c1a06fc4d501bd0f5628c90e6876710d42114371800e34bc1b883f71ae1028e26980a307cd0dc66ac87cd1aca146402083a70f3a1d241b843a39ad636bc6ae42379cde39a43498dfa8393392c2448e548357001c1fb80119a9a3502003c00707d6004207bc1b30175004e2188420802300446ac80130022001c05487cd1af60fa46d18d8b01ee36cc01d856b051e023c28984d31fde0e9c3c9879d0f661c5c18080bb1afe12bc258822f198210d46cb40f7872220d480783a2802736b4008c00707d6001c05487cd00121d0c3fe87470f360a4c01c8519074e388c6e6856b202d001e3e680110026001c28c803907e600243a3879b01ee0e9c71140f78f9a084c28c8039052600243a086fb0b7206ac07b8554835715a404880e5039210f411b4009807214641498224800f004400981ab07e61f3401d80e51c46382c289803b0012000c00384d51c0e17b42b485b90536405c3fc879f0fca0f842e2840b1c5210f465d426381fa0baa0d5c01103560fcc6d641ab8026) (ReplayFast.packedGroup 6 0xe243c5877322f608ac2b08258982711bc2368c12954f2a9c60d846b182d34c63a987a120592d7650082d316b915f601a857c94cf08245334c23a2f646b41c44c2180623a1a58dc20116352ffe05082c097cf2a8416d89de9453451c5144b63845608e48be4b1b88de299a58cca2105b62fca554d0a120621f2a533c6ef221a1f2a515d07700ed201602992248f732ff4388c2db14511a2601280ca8b7716ec16982d1143916ee5ea82db143102f60738dbe80071ee4001868881731f2427040038d921b0405e85291e760a6400180b917f60e3485481db163216ec6ab918e817314a479d80b90b77183461040b98d921b0433d836d1a62356c58c40038b760ca42dd80bd000614a479d82991e8a02e475f803b0e22201412983c11e3a3d3c02c85390c1a2ffc16882db07d208d47ab875313431c5463048058a523cec14c860d1d7e3a340738a2a8e233afc79d86c90d821ab47b281b31ae22c6a05cc3f5017a000c2948f3b05321b2436086ad017116ee05e80030a523cec14c8f450d921b045b886ad07ea3afc01d83e91ad63d5a001c5bb065216ec2948f3b0d263d947a28511100a094c1e08f1d1e9e0fd475f853900b20a644d08a1d05a20db411a80030e221d3a4d0c03b0a7201641698d9e900b14a479d86931eca0a647a285111d1a00d41fa83e91d7e3d5c07389a118c116ee2948f3b0d263d9414c86c10d9e20141c6820f03ba0fd475f8d6f1d1a0f041e58f5f08c62dac543846b16d102f636486c10d52299c14c8b63017a357461040bd8d921b043548a6716c60a642dd80bd066e0cd41c6832103ea35746118aa9183a2f9c2378dd109c135763478d5c817b1b2436086a914ce35e434780bc9bcb186c3214dd18fb6186c73b40bd85321b2436086a9017337445ff4003817a000c05c4d7996c635762b08f6c96c70a645b886930d1e3da47b683f5079a3b0c6b78e9094cf1b2436086a91e763cfc5338d7d0ac22d8c5e7868d07ea3ce2697c2d517412d8e16c8581142d299e2b08b7116da1a3479c86c10d9e20141c6820f065a07741fa83cd1d6a0f241df8e851e6e118c0738a6713be11bc512480594020b6c5b147fb9cf213823eec19306ad1a263dc86890a523daa344c7b90d1215847b546898d921b043548f3d0d121f743fd90a91af11f763608d2f1ab91a2636486c10d521ee47b78b6d1e7a167c5b88b6b14021a2434890c50b7f1f7440285be97af0b3c5eb4dd385ae0b645044dd185b628aa6e0c2bd0b6136fe01a8dbb80a204f41f380769b53120432a4bc38eca0baa3fdcbcf06d62e823fcc5c701e60baa3dcc54b09ee1b245e187f90ff60a641418d7d1e4202843dc852d04ea0af412c91591ab7064c6abc2ff06ad1fee3fc854b0a2235f479e83f51ab51fe65e1854b0ff61fe42dc852d1a9f183436486c11a62308419482ff17f60d5c1b681931631341e6ab83a68ff31fe42a585111d8236ec1f48f591e8e024401d8da91e3e096429b83c11ea201641d387930f3a1e547f587170df6207c6a780b690030164683881e8ff31fec27b86c90d820fd41f686ad1b7e16e46988c21067e1a4c7a18f550ad2473c3fc88010eae3fac3cd905d16a23c9474580a104a609d478d82b1103e0f0402c8f4c9b7f0fd46ddc7fb0a9614446adc52d1ece3d1c1818ef3007e0e9c82a8d5a9b5313dc27a82531d1e2d443c987570b620ac415e881b1e4d356e18182ff1de63cbc0d8902e8ff7152c3fd8f3d0b723ad46ad8f1904b23cc401d853709ee144427a85b107820ac479980591b3f341c11a4d5b84a63a140738a268ff714441f68f3d0b723cc479a8569239e20043fd879b0df62d4474282531e3214dc2aa4bc39ab62f0c6becd7d05320a5c7604d7d9d6a0a6c79e4d4d89ee13d46a64bc389ee1b2436083f507da1ab45e18d2f1aba35e65e7836f1619357616c8a1706de27da5e1c6c90d821ab479c8f3d0b720a0c79087b91a5e2f3c58684af21ba2f0a6adcd5b1ab935ae2b4857c9ab7356c2a58b6d0b7214b436083031d823bcc6b581ad15f535c618181ce9adf039c5004d6d801e02ea6b5d0a91ad342645b1442181e610826adc6c90d820fd43568d5b1ece34bc5b88afb09622daa6b3c2ff0a59357679e8d5b8b722db2698cc2117da34c41b090a917f52cc602887930f3a1e547f5870d0df62cc26a7c2d30aa9353615e824d003e09d269bc0f30b8e1dba3acc6c90d821d62698cb19231e3082697d099215234ae5d08a0905b22d8a693c51f24091db601c876c8adb15b46a74d2188da487a68ed1a9226931668348c5882d3080c0b441d588d207523aec20322a90a3e147875c967b189459e4c73807231ca68dc5132015343e255916e9a1b00f48e34d01a2f245da67fc1fd23192eb65d6884c913314ec44c47f183fa1fc2396c4ad0e5905de234817699fb00f48104cf98a2e42e267bc0371a6133ce01d83a699cb37bc6d44cd5895a45fa662c6e71cf509861478260827700cc09d45cb8082172a657c625222d0d261b3834897d307f488248318cea20c240dc21710351f2e37787ca92e30a8c8af48d797d232bc4b8835f11ad32be1b0836d11652fa64ab898706ce22da5d6c2cb11b92d4628b882284c3023c2b58260968b14841d34b3d8a1a142c7f3802d0772118a59dc62d22912bbe29d853d0db12bb6258906a9487186c18649cf84ca)))) (q (q (ReplayFast.packedGroup 6 0x432c3e54a1f993e2b2c64c87ed8dce1dd23d0c61908b11e0e19880030aa6149c12c834505ae0b6411c8a3f1c8e1b9416c82d70a4e09641158a4f0eea0cbc4f34775840616fa3afc6eb09c11c6609b81648cfb1bac26c43458aa6000c33e8331144e2fec1028c0301a2149c12c832f04722f8c60f861b17f61ba460184d106ee0af4364859f154a2d8c09b8c1b0eea1dcc0ec87e903020d1438c467d8662154c001852704b208e455387b90cfa0b6c372852704b208ac51282090b7e0cbc5f3467d8aa6000c29382590472149c12c822b065e2fe43dc8be708de19f238cc35917d919f65fc8aa104062a845fc8bdb17fa1bac8c045bfa2f611bc8854553859216ec51384d797ae2fea001c4fd00050cde515922685bf03fc0a942618dd616fc270422988de303a0c2c4e10fb61f5c3b987ab080e1fb46024183a27205920b3c6110a5905867fe816681d719f43f340038306000c16f80eb052a0a4c0c285611a023b340b0851107823b8413084d7244d058627b84f504b20af41648275064247aa075c18300060b7c0c28a2701d605820e9c46f0dce059c7fe863e81d7022455281ff09ee13d42d88c0305621e0c068806f0ac214442cf82530aa60cdc07582290e861d043fe86fb03a50cde38c87ab080e48549134261808200e476d41618006060c2b0825904560b7c0c284f70a2213d42d882b1047205846a741d38aaa13a42c34161870e0cd419b8160830b06142b084f70a2213d42d882b103a61e842dc8553057a1d7c114873f0e8e1d5c3cd82611cb51d7e8d58ed88aa714442a982290e7e3fac1e091ab1ef234ec7d845538a223b141e08edf0ebe154c69d47a183a613dc27a85b10f070ac42b0851104a61e0c01c82250e7e3fac1e091ab1f661e847e747838a223b9476383c11dc23b6c3c18e2e83a713dc27a81d30b611fb68bd8bdc8f4338bc7bd475f844a08a40208ed883a70ac42b08259057a14448d585cb044a1cfc3a387570f36074c2dc8e5b04c23b620e9cf831db63a9c07381d28c0b2fc416d8a1e85bf060c194860482c32a945138be3183e0b7c0ff917b026e1d7c3ba87410e560894019803d02c1181627d87a10306020c6a680890fda1814001829505221b241fa83ed094a293464b82d514da29ac53a82091a1d325e5288c991596325c65081ff1a1d293636486c10d591e8630282c900060a5413e87a103051fb6302800303061fb427d80831a9a0b6416b808913ce0a5414885610d9214b41fa83ed149e12941018a4d1a1e183452a47ed859209f414a87a18522158412c82bd1efd18160c180ab0006167c729806f0f422fec51382051806034430280eb0e321eac20285691a4d18160448aa50ac20f2c2968511235630643028fc48f431fb42dc83cb078216ec158808917ce158428891ab1f623f0c1298f790a72016411a87530f4240b42358c128fdb16ec158808917ce1584288825323560f041e58fcf1ef63ecc7e2853700b2207c3a98feb0f421fb48f8902c9ca7060c0018e531a9d39568ea87429a9f2fec2b0852d1a9e306a729c56104b214442dd82bd1ca616e472a8e93006608943a3879b1cb72c9c7c04e559ca616e42b085bb056214441f68e55044a00cc0208ea49cab1cfc3a387570f36206c5938fb69ca715842dd8259057a394c7c48e9502761d1c3cd8b271f05394e2dd82b10a220fb47298225008200cc7534e538e7e1d1c3ab879b10362c9c7dc4d4d8086027c74191588f0701043c1471b8e3603aa69dc5391a75304e2778bf8954f2f6c16d8a1a9003304c553460588de307c3028c0c8b1b07ec229c36d1049074e01c8453241d06fe8ce8076837b06f40e981be858b00f4112418380060b140c1818516d9060e72a852916ba0ac42888183052a3b3414982d91a023b6c6a680411d8e36fc2c683c110023b820c1ce550c1a396c7298d690a220cac0c14e5b9ad21b048544e558a2235a436486c1071a42a4354820f030a2db457d8183865a0c640c1418585220a541498ed28307084c5008b6511be2dac5438b7104462dbc5af80d10dd612c43a3846f06f604dc8b18ff100e601c40c181850dfd0b1616280029c7f1dcc52142c596ba35a427a86c90d820c641628015002e093c71f82ff071a076c0ef835721d538fe6b4831916ba0b14023832d065614b46b486c90d8242a43548e3f16da2f1c5e78b0d15362f3414a84b108de0fd41e48fd29c7f0fd41e484491c7e2d9a729c9f705b22bea5aec70f16ba2db2162c6d70d820e3485481df0b12032c160801f058935a66978d689ca333a457b8cdf88d6337a725c2d705b22922723c2d705b2294a718c6e91c61390e50a82d9179938fe16c8a0c85930b2416b82d9059a28c271ac067049d38c610090c89c5f016440f4e2d94e60b5464f4dd38406343a387c70f05b20b345014d2f9ba634ba70dc4bd0d4d31fe63f8cce80d701ac1264df5a08201f26f7cf6105063c8a5ffcf5f0b723d8206cc0d917fd1d2e29b813d0e961552611c6e90402308a627c139026e313a63fcadd08de332251cc2d5193231fc64f820701a21b9c203914d09c11c3e50982cb16f90b263878a51059228e2697cd2f142536ee25b8d9f882a10fa6bcc0311b7535be38380769ad711bc60c4d5d8c3604dc81f4d5b80be017418b4d578dce080c23784e098370cc418d832f183e2f8c55286e90402) (q (ReplayFast.packedGroup 6 0x186c69b419b833609d20c2ce3f0e6d02660c28a270132245c0c284d69417125c277434385c60d0a48ece7917e1245e194809916b9214e0ed838c845308a460548018aea16723e0c19305db0bb41ab47b98982073a2e7c1510b9d17de36486c1097e1aaa2e7c475211a16c223cd07f0af6143a191c53b0ac9061604c8b5d06522fb204cc1850006246448d906901321b3c2e785f7154a0cd41918bfb17c611e460a833b183e306451382050dde11a42708645892e1f6a23cc4790c8917de60c8919123641a436086cf0f7217dc2b18da88f73289c0ff8919123641a460f86e708de2fc43ed87b9182a0c6c24b8be28f73300c51380d10b3e07fc60f8bf10fae1eac20383a91232246c83486cf1cb51d3617a83568c0b13bc20345cf830a30322e1cf170b723c522b7c1432071125e40c86b50bce45aa22bc23b00d90d0e36486cf082e17fc2f24185830a247460942f98e9a0baa0c2c0990662061448e8343013216b42d780030f7218145f382f906462a9c22b846917ea0b6c51144578c361bac22b82db0412288c3af87db10321ad42f3863e88af0dec37584cb0d92167c50e8bf5040e03448a781410ebe0f4c3ed87d70f7a1f9c38184570302125c20484a717ed0d0e0c2891d0b5a16bc00186cf17ce0be423e864516310be617c82db12162434287418586860612200c39d073211721a1c331013106160aa856f1002282c5f0891d04061bac26585ad0b5e000c2cf875f232a1f6c3eb877308022ff460b8be5122e0ddc16d8a670c4244fc2e081850fce03cc1a18bc30e0d10060aa856f1002282c5f0891d0562167c101875f0fb620643b987bd0fae1bac8ca84cb154e10041bd87750c363794521817722d611643f3854f1c5e03cc2e2875110061dac2e785f28adf282c48e82b10b3e112c200c2030dd6132c3dc8605154e186c8b1846f06f604dc3af8775232a1f6c3eb821509de014401888190f561f9c3e0840100ee379431f85c30ade214c383854f0a9a1f92505c31b0131178e10f839d0bc6143a0c2c80104062f848789195006201dc026805300a2061248ec329013108a61148aa2910f221c444850e922f247448f850e922b245448b850e813302646b446b58c42050436486cf0f7a1dcc35a48dd88ea394a3dbcfe708c51ad622b913f08120b8c2f2409981321b048534645882e4182320c6450d6a190204cc32d16ce2dac718809885f32154428850e813323744708099234612fc3db40999c86080c5148bf10fae1eac37384cb0b5a16bc15880030b3e1b3c46e8b6d141628044708b710f82143c1d48e5b16d218648d78b6102ee10241018bf10fb62064364859f0d9e10e404c85e705f2179272dc475082e1172729c4172009390e3a78aa49c6316b4001859d16ce12fc36486c111ba23848d186aa945328a460f4def897a12926cac4c516252f762318bdd08b9353e6a78dee89b7080c09b84da8e6b196c0c486990e6a06e26bcc36b104935ae89491a69a9f09f414a8f849a9b04e437090f09a6f487431f4bf188de1b9c27044dba17a136a46fc151062d236e0fb86dd096211bc192d1291b29000e3608325214e236c001832506522a6a46dc3250d82429c001832506521d3e54382d913b914460a0845681b30364875400389ee13d42d88003064a1444332c329178d1446192832900060c941968319179a0ac4288859f0406132c373846f09c21f6c3eb877310322e2c5d58a1311b60dec09b91630eea379430d80d1229e19ec521813d0c7e1f9c381856f0b8e1d3c24b83470cc9236e10186e708de13843eb87ab0fb620643b984cb17162eac47e88f914262f3c1bd81370eea379430d80d1080a465452185370c7e46bc3f3856f1a6d000e27b84f50b620c9419680030652325a001cd4d05620c94001857f0b3e0ca437cc2030dd6306c2378a0b17e2026416c8a05026e458c3ba8d792329026610186eb08de13843eb87ab0996280446d88df16be453c06887c106f604dc8b187750e0634ec02c919500e603c404c86f89a9b0c641924d31a1de458a680c13716cb04e45c24a0b94160b645b24c9794220b645b54c4f840607fc5084c1b9c8628a2602d03709b92ef63738bcc96c711ac5de44ef9a6234ea23dc37b0c4245141874325864a35a21a2cb3b06790c962778345064a022423d89f105aa2b2a23dc331064a0d1427780031c5a11ec16a806f16c604dc18d8a4096c70b54536846f16c638c223dc4ef064a0d140378e2d1932458c18d8c48864b13bc1a280030a4e14ac36086cf17f60224552832508ce19546b58c1e864b0224552806f18321b0436786ef180a307c192865508f6313c8784c05a2c60c6c5f14aa989620db455444ef89de35a25f8c20304c12fb616485ba97bb052c21344ef868a01bc00185270a561b0436784ef05ae0b6452786eb17ba391c1928655067628fc2338bd713cd2f7616c82d7149e01bc5ee808913cd2f7616c82d722c60c6c51f44ef868a2fb4277833101122f9c0378bdd0f712fb60448be700de2fe45ee83310f712f768b1831b154d2f5e09b90f0868b0d146b44aa185da41f40f283168f0704dc52143458662154c3c1834515420b5471680030a4e096411c8a6b04562f5c19789f097af0b546118b6386d6165453a4aa18f060d142a980030a4e096411c8a6b04560cbc50f4a6b94820b546244a4d8dde) (ReplayFast.packedGroup 6 0x30f617f86a8985300f47404c178a3e408260ac51d1e91103e74e8fad1e7a3e7c01a840f16a12cbe306852c90c32cbc430470f99121c3c562486196d2218244fc2090402227a3d3c189095a1e9a383c0530e0d2fc6307843e96b732342368ac895bf32f42358ade95b729442f248659fc2219456d419ba12e066c83e4b5787320f42597cb69040207ec5404b2b965e0d841b68b2a965f31e41af8b5695e7043c2224a7584ca4582532c26505ea425a525c265054d28fe2d78a3f0bfa292a51fc6c90d821aa43ac85fd20d128b6516836106da2cba516cb5b06be31f20e9c32f03a51fee37384690ff610e248ed0fb0efe1f7c5f44899947e0b3c16d8c468d0311944bc45cf843a0a920e9c30d123a30ec0e943438a9637920b0c13902c245aa0e9c30d123a074c15286c1215228dc5298aab14ea173c1a1920315e6305c23781ff0d021f0618d85be8d031b9c364859f0d02137425484ab039e12940978cc28d03186c1bd86e709961f6c3eb87e310321f9c8d7878f0c7e317434087ca86870c3448e81d3054a087415786c121522aac52989270d920d0c3e088991459173e36090a905b628fc0ff8bf10fae0b4c16d846f0dce132c36090a90d92167c157857f0aea09842a58c150b7e1f0461491af0c3229942e7921a98771b2436084c5092d29d648e81d314e930d609781ce94eb1b048548a75185e297253aca75185f04bc3dc4c278dba11bc809491d86362472612c4cf0c3240fa53aca7514912476194891d14a628dc5558a2d982a16fa48ec54b0652294c51b8aab16d21b9c23785bf123a37922dfc5bf1459306e0ee838c83a70ca40e98a369807486c6018c86982f28fc1678c4698070b3c61c4b259492297453ac2d11465295610484e083a70cbc0e94a3d947a29520e9c32903a5292e2ba8a478b2e143a0e9c30d0192074a23cc80f0d29074e18d8479061a291c6018b25124e2aac0e985bf94ea0b6c5254479863611e224bc59b0d5911e61868a4718062c945558927145a074e30d81370406166c2df84970eb2179c23c806f03a52c965558c17063611bc60a8a7505b62c9260bc31b155628b460ac6e71a621dd2609c59b20a130162cd84bf20a1300e1948a528e371c6c26f4bf788ea401205cc6e70c3211a405c4acb85a227e253aca75189129061698b1e947f32841698c36945b28fc5168a4094eb0b4c6124a6d8dc2226a525c2cf184d28b61688a2c947b28f41688a74948f291c29d85750b6128d65328a4b146928de5368a3694cb299416982cf191d29b65fb82db1595299661782db187928de51b8a6c9497292c1688a6497ef32641678c4094a7294c5fb8c9f059e31125fbcfdb1869294e5298a72956347dc03c4aab95622aac4f382d113c12b2e1698c3095632b2c4f882cf15612fd625b8429088928de51b82d1149d294e7ed8a52948f095c5234bed88d630fa5f2c46f08da30ea531c15514c52cd6082843e948f0c3452382a70af616c258cc4b11ad52bce0538b6695cf1ba41c44aa7966a316c1b38c9c94a304140994a399ca228e45738af2947311bc2368cd8944f294451c8a27154e2b9e2348ae69473294451c8cdf163129465288a27154e11a456382d11559289e237846d144d294651c8b1908d6294223cc6d70d921b543608259054e086c23c4b25989231545928aa918a52f8637386e919312f0e29a8d1a975700cc8148220900b14744024b718a3e46aa5b4c20903fa080c53d44439b5e110a5b3c57b04f12c6658c8af696c3328459b836718b92c6656682d115652a9e5798ac905a22aba3dbc4010f6d218656481f7166917662ec886094d708741544a51987e0b446484a27944e30ea523c53b0a860962521c51d244928e66748c9b05a2310a513ccd905a2323204fc09f013a07ca186ca27061a026436090a71a5d289e197830c943f0a547bf4a0b88d2050437c486588d22b5a430c5e3088905460a885e3062d1f7601281328e9f079c1ad470f88de32122fbc4b7093d0c3618685f705920262383c517244917de18685f68df312b40c48ff08ccb0ca438746458962301467f45f786522d72186c6450bee0c3404c8c9905aa29b2322c09905b20b5c2fb830d149d181602e81528bef17dc18686648bef0ca41868c968b7f17f424bc6c90d821aa41fc86aa86870bd43ee430d813218142df830d065238b2186c5bf0c8a2a9c04c86e70df229ac38389f114a2080c237813714ba17fc186878b1af217dc53a430d8c361dcc24b830d06862992383c6e70562167c16a82071596287c5f8846f0fb6282c51c45bf8c0a02642df83291c8d16fe375809905b20b5c3228aa70562167c37c89e7147e21845238865040611bc09b916317e216fc8ca80510fb61f5c0188773092e1eac03b8a4309de101c38380f301a51be619486048c8b0c6c302caa71446289c37c8a9b1756284c23786e70562167c48b86050c8a2e2a302c46f0dce245c0688b8b0fae1dd43d586048df3026451186e70562167c16c874f140a080c23786f917e216e46e84aa7954e02640018b6120d20ca458c4b6186522d8443b82d513012d8616b82d910c52c6658c898305aa21e258cc2d705b2219a553c00301322a9c6b486c1043a086c89182c0954f41a4551c84f05b223fa514c21d0436087c8a84a27863235a2511cc1b17992876095817e922f081c27044d7826e))) (q (q (ReplayFast.packedGroup 6 0x135488d43c78632093a172c2e5159a27cc16d8af68683032415742e98bc20bea173c59714c90a3e3bc84b10cba061c87d8367235e469c8088cff0c3a187c14742e586522a7216fc37b026e1ce216ec62705e20c5a14dc6e7141509761948a92846719c43a64231898a1aba116c0fd05d107a628c822281670b7c0f94097a26202d2046c4ff09ee159203ac075012e0a9c04640979b12025c69e80b301ce34540f483850702480c70180751c3e15a4046827b04e2430c8e9873f0b723fac70b8d3b078d07a61c283812406380c03a8e1f012e34f42b4808d04f602cc16991d31b11078601b81ad017502ce04b8d3d070a0e049018e03011a09ec03a8e1f1b12430c01c89a10e8d025e0468d891bd609ec03a8e1f0a3e088c3a187fd070a0e049018e030ad2371a046c38100ea387c04691c91a7a025c05982d1070a09cc14d85671a4e3622059c0751c3e02348e48d3d05360e141bf85bb06fe01d470f808d239234f414d8bfa812f01d470f808d239234f414d838120de0e141bf8bd517a60fec6f5836106be36545ec408d80ea387c6e582e7050637ac1c2838117a60dfc5ea86cd0d8a0d841a08bd9187a376203ac38103c207a41c2837f1bd601d48e88dcb05ce09fc5ea8bd306820d7c6ec8b1305fa284c2b840759bd60e041c2809705ce15e415182791a7a362401c82e704e209ec110873f0e8e1d24391871504623764059822d034606cc708808d02aa05d468a805100e902363b283850702480c70183950fba0c0c2198e251c12148c2e380fd011a0ba2116cd8900720e141c082e72406478c70140b3870a0e0417392031c0602441ca827b04e208540f0838306fe358c05f81ad01e602cc37a82cf045a2c8a118c3810706475c17e8e0919ee358a04bcd8904f637ac1c08385012e372c90185790546380c13c8d3d072a0244118803904f60e040f0838506fe358c05f81ad04422c7c58e82dd05b62c82118cd3d007209c417e8dd904ba0884119873f001a3fac118425d9a7a00e4110873f1fd61d94172825d0606171c71242e584e200e4110873f1fd634ec6fe82e51ba20f0468a42dd8e861d843a3871505ba0d7c059425d9a7a09c41c0838516ea0bac006881f1c2e095c68a80e7145d025e6c4827b04b60a940558571012e37641a083031c4a148c2e382230e7e1d5c3b28bef04b90f1e1e38dfc840b080410289ee842f085c04786f48e271c4c08d4d4b9a96368a19bc0e7066d352e70a85250082438c73382931a95399e1fb82951ccd0c9637083249d9b171420947a98a3204ec88887a89d8f12c40fe9064833b188c22e4199833a0662762c20b02fd3b0618083569d4b1a6487b8ae69d3b067c33b835689fb13f428686129d2b14a43094199833200b22fbc3e30bed3a4e89283889d23067c8704e8d897a127a743c66f0ce6143a3eec0170fb939a629e86250a1d049e01d81271cd13a0e26884cd099632c23e7ce770f9e12ca73dc021026539e626884cf099632b2734c4d1099a39a2259c4cd09961a342594e7789a213342b483da875f134426783ae9cd302441ee47cf8f3e1f3a72dc6f723890ec602983b085d3174417443e18ad20f8223fc525044901de017807680fb11fc03e4a4d8ebe449c22c418584122932077c0f101de03cc0c24e538c52118a728c5232371392e0c3913b21f5177e161875501b6093a2edc5df0bb61b626d2c6250db2177c23248278dba197487d88270d3117562ea85d30db1327e0fc836f016206ea601c121025a428a523c36d0f4d16462c88a4696fb186423686428f4304e423687a096ef1bac48b4a138156071a03ec62308c501ee03e800100f5280e5018b7d14260b3c5d04b2598062c92501cb7705b60b445014b7796ee0b4c5044ba3a35200b4851805f058d115e5d18a1505b62f3203fc07f08ad307e1cd83fa8c671124319844095eb00f457a4c0d8a5636942ce4bf38b461f9a510ca2117e6292616d82d5181928865108a4894e729cc16a8c1e9443297416b8a2097e72fcc7258c8697fb2ff47238c9e9c8713d427f859c9c7f15dc2ce4e318c1e38be25f86ae9c5b03240e74df581461f32644c52501ea470a03ac0e70526322403a4dd1842601446e0d1f304410cde02985b90a260cda6d4c569052a473a57fc36115fd2d665808ba506ce2e42595c36116b12a9e5958aa6849b0af41264cf38dd61b846504c5b979612bc585457b8a2e33ca2a1c57b0a8531262928c5a838b07146244c158afe30525f0c6e517c135ae3128e5a9a6300d45a2406b8a8e01aa657c14b195d122e266848a81ab134406a468787261a1a3b7c2190edd33a6234919896af2d5c8334cdf8256112266cc6e709b9332e807839e95bf2b7c665415182a24012532ca6520d132f67cc90e91e6d32760b781f299372f245dc846d1531326613382a4992f321459984ad1905093602f824c8fa31f443cb4b5b96b6326a5b1cb63153a11a454a4b6388de2d8a2a1c5431b81323e5af8b6b150e458c5b7409b813647f2015c01b00550a1e7688f37050e3df2644d027044131f64018799164d31e6188830498bb00841274c5b8a3a145c7b54c558a32147c2928fce849b150c1264c53806a40aa3acc42f14a1165e2cb87589893011c2198a50988f17142f94c45860605fa015c02b043e04cc18241bf806606fa620c823006a37d261fc03f2055) (ReplayFast.packedGroup 6 0x349c7f8428f90ea21e4147832d10f5197e3f5861b0c32187e42d873d10d90a3e30f885f06f21bac25488b9109607f443484df0fb2203c39887df0fae168426882b1071e213c190885b051e186c43f87eb097a198c438461f8dd612a445c884b03fa21a426f87df0b42134432f884f0642187c42d465f873a0e6c7488871067e12a432d86610cbe21fc18c885b0dd607f426f87db10321dcc1c79103108e11bc26d87751bca1e0c08985370a9e1dba45cc86909a212a41cd839d0632216c1bd832d10f61b9c30d88790b4222e43eb87e70cae30ac438865b098a21fa45cc6e71aae136442384691b4621b21e3c30b078e0ca442745719096244443843c786160f1c2b8489b9136272437589d091371b9437389c690cf11d4317447788ee188a340c39d025e11021e3c3290046140c1e3868100523f8c0f3820d0a1242a43fa86c1126a09dc161481b95460262340c329019242a436080230a063f744334571861600a400e86810156032c87f875b065215c440d89030046140c3788c13071a1b240ef8867878e0b1a38dc71b1399214e30786ae90830e74304843e90370f5c0fc881b0b2e23a240dc7310fb22fa447b475b865222aa39ac8b10e7a2312340c32911561a0460f857f0652240c39a90ff11d223fc1b3865d15da23da39ac4fb0a1216722b8c39b073a15c238dc4ad13851a0660f859b06521bc41c681df0e361a04355471b80521424364866d04ee1d52340c71b05fe1a0238dc6f1071a077c01180290a060f1c87546ff87360e7467d46818de2214c83e4571a282127c0ed84978d7a0e32228c9bb12ce0d9c39a43d787ae12bc25889ba87af233425588c8869b230425889a48617219c185859f0d821b241a68451117225fc1ce839b093e25ec0fc898305b224344ba80d10dd612b444d868101561c6c02983d7092e26221ebc9830dd612b40fc897501a21c6c0c484df0fb21cc40db80310fae1eac86a83d705b2243442082b1071e196c2b8859712b203d413286ff0e8e1d6c8d2881b1e491a061cd88ed07f511461ce839b06161b241a6849f12f6260c43382d9121a25d42cf86cf01a2032453a8c3b12b226241bc8663031a1b7c4bf820709a20e641ce9191095629b43eb87c50fce3f7c24c84510d010d361a688b9098225da1a6c34d131212fc4bb434d8346219c33d834c9283052422f46238c461002396c12f088d0c2e433897f061622e44c182d9121a23b41a682af07360e741fa872d19f625ea396c6eb040e25d42d080d109a20e641ce8189095a19c444d87d70fbe4474839895906f2198c3f587030ae2114409a8680869b25fc45c88ed040e260c16c890d131212c45f487d90e620d340558597149625621a6c975130603444bf88b913122fa43eb87ab21aa1f6440787310f8a1684258820714da23b4375839b07f60d344a0897b098e062432d8d0f0f4e1cb424c90630b72044407385e7211e0f2c1e484751a4603544bc4941896e25da476c20713060b64486839b073a15fc2cd83f307ee2624258834d20d6343c32b8d88869b260c16c890d06ce256413282a48617081c4c182d9121a23b44ba80d10736032418584a912220fec4bd859b09562622185c0c90dd625d42d084df0fae0abc3bc80c912ea13442cd83f3131224444bd865b1fba437c163875512b208e412d8379031a46bc1a6894106161c0a6d1c399073a052423e845e9b330d9c8d34d9587360e743358e8c9b13127c4bd4c7b909e0b3c47246b198f61ac47b34c7b850a0a7c7c34911832a450216ac8c1134a24440e782d5032a267c266819312be0de40c0886b040e33fc63d8977218226b42558125112e26a469e90532189326e2d0898a98f70b544358911183e06544cf819312be326c63d859b1359326e10483611935358e10483611a1d244643580c913520b644884cff81a2262a16ac2d512ee23c619488f085ab33fc064891105aa21aa693c46f08d6349c4d58623133534f61cc839d026e04e462a4d2788ce11ac200899a9a2b082c09281ca99ff07341068cf792ee21ac16d89a899370e6c1fd857f1a1d31ee16a891098ab251439e899a831f063c09081ca987b08340e547778406309c3bb87828ef743ec3bd858c97fb284416d8b9e97f712fc2234b2b8a562caa5fac5db084d2fbe5ea8bc697b312c40fe90d696c32d8447d4bd594220b4c5bd45778aea15dc36c4bd388de04dc8b64b7f955227da544ca8905a627725baca0b07192d8e0ee81ed221e0e325b0c8eb05b62132316c3b702a318b40a84b2d8b32164c2874b2ba0d2143c2bc875496471af42f24b1f952611bc5da4b1d96c22c74596836d18f52c761af8b2a93ff27fc1678b20962709a41534a8f93ba2a3c16d8a9a94e731546248f470a263d12388cbfd14e6391c3884af785b62e72562cb63193529965bf82d3142928be25f84488007000c40044eb89d617c2139c57904e5284e29090aa8b77141c2dd48dd87320edc46e850e9417077c163441f87320edc0a5841e9343171c175441f88c2107c28748df97ea11223e3c2af01420a9a3b0c25d158909ce07c8273014a0b1a3a6c03f216d1b3632d86c5831215c2338c1fd095a137a30fc37b0c361faa30ec62d11bd16ee134883a866f00bc19b4597830e0d9c0dd457183fa12b482587c70931159e50b82db174903de04880f689ff01d48748d988867)) (q (ReplayFast.packedGroup 6 0x1b1c25387a506f618542c2862307c21e0444d8369139227044ec89d10cc2132c32d881b905e1faa1b4c1f706f611bc4dd8991138e273426681890b42196c6ae87e701ae1e1c1b489308f032284452889d112a1e8c45486e70cb619c445191750fad1d7e16d82d31035162e4cd858b02ee1d7c4db850b09f6142428189b108de0cac3f7458b8ebe26dc26088c50952119c28584fb0a12140c25f89b906da162c3f784b7136220b44d7475f89822314254846710be05dc3c0836d073a182422281110ebe44942c6485f90da0e1c066892d05a626d2421c4c1097e23623e4c8430f9121564d2846b112d210e23489a483c30e7430481e0905b1b9c1ce81e11372196c2f38699105a20be3ef86709037033449647c9935626946938897067233da1f0c4bf07c11ed62608d2686d303342c68ae706d20d7c49090df12e51e962338399073a1614311873d111a2544237894a87c3119c2c283e08f0312fc4dc475f87360e7484e875d12c23a444d7475d83f606240dc46878cb61b8c34c458b88de26c22c2c399073a25021f0c897053b349c4d2428b800a0a2c14e82851d950a2e0028ebb05163c8a011c39b073a16141f08f531eb63d74244848d00450f86181839d08821034460858b03620f847cc458b800a0a447d54585873a068c181844105a90f86020852507360e747d383e11f4510361cd839d08823c3c7888f130912008a1f0cfab0b0a377a117c0cd125507860958444816f064c1a9409b842600e404891068047267c37f8911069a26b2002c40d01363aec1cd8f53045a008c05b8005007e3bb41fa8f5d0eba07843da91010f4a3d848f282a31e4502de206809b1d7608b401180b707ea3d743ae839b1ea60e843c9879f0f6607848f2800f1e460f841518f6083c30e747ad839b1ea61d746ef8ecd1e560c047b140b78c8a103404d8ebb073a3d6c1cd8f5300463bb407a83a10f3a1e5c39287fd023a068c1fb83f5079a3d846248f5d088215a41a6858a813710341cd8f53004600ec048809b1dda0e843ce871703c23cda04dc39b081a3d4c048802300760e843ce8717016e02ec0fc809b1eba03dc79b409b80760e6c7a983a10f32200c3c9811101220e647a5839d1eb612a43af8f630a42026c17e8f2a813717142f987b30f3e1d9410c80fd045e0bac8dd868707e2026c725475f8f660e647a5839d1eb610f418088431e5608bc8dd8687131510368f38022845b215448d82db05a6033448240239e8219143af802306564222011c39d1f7a0e647d786450046140c3c082b1079a3f0c28c82230e7e3fac3b28d3b1eee103458a8307045a3e3a3c0cc7b02ed1d7e7a083991f5e1914129825706523ddc7e181770a721464111873f0e823fac37d8d3b05a215523aec39b073a3d4c2448f5a8e5f0a4c8f3471b8956454a382c51d104519f67b18521244919862d089968c8b0e641e886450ac6152c1ce889b0cc2271c43c89d1122e081c3ed88191bca253c39e80b913691986322839907a2158c44d854b0cc2249c33e86df90ea0b4c498467d8cfa0b4c5bb89370fb6206432186150c321004496467d90f61b7c3e4867d1aae0c2c423910310fd1b7e30a8619080221b2330c399073a033416d887b10ea08243af87db1032379442d873d017221b2322c84f11fe0b4c472857185b60332249c70507410f1e3828d3a866b255439e89b8861712a425884ab0ae10a3e1bd837d124505de066892681c30f5c38d88d8819b0c2c1e380e1066a19143ad828f09520cb409b81ff06f60c1c011850307320e6c1ce90a911360ca435f86bd0d82093c6158b63058e119406688f70996137c3eb87ab0e0623fc47788f311ea240486a849302ed191619584778652221219ac30b06320ca44734321862a093a070c30b078e0a3c2548661066a1e0407090ff07320e74190899912e625544e680d106f2061c39e89b913aa1bac3ae432188ee19144a5832111ed19161b3865d03f22f645f482ab923a15fc3ec825b0e620aac055859688ef43fc49e832111d103863c0833521fe0a3c0fc84a90046140c1cd839d060e0dec09b881b01c2256c4b384d101a22fa43eb8703030206244b184a70d7a1b24194838d049e282a070c13706f607e4254818706ce1b7c4c886e108ee3fc4070864488ef11bc2358997131611dc4c646df86ce061c09b837b03f2134406882df0e060764417872f0efe165c87d80ab04b60aac2bf91a70dbe1b844e3481b83f226644b989cd09a203440c382df0fc643144ea4781851e1e04068832b11291e0619a828f0f020cac18c888c8f031e8c87f8781030e0cac44847a3899613444c847818f021f8c19588a917d222823c0c37b060e43fc0fc850b004613ec284850307320e743c08739026a0504194824f0f460cac44887ef21f6119412d86cf05851e8e4548da313710cd614781f90a1613ec28485030f46243c49084d101a2206c1908907122a2fa43f1885f05be0cd4444485f87360e740c4818712263a44484481b91c21e8e14784a905b202c41cd839d13aa0dbc3d189bf1d2225ac4e3865d17b20a0c48e47a383f206240dd87310fb21e8c4e346618616198419486f10046140c18c838d049e077c40d82c68cc30c2c88190ff078e0a3c25484bf131619844d2477587320e7409b813912961dbe39e89b08cc3257c0688379030e26a43b08d3d0dd6) (ReplayFast.packedGroup 6 0x17a431f40f18ee61ef40f0806f0c8a080c8c580f102ca04dc14340f183c201bc32282030dc2132c1ce81110062111c25484dd0fae1f8c0c980f1023a1c743b2818b022a0634143822d8c361e0c4d0863e83170e3c1cd839d1d2212ec45a883f1162062c82d917a83271f14254803103c20e6c1ce90b3022a3a4425d88b5060222c48d786430f060b7c8bd82b90a6203cc0268235023a1c8c3a9411583c201bc3228475135d03860c9884307360e740708189030e270c748897281c30784454820313b21b9c0c984a909ba1f6c3de87290fae008c14e8111022604548478475115203844ec8203108a132c0f0838f13721e841168939019a26641bb83ab0e0645b406880d31add08b61be822c853b078410186e7095213743ed872901c205920c9c8a901c22764101802303c20e742238111217a355a070c399073a04e409b83348047008c4ec88a90bce064c40e80e0845b21fc067870283271f7c6ab40e18dce07841cc839d0c7e10e430d83348047179c0f086e1032608b401180cd01c2055c180863f103a1f7c52a415783c22aa2070c39b073a23541b684b1064e195c32d849f1381008e0118193045a1b842f381e107360e7414e849f01c2055c0bb8b6921421f6c3ec87e31032203c3c7837311aa27041b6868686e7078422983010c7d0a2e49b89d105a621ea143c475128d06961cc839d12461cf449641578eb60a1c2f3828b08ee1b840d2832903c242240ab884f11ca033c1be8ff08673035c434415782ae0c2e75191e71d150a762f38657053a450407083270616220c1b6847702ed0c2e2f38657064e1b8426581e1040613743eb830b06da05dc19c832912010ce637085e703c2080c26e87db103218fc30c861b06520e641ce88f30e7a239a185c65711aa22b41be83010fce168c468430187320e7430c861b0e690a7632b86c70dc2132c1cc839d03020794232829d0962220c46a88ad118a22f4101837d0272186412f429d87321b1c1ce81e508ca195c2f381e1064e0a740bb90a106da1f6c46a88c5103210e214ec329109e239416988fe850f179c14386e1099607841cc839b073a12c41eb888311aa3a448a0849f040622d40c081e50d8e195c1bc8465117a231409c861904be22b406683731af1097e2d5825e850f09ec37081e1005214241cd839d050e033413a828b06de1ac414e88830afe3a4410188c909ba196c228428b87360e7419386570cb6196424f89c11192227446d81131f363e947d4910108250a1e0f0820921421f8c3c78d78845b179c0f084a9086e001411681e1000a09ec0148509019a09d414683f905160a1a146c1e11a9e00120c9c0230bce13040c9422d84120dac79b82950649064e0888911032612ac23c89c1113a08b41b58b1a845b244425580cd125e0c2c16989be8327044437081e1051a08b40c984dd040e080c423419392221b843ec87e3101e1e3c18082031af205dc61e81930cc2160419c869906ca25aa180c911113a196c34c836506d622440bb819318790a360888e2c80470c04011812f051a103223cc911095638b4489440d92221b842f38f030956270444e820303c20e641ce8d2109ae26bc39e8948851b244437085e703c200a4284840d04f60d941b580cd02ee09d461e819312c6224432d84ab04063bdc26e828d08a311e43ec440d922238b448984ab08190c060f080290a1210dc21e80051dda09ec780836b050a033413a8ef48047008c21d8300864f078476390650406220a180c6e107320e6c1ce83011dfa3bec6af8eff1e0612c41eb88832282127c101818103ca1b1c32b8465118a035445e43018dc2179c0f0830101c23c2422888831192080c32d84dd0fb2203c34a8299064d1146784836f064d10367848327a3ce3bba180c6e103c20e641cd839d1d22450424f81e50d8e119419383671106235418088c4864f1b840f0896f11222584180c6190272080c69b429d86de0d9445a402383c20e6c1ce8005004610341808f951f1a12c41eb83651d2222d20f0c39d08ce0c9c0f08585053a1e94200c48d087d0a76233839d03c20c9c2c288a1053a10fc200860f13991006193839d08ce07842c2839908be1004450862313920a7421f8441060204442f3839b0d8e127c0f2867b0dba1a0407088cd03ee0d5c22841e188ce1b7c3c081e10f9226923c0c6df0f020c9c233839d0f691f263f786df064e119c1ce84690f921ed44d547c98fde1b7c23381e10f911fbe36f832708ce0e744cd87b5825611023c0c99b0f02269236fc6df13620c9c233881b1082215236fc32708ce1b7c3f788410f691fbe19384670dbe142c27d85090a061fbc2378841136d206e450846d13911ed6234846b11491e9669388968f0311a44d546df90aa266a330c6950673197432d8962864f0ce4193436986ee0df40668930864f0da426789c708d211ac4d489d1114612fc26084b7064e275446889bf129e06241bd814103fa2fa443c8995212a1f5a19cc3390dbe0ce42b888748b1716844c8433986d211a4235858b05b60b4c066817711160ce449b458b88d611a4267884710f621ac19384bf098212dc42d887f109621c41bd86210cb621a41f0c6eb0b42206a1b4c4670b16188c2c2836907c2198444184c1112d1986237829d098223321f0c9c9114a1ed446a43698732119c20086cf07360e7422f81ed03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x33442c40b1a1be079c419402991fe0cc400e40238d921aaa00ec023003a230401180b9003a131416a4023816200744af839d07363a4406b802300520ddc06986e7003a07844cf8d3d0df233fc43540d7873a0e6c748802301a61b9c014801d03c20334089899f1a7a24ac37c80d7131503861f986a881a700744d24029817200a426281a301a500a605c8d95004600740148113133e21ac4608897134a33fc14d831d128900a60708da30051038600e8896817300744c5801d134a078401189ad073a0e6c058895f1d22267c25580e1099a1b743eb865b0172044c3f385a11351044e1bb837d045d038637384d8819f1b1c35540b18162033c069c01d05a902c6254802301621b7432e8379003a078405c89a50996262c069878d0fd616ac49580cd06c21f2a069c7df09b102c6058801d1359033e00e80b1135a068c00e834d003a033c0fe89a4819f1e8c00e898b0172008c36e80cf1256033406985a1003a26a2069c6dd0cba0de43fb878f0b19033e32e837903c216ac3f587df09ba2692058cd95016102e6011801d07320e7406740b1803a26a400e899f003a269444d80b10171033e30c861b18a902e600e886a8163063433184cd06f2008c00e81e116ee1f5c0588619017102c605880228173326c3f340b1899a1d7c0f08b770fc61f5c1038399073a02c405c87e70c2a119409a873901a204fa05cc5a1027d02c60f08b770fae186c3f385a10b4615c4494402393a20a2c06682db10f50076011887b003a247c16c89d0803b0074057c4bf0b36214a056c7b32375008e011801d08ea12fc1ce8bf10039008e0118029936a1d7c43640238046120c00e839d097e1ed2011c01d005202bc45081e1015a227444180b90fb21cc40fe84ad0312183c1ce88470046033c0db40238a1613ec2848503073602ac0588887097e008a05cc6e70fe102be014801d015a07841ce81390c1e02bc46481f701721c9c3eb80d3088e04440b240d3815a07842548cd9137502e600e80ad005202bc46487bb231602b44dd867b03c21b9c0fb8139232a1fec05c81131d9a14543d98809188d02be057801d01a61c9c395881d0f76462c20587a103c2186433d80e10dd218fc32185150be6202c37d922705b621d2069c0af003a04e406980e1819a21d449882d3138d034e30781e1073a1fcc067c11117f502be00e82030dce04e40f080af02224652057c60f073a2fea056c4b90dfd00a600e84c3073a183c39640238b360fea00ec023065e240c01180ad1156008c0f0801d06de120c002401d803a008c0958483096207f40f080290a120e6c1ce8005088a09ec2f39065064a196c2bf828d04ee3a4447a401d83c2273405788cd019e00141b781e1000a09ec4668029003a21d406580b11da1033e2418022815f008c056c4c109061a02011c023015a23342608023015a233409789c70b1627344e486dd06d207841ce86811222111c23a89bb0bce26c4057865b0c321fa440c863e815f133c26689ae815b008c4e680231142272443a80ad015e162c4e340af8dba07dc3ba836907320e6c1ce80af137612dc8a0849f03020794363865708ca30944d840af8dba07dc3ba836907320e74266865b031207646ae87eb129618643b740ad81a22642011c0ad01c2034c01180af02ae05dc067832911e903c61b3909a819f078425886e103fa13743ec873107320e6c1ce8e91096e111c8a0849f022206040f286c7037211941b3915312c102be0f080af155205da057c387019a02bc088908f031203c418c8115019e0344494411583fa078425886e109ba1f8c26582df051e0452078c387019a21640f084b10dc207f426e87e309960df419c8ff105be04e4078413f87320e744a1873d131903c61cc839d0c3d02be0f084b10dc207f426e87d90e62291c066828b03c212c437081fd09ba1f6439887a706de291c06681890cb61f6c39480af01e21c6414781e1000a248c06781159fe204e414340f18dc212c40c481e103fa13743ec8731148e033432d80af036e1f6c3948399073a0c1c39e80f10272039c0b140f1936a0b4c0d240af90f2078437084dd0fbe132c1cc839d10b20df42d1865e815b078407080d309621b840fe84dd0fb21cc401188a5015e22740568846815f0e6c1ce8e91096e22442238367030e04440dc40ad83c212c437081fd09ba1f6439887d70f8a196c0c48815193e126408a80af015a04fc52380f0827f20f40f084b10dc207f426e87d9101e068c1c780f5035a046c193869b20221c7438f85e90ad21ecc3f286f50ffa104430b813f075a293480a411583c21b84866836d01e3033444582d31145034e011839d01a6062c44140d380460e74069818b11a9034e06987290fb6355a069c0e100460e641ce80f10e7a062c10186e103c20e3c1ce883f0602231409c916d02ca04440188447095213743ed87d70f7a20643d587a12316045431f86430a6a014c07a85eb200e1c7437b87b30fca1bd44038ecd07b2034c2d2840481e3080c37081e1073a064c22384a909ba1f6c40c80f117a61304458419383c204440978165026e22c2078c2030dc2132c0f0838f073a1dcc0788115032604dc30d87831bca45ec0b2863f043203cc28a853700a204440189007088e1c742548feb0eca1f9426e881f045a1f5c2d391ae83270e74458818b825e130422341158b92) (q (ReplayFast.packedGroup 6 0x134c663836508a63192206c42309a637cc1f683f71be237e42448cc71812160466141c983d612a40f181cd0192134c0e48c0b084e0fb42068df0884f10440e48ccd0952078c0f581cb0d960d9422c8489084e319c054916088b31b2c0f584d318e2114e17e83568393104425481e303d6072c21181cd019237cc22983ed07ee07243498c1d053e365a229c4d319ce1a441818e5688a31a3421cc6911bf1109e0f584a903c6072c6f886910606393a208c4a903c607ac0e686cb0d860fdc356440d89123302205cd930912365a202c139232d0fe62248ca5087d0c260288053061109f66e7827d1b390f6628a85191b650f5e2e285c7075b382c5788dda8757109c2eb86670d550be6310913f073611642e882f91a750e7655d8a7906c229ea1cdc6210a210e6600b801f014e022c0bd8c9c871f181c2fc825e86e72c7c5d8436f86de2b542348ad086df11ac3f04369897e01a21aec0f50821024e292804101250d6e290868d16a641221a9c63b073e0d363cc879510061bec7ec43438cd6386a19fc5270b3901a64328ade80cb01a403242ed8abe156c12f419f833e19dc176433983c60e32000c001001a046a19ac2131b8106a601881a8864f16f431e855881d303a40af807a800b00145954325800a2cb2183c0050b210c06002914285cf001451f42d7800a16ea16ac0051d0d0b460028e68833300140cc42cf800a2e8a166c005223d0ae60028c02856b001468e42b3800a31620e8c00503a10a7600290688537001441d428f800a20a2146c0050cd1050e0028142850300147f3402d800a00b212fc0050a1d08be0028385134e15bc8ac422d8d1a139204bc03b012e0e9a104c5c71ca106d60fe81b4834b13e40d2407f81b601fa102c04108fd08063778a5483c319ac6f741d78a3233f20eac209040906f63778cf283730014158818b214501562668054836f0dec6ae41b58dc22c620d2c5010bb10606267847a82c7175c2b640cb8dce0752015c1f7184d009e3748de48037006c01590c1004d02e62378d57016f04d43ed4027804e02e40c540278316218c16989808037062c00d828106522eb200dc01b03160a040b1890a8037006c10f821d0056425c0c582cb10b9006e13d818b004e006c06580b710920b4c46740b786c60782015c21d016e00ac10d818107ee0a6c05b802b043a069450f8f20834b0acc0c54181816e078401540b7851a00ac13d828f043e08741b5836f045e02dc45b402b857200ac0c5816385a22462015c2b90056069205cc2d1059e21da015c21d051e062c1be821f06360cbc198802b02c61b8c1b6889f0372235c44088d3115e02e41aa8353026e186c46386570302133412f88ba82c7062c167887c805700ac4a988a713ae08043748ae70f1604d411689ca80570874153857f0dc6227c412878b0f12058c407869700561a6a0b1c21f043a195c32e8355111e24ec4b6813508de2592015c163113e20943c3877903160df410f85e70cfe0c1401584cd095606dc0da818d03720d2c44088d3115e04dc61182b50e0506de0db88ca8057227c0b1802b037222ba015c02b0372234a015c8250f161ca410f85e7060a044425481b9110200ac46381370fe6119c2368d9f118506d6459812f12b9058e371821d054e15fc2e780ab03160df410f81fb0b1a1e343c387890e66203c0b184b1037a1a5c2f38305022206d40eb8181030e0d4c49d896d0c362fcc4b441bd843e087432b865d06aa25920b1c21f037a0a740b142b9851e242c140c21d05010a76088918685373dc478c82891ee90a3e19481a4851b21f44e982d303150a1e10690ba834b062c42682d311f500ae27e802a831706940c5828d050e25f2146c1a510e60b6c4e2422d914e11bc4eb41a5834a08b414688ea80fb052403e428d83160a1e10d821d23520b043609122845b06941c38b60834b0a1c11682db03490a0615383f70b9d069610f818b23521b2410e821b0582079c1ad8287070e08b442e81a506ba0a0442841a58412069443e828f10920a3414d82d710a10a6e0648a6a851b15fc1f983eb1a1e129443741a5843a0b5c0d2885085171f441cf4287845a1bac194818b23521b3c514828d127d08b643b822d06522602116c18b050e0cfc8d48993070e0a2c1b0835f045a274c61d88ce851f12c40c2428183720a02146c21b065e0cc4449898508de458c6ab806f0fb6096440c834285170344103821b043a46a416086cf0b3e1b240f381ed1452253437783770f960614533878d0952119c3d78407080a0ea41e98463094a26cc4de86210282122a143c21f043608748d482c10d921d3c4b4428190c621741af884884ef268c45f84ad133908be485898706ca255a116c91913020d744b441e1843a078410cceb505023c820f0c27d05263b220dcc0c90b9d062e0c5892512660b6c42b41b7843e087405b41a58b360a9a0c9c7830efa0d220c5c32911c505de1a981db092e0d5205cc19f0171059610f821d212d058e34f86b30d39055e00282e6827f1b9c6f241358c3604dc3948773103205943c181198c7e045608891888227285450784691421035e5be85510f41033601f80cc81a71b3c3608654819b04641d340b9843e087433b835a80532ecc00ecaf714190016002817700520b6c00e8331109d00160f080b9000a007424088f0817300a416682d905ae) (ReplayFast.packedGroup 6 0x12268748e2888ff00cc88944798066379a1a9c7cd1bea0d4c8ff445187921f32221c2c7144d10e600483f31a9510be00483f51a9510b60798410881b39fc18b440b9a3240ac69643f989aa134c6888daf1a3d0f662228068878738a4696919b15a50ece15091e686a7409c019805100f108b6116847e867327bc4f5846913e50a261378358846f365c2268056842710346c54031806200fc01a8d04806335940188d1883570a243ff41839b2e48d46ac40399b3a43a47074009867200e400482130456060c25481ab089237d4308818c8357060c00482130952044418183f9046e13e40c681aa80730ce433d83530012060c25486c30da218c430486550abe0fe42e08507046e0fdc2ce827b00710ce6109822b03060ce408883d88673060c109833907660f0c1b84339881612a40c18e0d06a6002436581eb09a60c0c095812f05fa29fc1ab8767067210b47308e0f1bc631f421143398d860ce2216c4d5154e11ac5a7835f1925102e1a9840b06060bf46fd8dd70a46108c408879b101a37b2205c2130456060c1ecc3b31bea0f0e308860903190ece004818309521354269844306090d4e1a98d8a846f12a4228823686a70d4c004818309520fe42e08db30a420e7c3cc88030be61a446c3435389520d4c6c583b30e023564076847886a70024109822b030612a421f8df5040b14a4326818d84aa39fa004c1830902084c11580091bea09542948e7e801306341e583c90f9a0f641b88439006208141fb8008840b08146d98d8b00220d6c6d640098f9a0f64004418d8792084c0c18481087610bc2058a7300120fb40c68d9705fa0f0a0c6c213030610ec240840b14e606348748dec801300241a9440b822206ac12a901e8787362c2058d7f1b920e7a142c4ab1611084e1e187cd0306084c18182ff06e2122c142842d0911122e2548d8b1afe15cc28b839f007e415a244c4890b9a146487385ed036237b21e1c3c9078512262548d591b16365c2b980f5082300fc6d343c3830612a426a84d3078618cc07684111ab2362c23cc03f0f221e743928573023910461e1828589aa060c25484d30c660094076844115e21b2c0f5835721d235946f6803d036204743908745234a09ec14f82851c4603e46e643c38606084a116c44d205900e68f38e291a8200e47284213845a0f341e1821307ee10e402984111b66362c69a8521167d104623c852321ce10440df44799c521cbc6aa44399a163464696852321cd10c621782fd0bc90f0e1e18d8f1c7a148c700880d0f3a1d240208a6e87870efc1164213845a084c1e183bf1c790f0e109822d07860efc70043c3842608b41e1868d077e38ea1e1c3c30a46060c40687991006084c11684a9084610c41e4843e88632bc41df8ddc8847148c8b94213878608b421184310792084a1c9c1230059084e1c9818309520fe42e082130a72370c6dc804106b5084e29182130872203471185f310121f942b4856b08a7381c0548dcc8873148c5a94431845a0f0c1c98213030612a46e28e6f1c5214e460a880d0f260f241fc85c10861108e11683c907860e4c109818309520fe42e08423182a1a346e28e290a7220343c984318fca15a42b58430884710e473743c3878608b46d98d771b5a356428d8423042a11e42298d9309120e5439d879b073e362a229cdb31b5a1a34211851b015235ec23f8479042a0e4c29c828320310f0e116811108a636cc6bb8dad0a36085423c80110786363c1c985390e761e6c8048d8a8787060c25483c3089100462e285c70022365a244c53908ff0efc6c744798ad215ac6c980a91af5114e229851f0a4639ba229c03d022208160c184a9088e2bc487390211c52388c6ed87450d1a171c37e418d895206342298e291cde203414f879d0e920812229d0e71c46109e14f82230e8a1d0c40187fd0be613b47fa44238b8217146528d9686a7060c25483531b6508b63e683d9030612a436a81f1058e108c116800906a7362c69a800702222084223801195e235fa004c009084e3502004c7cd101a1e743a48009002108b63e681f10daa0b1c21183d909521b2c36183f70d4e08b46c58dad0b721a345e7835304b20f2c6ce422d8f9a07c436a82c708460fdc1ec80df08a6479c71185b9241a08b2229c1f10daa0b1c36181e3071a0b22213c2930f9a001c01c81af00121d1c2f687151ad9108e3e683d91b6638a440680410f3a1d2400487d5040a35546ea829512e239ba208c0e71a8109f62408483067909de0798de8831b1a4411b4183831a108c248818304ed06360c68183084609de6fa90ed08a506362118427030637d411586d503e2114c163818d09aa0224034418d9c1e36748f3827d052a06344b88e5e8307134c0c186c308a6108c294841104ee12a436584790d5a163c23dc55d04bd11e621185fd0821114e0c184d308a511de26a84598e122ed2229cb05176212b45d744278846180c208c18308223fa2211c18309521b2c36184110d563fa2208c18309a610446c68b408823134c25884af1981103601e911283930204016418d9a8e0a4c6ce41838952078c0f584d3039a032420881c9030630442558c08830707ac25481e3039a072c06484110392339420684230956298465580d1040e07ac68a8ae1027240ec0f181cb02221b2c26487f5080a0d5c35b8c6b031a060a211c6cb03d6))) (q (q (ReplayFast.packedGroup 6 0x2ada04dc1fd09aa1324269846f19ae32440c4831905be3142049c00909aa13242698cdb15ca334c66e8b4b0cb61b740c481f7036e313418c8c8d06ee16341b68ea50f0e18d43f3408f86da0612000c15500620ea4233800f079a1f3406f8517073e1e4c3ce87990dee1c943e1902d076a11cc05184f3000218ec65a8d7280af024c1998467001e1b0c26a86d1011e2b5c65c820300ae135465c80091a961b2c0f181eb09a6179c30184c7197e0cb48c886e10cb632043ec880f0d320dac1b08c0718c6032476090b0811f003c36186d1011d024e233800f0d86135436884d3196e023e3048056809713540258cac806300c470780598796003a02bc3cd0ca900c600783cd0061012e26a836e806300c471483d70f9a037c28a863b044d00c60048d4b00620fd46a04031801e0f343e680091a96004c7058031087a359407a8d8b0a3231cc6f640318062001c01cc3cd001d00c601880570c9a00246a581110156078c0f584d30072012c71140579c1e003c26a805700d2022423b40578f9a037c3188212807300c470780091a96004c70580f523b21db46c5403180ae00c400380370071015e048808f08a500e60048d4b0026382c07a800f078a38040188df500b21f3410a83970dea1cfc0eb8d8a80630f3c0074011802230fa007c00f1b16003c6858031007218c43278db30022314a025c6a508a900e60078d0b006210bc69a8451007235641c8802f19ea00246a584d50612145c025815502b6121421b842b074e36cc6cb87930f3a1e6400880f50f3e1ecc3928803187e0d7420985f3023a085c31b81890cb635ec0548d9301221bd4278821507be035402b400fa1d202b401980310012352c007809b0f9a0dc406f8179012645c204dc65300723592007c42f006202b421c8d411c4600cc0048d4b09aa430c15087470e461c5404d81a3098202ec007811702aa121431886530f9a037c889409ba1861d1c38a87230a3e0a8401980091a96134c06b867b098e10ac705839701ea0384703809b18c201c408d40e180120fa46a540d7a1861d0c3fe851f0356434c6e685690152381a056cd19085e1cbc68140938c62444a025c0091a96362c28b90b51b2e004c5788db3142635fa01cc0090096352a018c031007101563a086fb244d00c605680551a5a00c40498d0b0c6219343e680df2226010468c409383de13540f18c4500d101560188d0b03de13540f180551a0a05fc01e88650126171c2e283f88127122c68540558bce00c40048d4b01ca347c2e280551a163464020840a80ab00246a580e51a3e171468584d509a6219409284c70cf6024c68c40319a1600246a580310a463464020918323ce1e4c3cc8765100601540728d1f0b8a311c17e8d131a220d9413140559a16179c68c804123061e6440187930eca1e746788d05088a10241fc85c71426102c02a91be806300246a58d2d087a341468c80311a1600246a58d2d0026347c07a918323ce1e4c3ce87650e4a04740048d4b0026347c17f8d131a220d8c2e882ea815b0a2405684d500d20cbc23b40ad81ae02b4244828901c21b2c26a81eb025e2ba40ae8d591ae6183c17f8ce11ac20d5c6b283a318dd04be14480e10012352c018812f1b6635646c5801305fe05740c1412f8d9607ac0f8815d08d635cc6b2860f05fe479c6768d6106ae0d9463b40ad81ae0a24056846d025e03840048d4b006207c46d98d591b16004c17f81838b9a365c11b8183074a1c7428b86f7045a1f320f8c4d504ee07c41a9412f8012352c07283031cae11341e140ad81c21b2c26a81eb015a2b940ae83d905fa0c0c0978dfb06ae36cc7148b4b062231b21ecc6cb09aa07ac6ac8d730c1e0bfc66e8d6106ae359463683a386ca479a056c46f01c200246a583a300620f646d9801305fe365c0c18d7f015a1c721ecc0091a961b2c36184d503c607ac13b80130c1e0bfc5758357157e0f641b0838d158d0f666f68df31912358213bce291ae6111429283a515e209da1d1c6cb09aa07ac17e8303025e37ec1ab8db31c5229f455f831186c6479a070c1ef03c6287206bc5e70012352c36586c309a60e8c06b81250256038426340d787460bf4088831105121354034812f07b212446bf8d8b1b0e03f401a8d31205614843c987990c7618e43b287b310060bac25a91bb07e2035c2348a8087b300cc1ec87cd01be18ec88943d989aa0a240f8cac509aa1b540f8832904aa110a1d1c3a30bce0a240f784d503c605fc1ec43a38012352c07283a3085235646c5815d142510a61d180091a960394214815d089d10a6214844fa1d23592214c523075b03cc8e143a395e210246bf90e907590c7e27c856486230a240f784d503c6134c27385c10022171c2e284b902fe0e8c0ae8479062210a407683a507ad0c4625c83a302ba00cc6f08dbd089e0c4418f90790f990c7e36181e304aa0e3419e42898d961b0c0f586d1063e0cc424b85e7091a195427385c10022171c2e2855b09720e8c0ae8479097637846de821f162a20d4176802105120bea25dc4d509a62bc42148c5d1b690e8e26a84d3074512e60048d4b01ca0bf46f044978972125c244c303091112e6198833302ba12e43268489891236ca25cc6c30da219543048a92892f0dc43268d72891b18c424644918012352c6cb80e51ab112366298d8b0066122e29188130be1) (ReplayFast.packedGroup 6 0x24e051809306090c3609b91dd22f50c260f68313058d0ba64fa89db13de24744f241cb8146072a170c41908bd0b6659e841f195d0b2e5578be518850b265ca865d17950ae6372864285331b9c36e8cea852f14842928c151edd0a560918440852714fc729429181ae1672147d1d7088d000e72180030bbd0a0e1c780d284ff27dc48e8a0684e707f40fc8a1084c310cc314825e84330edc2a4407987ce01e20efca59095629820e8c20313cd072e0548446838f27a452f846f14b5069e315862704bd0666531833882bf0b540acc199094903fe1fa844881d318bc00740df84e60b0a066c3cb089102f60738eba816b098458e4097814a0372048c3bf00d901ee0f381df0572071a03bc545064100e62588b42805f1a3479f401383ce077c0e5400580720014009828f05920ac403b82991d0a3cc478c80350a3a208c3c981d11fd63cec1df802e80ef3d1c7478f1f006a01dc1df8f51092634ea03bcf47006a29cc7b581d1104500161fb80048073004c002828f05920e1413d83f707ea01ec13f82991e4e3a3c7a38f67057600d401c8ef3036201dc1d083c9077e1e747b08f510e1a057490c40779e8e3dac5398b510f3a1e5438686fb00ee0b649138f51077a3d840ae81a9001a033203bd22500ee014c7b083bd1ea100e60508039226d01ee00283f507da0fdc009828f05920ac47428f3d1e623cd479c851d0ad21c143c9879d0f2a1e5c3cf870d0ec61bec3fe807b1e760efc2a08f3300a6290c16c85830d1a3cfc12a903480f715a46c08d850b72155491385830a6614c4799868b0d060ef43f386bb1e6e1e1c3d680e907120b840718407196612ac1ed407782ba1e44820807a802701dc14c827f000a0a3c16482b1003609ec1e683c107ee3dac5398f471e4e3d441cf87930f2a3fac37d91bd0c620c340098d3b1e3d004e0508043059e008413d85890576094c0094077851e0f3479d83c11e6614d4798800505920ac41fb8f3d050616e47908077215a0f1c78c407784f600140218589051e0b241c282bb00723b9c01f82de805f34ec7994013808609ec697808b041a037a002c28f005e0a5c6be827b000a086475b82c9070a0ac41e683bf1ce63ae401a83a10f263fac69d8eb1057a004a002c01b05920a3c6be8219005e0a5c75f80771ce60a5c75b8297056200141658eb0800b15e415d82bd0a2e0a5c13d8b510f2a1bec0028eb900a6489c16c9224800b0fcc75e83bd0a8e3aec0028ec30d220ba2002c385000901de147802f052e3afc16482b107823adc75c851700ee3ac469d923d0ea501de1478d7d005e0a5c1e083cb00ee0b641f98ebd04a632d475581cf036227da03bc28f005e0a5c75f8eb70a2e0f0475c923f244d0016295800506121672017c091051e00bc78c82c91d6a0ac41e683bf1d0a3ccc02880e700ee0f9c69d4091851e00bc78c82c91d6a3cec15880911e6634ec3a9879b0af63cc2048c3c11e6202f4742402f851e086416482bd1afa0e1413d802f0027150407f8255002500be14782c91d6a35f404b8f311d0a039c79d87071e660ac428b802f01ce0ea41f583bd1e6a3cdc048857b188248940ac815f0f261e743ca804d0f3e1c5c3b186fb016a0c9c0488d811b0a0fcc79c81a703b21ce43c687b107120b842da840707ba12b452b4097851e3cc41478f3b1afa3ad401d83c11e6614d404b82d905bd025e1e083cb1e76145c1f983eb1e723cd40488097196a06bc773428f852a0a44149828e85970b2c16c8dbe8073028401c81c300ce01620a9c15300110d361058ff286231bc45ba43098d46028a009c01320890a4e1fb8293052243a476742e98c760d3469842df8a2e341a10cc21904fe0a5c75942cb80a214dc01a851705950b2633282c885971d2c2aa82cb1455038605280e085430c6c8f7428fa1d23e7a144c03104a109de166800884c70e04179809f005908de24791a4845f0664251422d85aa127a113c28108bd085e3e18470842b43446d74037806e1c4c630421380ae00b20f9c02f1865051e1c18147001107c608f8129037107be16887b683d710542fb41e380ce018c00441d780ba016c01c41d18a6e2cc20dbc5ff000906ae23786e71bca3ff45e94183814e0022097c20d2161046e15e8b6681ff149c1478e3e81f70f041e5846280cb147c111400180020192072c00122550386000839881bf000411740d7800215da06ac00117e902ce00080b28177000417440ad8002369204fc001013d02a600085da814700042ea409b80022bba049c0010bc1016600081d080af00048b3404b8002413201cc001200500c6000907e802700043284011800203fa007c0010db1002600081f2800f07ec1af8e9321390006000800f00b20f343e6804b1b39000600783cd0012352c1fa8039000211340048d4b00220dc400380e51a89004601880390002113400987cd19f21e644018057012636cc31d8010812700c424a8cf880271f340048d4b0026012c6cb40578012352c6a2801315e235548ef8d38807300e400783c109c61f32025c3d500610006025800101c200c48748d92809713540258331174d012e26a800f009602245d340018012352c26a83ff07fa015c000806906d2130404980a301362d342378a7c814733842378aea8137135426484d30dc22fa43eb87e30f1e163404d8ae915c62b1c32d831901f6)) (q (ReplayFast.packedGroup 6 0xb3e13683588507031c024427f9caa089212ecaa704ba11bc045425d873a0c4c567835f1585022e516808a834300840d041e382922cec729824e8343007c0d081e2849b0ac483a42178a5215920ebc7990c76085a0e1c1f913dd06d62fa84e70bdd06be098839282d30774846410780de3e6c20381af1d9d022e0458c5f06ce328a07dc50702d1039607281b519160d9c62b40e5836a0db41af8c6a819b29c41b08a4480df01bc76b81b11d59022e5168b3880df06cc0d68f0880c33ad47948ee71e620ffc79c405f958e11a45664017879a005a021c2d50945005e1e58043065a005a021c043002d012e30484488087006c025804304ba280c2d785ad05050176016805b820e0e8a00bc04b008601bc00b83e10116018402f805b04fe0dfc02e81d701ca421c1e583f507ee214c13d801b06320c0c1538167087e033412d82d721fe0ff4170842f167a106c1c7813508260a6453f8691049a2f2a02ec27f00de0c6402e80cd819a10a202ec3cb04fe012c00b83e103860b3c021808b07ea0fdc18c800500b6017c02e8061003601bc16b82c705c21b3c3648cbd026a03ec828840b0b8606c40b042cf8096005c1f080c90387010c16741c19f3e3e843468f9a81cb010c0e081c301c909fe0258043067a0fdc13f8d670721104e7ea8fd70b72102a203cee723ce3be21ffc1af08590fe62dc8fc487b30f645df438395122a6a16ec6f10705040e0818af284ff022c02f805d00360cf416e827e87bb2f7403440cd819a0f721a7c34f07e348bc17d43c3923a2e42122c26904890ba661a82e8859f02641678b5c85c30dcc0b383f08327479c01d82e080970f0c0c9804b055d0f0e02582af07850f765c58bc722c62a6a1c8c39114050f0e03780051ad20c64647439187c2005c04582cf0d9e356a18fc501063d079e0f3875485d3068420d822c83eb07d45ce8a67176107d65c98b9d06c22eda025c04b065a07d4304802884ff280c14e825d802e0f841678a0283eb0f2c0fa424da1e22f5c5b241f583ea0114025832d002e0f8450182cf079a034a0fac04b065a01dc014410f843a043c8eb826b005906d65948b4706c22cca0c9c32d1ad1035e32580d682d313e42ce41619616104c58741359f82479c7ae40cd95122f548b18a0501970b4c5b9407787e60332025c3dd07f20ffc1f983cd0796012c20f859b0b320f0400b825b06320f8400d806f21fe01dc2038325019605a4843842f00d20c6414c81930bce05841398bb109c21fec3ed8a95026a2e120c9c30505c609745c18bb7160a064c5c94169a152031436083008197189459e845d008a476c1c84077a102093428086130855012e1f583cb079a0fcc1ee83f907fe166c1e080170af20c641f0801b00de012c8f691b121a210a414c8077158a18cc2058111151205a45ea40778b3235ac10c83250d82306c846404b87ba005c1fc8c2f07960f341f983ff0b3616641e080050af2096c18c83e100360dfc2bf806f21fe10bc14c8077080e0fc4192838f0bfe35ac224843f0222011420d83010372068402581f504fe13840b487db15161ad454a4077885e0a64037909300be01dc14784410bce10241e1838f036a032c13fcb9505d22c2a065c27f0826032c10384e10fb6206431f86b90c361b145c29165170d06d65868bcf178e06d45cb442f961e2f245e8891d17310f0e5629165085e10cc5ca8b0b17960f0c5e0443388de104c54b86cd153d10be51c9165085e31d46758b5519c60f0e25783c2885f11bc57c8ac1123a2a0a215d0ff059e0bec0228304885329945e6441f976628341698b7888272bf48b18a7684ff09fc50b440b97762f3c5e38d4d1535101e2d785490d7e2dd2174c36717950586585829905d2081c0b08a7685d30ba48b189fa880b1b0418091ec87ff0c64002806f191d0ff614e82c687f30f7418c82a516ba026400187550de2448a1eec3cb07b905860b08b06848b091412f43f1958a0dcc6b5829d04310f8600c908487bb35a41f083dd06060a942cd8a0304ca0fcc716839f19790f7600d8d690b260cf42cc81a707ba0fc21f0cd69067a0f84152859b003614ac2bc8ac51676401446e91da87c335a42c9859900360cf40d383dd18f20c141e282f107c201a21f8c3f307cf112401443e1860a0bbc46f436b8ad20daa1efcf5f23ce3f0a1eec04501160bf46ad41d7803e075a1ecc46b080905960028baa82af05940ab4301a3520c02173c01b05cd0b5e27b82d6834b141c0d242b380360aca14dc01b05350a66372829883d707f480d41458ce607aa03fc14500fd0f5e0438083079f006c0164031845600c21e3c4cd07c103be1bd80ee878b18b459d43c386ce209a04cc0050131005e00b9032876f475c13685e2876b475c22243a5815211821d1c10b00110e7e1cf8b5906da0d7c5cd439f96222bfc580410980120424302428f851e0c121ccc28108c10e5e05382788723475c182426184c2003a0dac36703690e3e79b91e71f310e0e335800e86e33a148f38e9886df04a408f802c86d714746658586806309c40184369a30a2c1206bc64701ad0d96295861286c733545548cc682a73204642876119161c6c64140d781ae0e3a025c04b02a50d76051861285c300fc755414b82960b8210ccd6b04be18a410c43538ed6268219cc4f50a02184a190c05300a23dca189c39d1509) (ReplayFast.packedGroup 6 0x246152801b00f6099c1f98e2d1fbe03140908091005902a618d832f015a152c13d80a9146e294c55585bf08de33140d5805102c1033651b81bd028502a6056859b054a15e400d855d064a0fcc19786f304aa149c13d857f05620994054859f10c2152c1df80b504ba07b41b88199064205942258f3309de3c6205ac0bd071e02d406640a9870a006c18480a9052610fc0d341b3946e294c2378aaa82c302f40b041a780d203941c74181966a11220b0c1611f8e3d047508523037d05868f3867d1d11050e51b8a5315560d642df412f946e294c55585bf17c20d62096c143005902f61c991e7017a3a22056c3f7015a0cac00a40bf853632bc037c1b90581008623a9132802b02b418c8329065a166c00d8015142a2e345e48a9d026e10e401083f31c5a2c3c10a821d1ce900860888303232e0fcc1234015802a02b418c8329025a012401090a9041a04bc05f916908090086196801b07e600842338373158a0f440c08440804305842f3859b05320fcc196827b0042069c1f5839106d207b423a806f160e29dc5858c4f0ff5069e1fe8afd14ee10dc585402187e6166c01041618b360a641f9832d003609ec12381a700420fac0b041a7849e04d2096c015054a02b418c8329065a164c18181b321520834090812d0d820c041f981a6836704442cd8299003609ec1f98247048a0da4127847504c20e4414781b303d909861308b0a851f0af454f4261960e33a453b424f881632f43488a9f179610dc5c7424788ce0dcc56283d1087e060622d8416802b02b418c8329065a16642cd83f307d600547168181004208565e88bc909622c3a0a8c28f21a205420c0c32906323f941e8822b065a09ec14c802102c2085423a839103da01bc5818b0716222c3457e85a10d0a060210acfe50672184c24291db1c6a174c2324161860a0da4147844708ea0852010c32d072208740b04015815a0ca418c83f3065a166c13d8015185e0a1c1228bb7175e12ac5d8401582223f941f983d108ce0cb42cd827b0042092400a801f06c61d648f68475232610a414c824514fe313c15f402187d60fcc152825b065a16642cd801b04f643fc1338021064a091c0d78369048900860888fe507a2119c00d8501049e005401083630eb235ac17484a1048a098414c842e84c3098421782bf857e186c30c8b84857f29fc1c88d01057a07b43488d3682c305847388e9a857b0f645e5427d8852032c1c18c4f01722fba065c0cb171509861c881f9040e07fc540424587220c2c10ec0e71d7a43a476b41f588d211bc55641cb8dce18fa0dbcadd13d20b6c3b041a7839a41c41cb41579dda479c783414d82ae41ca06bc035007e39f2056c0d7140602b422a854304b1035e22a80ad057a0964132859b043a053406b8467090207d206bc5af0dae035c069414d815a16bc22a821d064a0fcc2cc82bd04b20afc36486cf034e053413e82f1036e10c4182414d8af208740db814d19be0cf20d3c25900510536178814c81b70c1c0e740ad815a280c06d83bd015a166c22a8579043a0e14133859907e6098413e848122b6069c37981af03960c94122854883db0dc41f080e723ce3ad206dc0ad14061154133826507a202b42cd82a3043a09ec13083bb058e07b406d8c2f07e606bc1cf804b0882436420b84328777087481e90250a8e0aec0d781b70609098601480ad88aa0964115859b065e0cc418d86f3077602b4221822b04e2087411d8267047a06bc19283f3039502b61de82590456121422186f304b208ac1388579054608742bf8265047a16641f9832504c202b43378fdf08550eee18d8331065e115412c822b04e2166c2bc82a3043a0f44812854700d6099413382bb077606dc0d78049060a043c22243bb8de615fc2cc83bb064a098431280930cde0b64096842a860f048409682b480bb08ac138821d057608ec133805c85431a8435185fd060d01ae150806a88ab0fdc1524443946e2aac52987ed0b7d08e611c8258882f423420b83248857039421584550886321466482db14b5110e6e9844288ab296464182db1985110e55e87611ac62b620efc42b192e077c22182db1685114e0dc875488a309641ced1ef07a106ce0d986910739113e79d8f370c763cfa226cf3b23ce3e72104cc531e623e2c2e58208888712c42578ce3192a0b6c534443985321b843758cee886f313c05c40238d82008a0d2c2fd034910ce562838e8177016c05d41519bee0c12067c6bf019d05360a88317029a2d5a183c031060d10b68f385ed1df10e061c080e500ea479c6c1442b9916334416d8a60883f3cfc8f38fa0881b069c206436986d22ec20c9c6bf0325106e6428b4106da3332209cf3923ce3e6a1d0c19509410d8e00a8e7a835b0d8c6c841938d8e1b3c13040f78666005a037c06f23ce064c1d0879d0e2e06b47758eab01ee3bba205cf6323ce3f1a1ffc6c70d9e1b4c13043fd997a3abc09a41ad835a06c475e42d585aa129a1f0ce9901ce3b3a1d2c28d0d5102960008009014a00b20a1c14300d9060e052818287471394811806480330064344439d9d86479c76e4361942e28241b08a0687273a840738ed48723281450b8a1513ba284436e8359840602e2066c0cd149d0c4e5048a1116fe285a0efc1df14b50b8610381fd13b50a16258828485a317ec305825e85270a4c12f82d10749)))) (q (q (ReplayFast.packedGroup 6 0xc040cb82f320fa2c5c29580a48007012400180150bfa1a84351852b0036163c011825f00620962024c02501f60054198832907ee0fcc001852b06060d9458b8801009202e423a84010832114c2a940b9804a390c00a833106360cbc19480cd00d2121427f80b90a4e0f448528258819b00941fb8e43002a0cc4197831b06520334001852b05fe2c5c2ce80b9185e3fe403a84ff04ba43a46c140cd804a005419883290de60cbc18d8003021e0e140664003802a0cc419780028243081c0e840c586fe0e142a94015802a0cb406240dd82ea005a04ec09d01b90056062832b004a04841fb83f306320c0c0e7801482430cac052410f8a56303472180fb10ce0a42086c32d005104261968a02820f03d42f640bf8d1e02fa07cc21b0541029e053834e81ef19d416740e986fe0b72070c01b05ad037e0a082f881b713e416c40cf843e098a05fc51b084d02e607d8e3f0de603a2052c3f70006009405c80a50632005600280148173000c06240a5804a000c6b4820d21521b041f98fdd014a041a00acafb002a2dba052d115039a064407c406d800a08a2011c52708f5000e194802507ee28842a9838501320fcc001801b185e11240c0843f026208440dc84530602008c12980db04760f445ab81af08b60292011c5790a4e157412a833f00da178c16380be803f025c270401596be2dac54382730171000e06f801f0006006c1f983bd0792005418c80e10b2a1bc401180cf0d560a342a4822b000a03dc51141078eaa2d7207bcb5f16d61fb454340e1863200145af839116d62bec5b78a8703f202e637380b8802b0fdc1e480df002e005206fc329003f007c062c0251ad1007e1fb801e80db008c400401f803e01b2059cbe305b62f6a036c0251441007e1f583c907960fcc23a80030422006c00f831b02a204c409182590456154c138823b037202cc01680a701321d5200fc3c907960052001c3f7020e03dc242802502120c64106801b07e60f2c1de80c5222a073c7ee8fdf031e037c070801f00da18a406780f90006092a084c329020d03861f983bd050e3f7c0708464820f009451080f787ee30ba070d08b01f61bc41d540df859a073206dc22b048208f422140d38132037c2a940bf8af2066c87c40b1944a306416d8bf8812f080c1704093836e302c5ef87ed181d02461eb8258811702140e440778d7e0ffa037c2db148101862b38bce80af0ad4128402581220f3401240459f3643a479c4025804a0244022832b002d01161948025804a15d436b80910b36011402b806f002e05d40bd817d010202141f983f70b62018422082a50036038404b821280df0244012804500f6074a030c07b0671015e0228a030122009402283cb01a6074a022c091008a05d42cc802500360a7402b85d7011205f41f984410051015e0488045011205f41f9817507cd01162cc80250122006c14e85af034a166c00b8253017e0fcc02285d70bf2005c129806f0036021c041859907960fdc1f5815f052a09ec03483031c5a04d41fe8556808b011403d8090808b0fcc048801704a616640d2802500360a7405f859b0122005c129806f010e020c2cc801b053a16bc1e583eb0302057c034804504f638b40ef8134808b04840f6402581220f2c02281a507ee0fcc048801b0b3609ec716802505fe0a9403b815502f60204044808506560c7401485ff08820c9402b85490d8e1b4c070802d01da04341ab839f00c208dc2034057a366092415d8057056901de01281a507ee024415282ff00f60fcc0228e2d0b26166400d859b002e094c041808706360ca410880770bfe110410c83250a921b4c04580970a0a0422045c27b060202c4076808b04ba01842268519085a0f54083408b871e0f7c1fe8157163a022c2a785ed08223d0203bc6f306ba0e1459240258122011403b802501120cac0144025834a0114048807700f60fcc71683f70b36005c129831b06521bcc043808304f60c141528381021e024c0124045834a0fac1fb83f30122166c0ba801701060114198831b065203dc06d80cc81ef006c13d80f7037a033207bc11114a21f740998227020201a4250838f026a054c0d6841a80f70cc407b4025860a111401282a305862c92012c087003609ec15281ab05f600948f68227058e01ec0d341ed8d921b3c17e8ada80df021c1eb826700dd06f664c81ae8147028c0cc82d3147106ae13582f307ad06961e08090814b029c05240bf810e02fc657826707ad058644c8a3c82873be40ae8e98817b011c1978132816b0d7c63440ad8d820e32048c3f70121028e16580a303ea2aca051c2cb17ca2fb2048c0ad01220cb42cd832b04f60f2419490450a4e0c8c18c80a306320ca41c88ac5211a0774184838d0db609f2051c0bd0721024605683c9015a166c04880a30b2602d4152827b02860994501414380360bb42e0864d0c620e7c1b8841f0052069410440b5985e00a2051c0ad0122149c191901f0146280c054c2c703e24362051c091015a4114293853d0646407c19e8a0306120c5c17e82ef00920c02048c0ad0ac6028c04880ad0036157419285ff1649028e04880a306060fcc71640a3865e02b4152826704ca0e142cd80910de615e400d85270a9609ec2bf855d064a028c2cf85d310c2006c2ff830300920b6403480b4812302b42cd825501520cbc048831b0199) (q (ReplayFast.packedGroup 6 0x2342064215819202ca0f7c3c904b10166312805880c719d40f740418082018a01dc5b70075084e5e48a2304262c3c10c8bd1042a086c5cc8bcd142a19740c38367219e2bb4055857f21b6247210dc42921fe115a10ccbb5015e288a109cbcd142a451c106c0c9031d011e023818f016508265808b0d05b627da0ffca0717220b6c5cb41f3865201c20f7c26d06a902ce0388329016301c405883310e2102c60588071065e0c6c0ec8133000a02cc50d41d9800a2f9c55240b1800a02c20c1c1830559075e786829f1dd1054e00d914b02a5035e02080d6807b00fc01e8c20813719e404d4199855e01c204ac04d012a0cd209fc03d053e48ca077c1ef0f6e19240464049809228e416d819881c7061c0af877f069503661df845c80e335a41968d690632075c0028a0116d607645bb87db10321dcc3f187d7040e288c3728b5d05622d7c1bd861b03e62a1c09f8fed22c645ec3c181370b6a153403880e3046a465c04980ef01b21d441a3835283e70cac6b441d9800a2dac5118d6908de0cac54341d7800a2db20d3c1251d89062e34686931f41018e0198c288013018c00440539dc6014c75d8e891e823d847a580e71009014e8f38ea11f8a0e4c0298fae82f701bc56541459ad2292c501405f8562062c14e4013802605ec8608d6880270514307801280932d6c02f846b08de324201dc03b0091067601d903e81df00ec077419380761cda0afc03b03b1036601d8738812700ec3f34013863605140bd815f098a43040c98303002603640a28603000a05ec197822b0125036606c85528327051417f915c82bf13146b88145800608c2093c00503e500ee26684cb09a232c401d84b7028900ee73c803b09a2132c0938ca708ea110201dc03b028b132c2688ca680773a0c0a2803b087a10d421d849f09421b1c0f291571cf1051626584d1194e0fac01d8435087639e426884cd099632c44c78145033a057c0c9419d807614a40b3415f8996134473c84cd19620f944c783b9035d019e0c9819d233d00ee0ff803b03ae00d40af80670a420e9c3ce8749034d057e10680671b42057c6d5403b83fe00ec106820900cd075e0ff803b041a019c0eb82099a7e388470987cf07da38120ebc21b03fe08340eb8e651b420104104821283af075c10c8d9b0796342210cc20d00ce01040af8d29079639720ebc20d00ce08646948dab0082075c1e68e6a8433019c29082188437019c29081ff007608346a88d4904330a2c259421387da39120afc52102be12ca104d12d1ced07fe01d820d07ea0fa46a88d3f1a8639dc3cf8793164e34ca093c4d1099639e420a8ca68077083401d820907920ef41e58e211bfe386419b8d16807707fc10c80670076083409382131c71049e2908127007641243c987990dee1f4c1d78e2b07d212cc71941ff843200ec106820907920f2c71b8e6b1a4a412480e81fe8413134426684cb1962082473c421980ce1484093803b041a0efc1de8b4504321e647358e490fa612cc1f48e628433019c2908127007608345a281d70f32397472087d309660fa472c41d7899e132c0eb4213968a40741d741d783ae2d12033c0671cda083626884cb000a009460042099b76329a033cdb100ce354c1d98e2683ff134426783b080cf389c03383ed1c99019e26884cd0ad20f6c3cf8793164d0026033823f0011014e28f8052800f0444254800683fb07f46168c3905b628ca0fec32916f100b6016841d045d07d630685fd056501d62cd86ae80d701ac12c400180ea00020c1c0750305064e03a8192801f01d4007400980ea002205dc0750175068603a81a083db01d41a6409f80ea027a04dc0750135058e03a8162802301d400841df863e3a520eac55719aa331c2588cc083a3186c0e78ffd0571073e0fb8718839b0b8c3c141bb8bfa183412f415380ea082c13b408f8962023a07acef921d23b9a01bc4af0cb606240fd878d0f121ccc3c2880f0eba06ec24d849902a603d42c08036818b00941544075818a01d40c7411781e6045a0e4c0770731070e1fa8fc8837f0ef47cb41218a360482085c0a90679036e7e2868f1f8d016628380da806301d402c401580620052011c1fd0045029e08580a681bf037c187419b88ce0f7206dc50d01b5054600d83a4829f12c45f482ab033503562b0847a80a7014c0df405580a600cc0a8822510721ea402a81ff0e7e1b946908e5a814b0a040524001805a0004140814f01a9032e0658a04837b0fd435741b5966e01bc4fe401784ae005a03ac07501560ada0d6d20b04f106ae07981b10e99064e0c9845c801b00340388af4834f148c019902080ab146402a813a834b146402a82c4833719741b38bd8832f1f1c1eb419185760a9a0c7c025055d05ee2cd834082eb147c13f415f8fa20e9a06ac46308be1afc36384a501a9055e0ab86eb1779055e5e386e51791054e371869a82a300cc5584141898a073a099c6e706b104c658083c31749048634681b50ed23fea087cb5f16de2a1c1ac8b6a81f71afc59140eb8d22108a007c00f062a0a22069c6c10d921aa2066cfc90b723f2a05cc2971e91029603b846481330fe47e1405b8c0238ba004c00900b6029a024c5b301d500c60ea8120802b075400a81ff149d008e0fb81c2802b07540908ac88007009404c80150006021c129808906520cc42a980d30586) (ReplayFast.packedGroup 6 0x277a01dc66d180900e63f6861b06f643143ec880f0fb620643b987290fae1bac237878317a6136c01c8de50b8e03cc039854f027a1d4c3a8872310061dac08e85f305d600ec6cc4051827a014403c413b827635d20a0c30102c104ee27482de826b0b6c05b412f9556294c18685be80db02dc047806c811b0fbc04640df853e1a4c1d1407780ee037a092c5b900010436198802e817b085405e402d8a5200b2084c02f08ad03e60018f2e81ef074c025403786da00da04ac0330129038e092815281af0de4071400984760022065c32f0006086c0648198808b07540728044811b03e4263406d800a03348f38f670b723d9202dc23301ee02b2025c04b0706280c5f7802f08520c6409980ca80970cac501402f821201c4001834100da00bc196808d07ea012c014402f865a00a4038818f00060c0c525832d000a016c030839f07ea07048f38413005e3cf2046c4810219022e09d91110119010615d82b2807b035c020803c8037006c04540438036010a04fc01b013d04b600d812c81ab006c06a412b80360722052c01b014901de00d8076821f006c0d7410b80360b4207cc01b05a903be00d822681bf006c3db40c180360a02056c01b04bd023e0478bc5050a2f02051cf3b21d23e72050c1f501f2064204dc7730325023e2438c5b050a12b4588408d8a263fdc0ba40898a2a46dc0f4407f8b7202da03ec025032d018e034832f08b1014e28c84eb08fd007e0958028802f0c0c00f801707920f3482f8063028e1934294818d065e0cac0294063802e0f241e6864d0a520634107832f063a014e191810b1405007e00b83c9079a436200cc0032341005e05980190aba000c0c7801700a619341e4852906520c6c13d801b07ea0fb409a812f1626097c0dd85d70bfe08b40ea40198c9a14a42b2853f0a7a0f2400187c7031e006c00c80c70f6d00663268019067a14a400b85e70a9606341098641102e1de43b8881d0f7e1f7c0ab80b70646000c153825b00a6007c5088b0b17722e2416980df16f643ec1888bca803319341e485290bce063404683230036014c1e2831910c20bfc10c830900cd005e17f8017040a0064194807d0182018c058407d802e0bfc29480190aba0ca432683c900fa20c4592407d8036097c2eb85d30466079423080688033081400b864d042e023429e801906322a84060833880330064036c18f00e1006617f80170c9a0cf40bb83c9042e02340368e9d0606014c1fa80a100fe09d400c807d211a18ca03fc2ff002e193419e817701420f2410b853f003614a487f80c701de028a00bc64d0a5206343268017015a005c194864d00da2b1400d85290bfe097c29f853d0c1e0c64194864d00060f24846916501361b6c03e819924220014153810e80db006c294806900ee077c0dd85fd011d005e03f830300a6005c03680c10112039405a40e9800a0dc2060c2ff003619342ff80d5067a1874024406d80fe014c326806d0c1e097400b8303016b050c07a815d21d23a12036c64d00060304036407f80fe02d40ec800316262aaa060cb13164902d603f864d015b0ca4046407f8c9a01fc1948ac506520f2400d864d0a5202b40ef85ff04be0c8c8468309070502b600d81bb02d2413a047c53f0a7603a40cd407f80fe06da044c01b0c9a0f240dd855d0a7e0d14034407f803617fc06a8a8e80fb0774056830880cf28dc52987fb1469014e1df83cd042a006c181864d00060f2429487b90282476c033806900a500f601e8ee8805b149c8d086ae800302dc05980010652321a000c00119760cc4667807f0f1a1f7c6648469033d00061988ccf00fe1e2c3b9878d00022b741bb8a5d00fa2d0c0fc81710636312c09b818902bd000619d8a5d00fa2d0c0fc8ccf0dd201fc3c687df0f5e00040ed8cc908fa0224661808f09be3344254866b005a1292044c0b519910006667807f0f1a01f45a18089199200040478cd08003333c37487df199211f43d78a5d00fa2d0c0fc80b51986137c254859b005a011c00040b58fbe01f40b58b428113052423e808902fd01fe374838714ba01f45a181f90b1a0e2459280b519a101f603e8329016d01f66438a5d041a292201cc61b03950006664801b07f601f46688039041603040ca83a1083a000203ec1490cd607840ac81db01020ee40bf846306064242016ca5d1952034484f814900360f4c1f1840322320ea40fe807d08c61afc03b802d010a069c1e88b4307d615840da402d9282107424e814908c61b1c35f807d07ca427c00d802d0372020403f81ed07a22d0c1f581b5842e12c41a18cd0833f0804664414d8cd6414205ac14d0169062652e80d1195105c60c3818918d2330c0cf8e9d039a312a08cc9f7142212c450b40b797662f1c0b88213016e11bc54d832b03ed02de0fb80b706562a6a05bcbc7016e2f3c0da81eb0fb6206439481f702e2084c37083191716186c3bb8119039d07de5e381b5016e2f3c038802517d200140da80b7179e2f1c47e88f90b5205145cb41b5836a01c20b8c171065a2e820b8c0b302e206d658681838982032461a4171816e2f3c0478bc6816f02bc038402b8dba07dc015846f016d05ae0fd84ad0a5d027e012808102e205ac1b7809f030505ee0da817b13fd06760b9821081fb061c32e819c81bf44fc1cd80fd01bd086e1978070818b099c04f80c48433))) (q (q (ReplayFast.packedGroup 6 0x447538edb01ce00cc00282210e8e1c54093800b02c900360068011003e03a414f8b70801b0034008801f01d20a7c032874510060c0c00e8e97106e3aa200fc0230066007a011c033182e1d14401800d0606000c002803b07da0fd401180bf1f9a3eec0c58db6804700747c58fa10382108a006c011007a305c3a3879b164e003401d80111d0203a400883f507da3a8c09f8e9e803f2fac60b400d801a004401e8c170e8e1e6c28f8822801b0074006801706090036021851f003a01140ae800d075a3e42006c32f008601140ae803708ce004401e8c170e821bec3a3870b0a3e0c6c1988329000606a4026804f001a008c002825901660e742dc801f05ca0c9c68d8a4b01162b041bd861b0a6203f2022c043007601140e180a3007604fc1f68fb6808b0044002803b007a01147cc805507ea3f02022c03b07ea004401e8c170e821bec01d8743008a1ff402940558b721a4c04540538b72037c6d483ed1f6901165e181be8087000c07a81d7003a0c142f3851f002e3c2c02a8f0500220ca412c806b016616e405082a7068203ba01dc32900060abc05840318c76014a00ec01d0062008400182fd05fe0ccc18e832b0172032c18f8073079205140214031803a00c417e82ff06360ca4022803b0aba158402b91d7088a288201dc045000a0bfc00180b904461d144018031003a0c6c1988a4b1626475c06a91e70bba0bf417f844501b200ea022c3c9003b011401080b700b6000c17e831d06560bfc0a291d7088a007202dc04500e20114010832b00e6032c2338029026a02bc18940458062004412c800305fe08f4296804500af0bd4056805f04de079c8844045865202c400882fd05fe00c411c80030a5a096411d823d0f8e0a9c08d804105ee0a0c02b4043804205548eb82fb088a03b45c98b0523860d7c07a403b85fe000c03184251f8e3e647de80db188d00c6018804a80730c74010403180060bfc18d8329007200ec2a987c7054e15742b0803102062c9201dc01108a100e61e4833106520c6c197801104b208ac2214031814e016c1f8402f811a010c0224027890600a2008c0110436009c04f80118166008401283410106009c1818329033a063c03e80110246041408083ed07ea0274250807514960112013c02f0436000c017832f00f6012c5258081010a0cac0398005016e05bc0be83cd01c643a41e08027041204d40ff8bfd02260d7c0c2909f03c6046400e80e1007500be0598021010e020c1e58005079a0ca4129807b00060d0487483c1004e063c06183f507ae06cc0708049029601e403b8c7f165e075406640279f863c1c7d7809903490086049831901260cb40138213005e0084106806e805f02940138093000a00c4196802f16bd00c618c8092805f04cc1094021806200845e58093004e0cb4109813306322e3a010c027189e024c05b8021142200bc0788a0721fe012a017c005140100860388027189e024c01880b7005e012c169821321fe008425880f100720c645c040218096000c5d480d10042096c1534021a1fe2e5416483671762068c62790fb01ae1dfc0108733011e165c055818e804304dc09c8b8900422ee2049c09700e600c405b813517fa024c18940a5800a2daa018c031004e000c7188bb1065a084c18c8133170501be585813315f900c605b807300e20b6c0578a0c804f2a6405b8a8f00de29dc0028a87022a43fc546802701e22a7c1bc80a50426000c0188319152e2a2c331861b078e2a42037c20d00dd02961968a8e80df001454340078d5e001c182406d821201bc085806c80df01bc08a80a5186d04260378115186101be0858109014a01ba085c331009504261c38a36814b07f40018e3080df04540b0806d80da01bc0028a1880df01b451d8115146201bc01b846f155208344fc406f865e012a036c06d000604541a0855280db01b408a806f164101b6025811514a60cbc555804b00561f02018c4bd0299009e1038203006d00662b1802e8027004c05881f30027004c00182a70032012c13490ff06560f240c78047042a1d643e3832d060614b41fa83ed0d5e0ef405284850246043c013838d03b6128403640278d7a1b041c5849f03420c0200cc32900270f2c00182af042a004c15381790032009c15d823b042200c2013c1ef0025007e01b8ab505b62ae200cc17900060abc10a886100260cc418d830308ce04445298aab025e16fc0bd822b039e0964395854b003220740e880751bca009c36e8ca08027007c0258003149601cc09a8109151e28445038b1b06be0d8400989f681df02cc1328b1c812f08340384093821211bc547402d805a39fa03cc3cf083a03ba039cb9f1a5601cc0c18b9c80e734ac00182a700e6096c0988d2b015e2e72039cd2b04ca012a01dc10b145d00de01d803713ea025c4f4403793e2279c03c807313da276c01b858c807727a400289df023a00ec4fa89ef13e200144ef811d21fe27842d1837d00e627b432d807913e21bac4ed86710d8a1f5c2048093027a0cb44f9413d8c3618644f18bf713d5047603c89db0046279404b89f500f2276c4f880f113dd025e00280af13bd01ce039809715560456194804a81e32fa43ec880f0e621f5c3bc84b10cba0d9c1a480f1022a418a04bc09713ea02bc4f4409793de01e404b89db139e053c4f24079800a08344ef4073800a) (ReplayFast.packedGroup 5 0x9c18d800f0796096424280c9018e0844060800900ba033c03d400f800a0094000800300021c3c16d81c6801b00140128167001a179c2ff82a70042003c1e5847504b200540338040801f0094006800502ce17fc15380210f8e09ec00d808700fa003c026804f00a2000c01b803f0275003e03c804900a61064095400d804a001413d818f001a00d41e582a70f8e0c1401382590072003c05786f28073060c108400f86360024007811b00f6015405d400f80de0d44031800e806b11240268003006e0dac1f78042801b00340c7401b80360f42013c0390679006e12c806b0081003623380fe800b08341978027004a0cbc0c78a730f8e0c7413d800d01ba006c1f683f5000a0bfc018807f003d0016357830503020bcc0728004801b0094153832f02aa0f447f2804b006a003403b839f00e2034a035c2b100d5012e158804a8083010403640678562019a042c0c500d9020e589806c81030ac40bd407b856206b2007c2b1001d01e615881b280ef02a4036405d80ba01b203ac1f100d901ce180806c80e30b9c036406f949601b2032c2b10b7d018e15880f680c30ac4592405f85622aaa02dc2b1146d015e1588a528007000c5ff4055857601b2029c26900d901460018f5e809f000c776404d80063d02022c0031d11010e0018f52807b000c7ae403b80063d8a01bc0031ec100d6132806c8067090c036400d80063cc40748035001900c60018f3d1ece3d1c77981ab01f1008e01a835b0d1a13b42be401f80063d140018ef101463cb40d58f64803b0ca419580208023000c05a8f36801b000c05180e900a23c62003c3b506090016001844f1e7a3cfc79a81211e71000e001800500e2001400e8021016e0abc15380c904b60cac03986ed001a0c0c0a282090016001c0ff400d800a0084157831d06560a9c12d80c9003a00441828017001a012c0a283d100163f9417380a8801b0abc00e83050bce0014010833304260cac039831d0192119c0a28209026a07fc0fd8a0506be186c1ba400b80e60184104877b03fd0016874800b000600440068ea7006600141108745100600747c9801f002e3f447cf83f501d63f2a00fc00d000600447538033000a08843a288031f9e007c786830300263f440188fc4803f0034001800b00223a9c019800504420fb47dc839507ea3f2c12c822b1f9e29cc3a387230e7e1bdc3ab801d1f260cbc19480f3012a007c7e8840f169206c47c18117020e05747df8fc5077a02c47d98341238a05ec108844b0576058a00fc003002200347538033000a088439f87651c3a00747c985c70ff2108468680891056061c8bd813702b6026a005c00d0006)) (q (ReplayFast.packedGroup 3 0x11401b804d0076008c01e40058096001c00180050041001e0258001005a001c19e8003004a1f1c019810f0051001e0128001031e0854153825b063a0934037800a800b00040b68173023e04a403a8085077e04b2001c20d00060f2400040038002005c001818f004a0a9c2b0855d065e0c6c18283b7088a01840db806f002206f4072400380020f240108001002e009418e8029028a001a000c01d021a001401280090026011c18182af0f8e03240068a510a5a01840008083000604ac034400d8026048c087902501220082004c025001a002417f818f07ea29cc0188125003d00260068005004a0abc15387c7060a) (ReplayFast.packedGroup 2 0x2cc00e8001079a000400c80030002063c10a8047000a095418d832f000e0204032805700c6017c0308123015e0504015805a800f001419780010ac2157412a8025002e000c00982fd031e08543e3804704f6020c03780d500b2001c05e8a51020203ec0a8802e800f004c09180730d9e1b242f28049038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26122 : (runProg 6 (evenMask 217) (s26122,get4 s26122 0) p26122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h92 h94 h98 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s26122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z4768 u20 20) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1998 u40 40),(R (R Z5393 u103 103) u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3003,(R Z6536 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u100 Z176 100),Z4050,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1079 24),(R Z4917 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u100 Z2282 100),(R Z5732 u42 42),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3184,(R Z6738 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R Z4248 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R Z5062 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2531 113),Z5930,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7123 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z4542 u120 120),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5235 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R (R Z6189 u82 82) u94 94),Z2768,Z2768⟩,⟨Z3596,(R Z7450 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4792 u42 42) u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2130,(R Z5416 u120 120),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z6563 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4108 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4941,Z1095,Z1095⟩,⟨Z2343,(R Z5751 u120 120),Z2343,Z2343⟩,⟨Z3208,(R Z6843 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u90 Z491 90),Z4312,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1425 92),(R Z5099 u120 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R (R Z7191 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z669,(R (R Z4657 u42 42) u112 112),Z669,Z669⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5265 u20 20) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),(R Z6219 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,(R (R Z7696 u94 94) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,(R (R Z4835 u72 72) u120 120),Z952,Z952⟩,⟨(R Z2184 u98 98),(R (R Z5503 u112 112) u120 120),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3095 u28 28),Z6611,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4164 u42 42),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z4999 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2392 102),(R (R Z5843 u42 42) u112 112),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3250 127),(R Z6915 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4428,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5174 u42 42) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z6064 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R Z7252 u82 82) u98 98),Z3489,Z3489⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5303 u20 20) u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2912,Z6280,Z2912,Z2912⟩,⟨Z3724,(R Z7759 u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4005 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,(R (R Z4888 u42 42) u72 72),Z1046,Z1046⟩,⟨Z2238,Z5662,Z2238,Z2238⟩,⟨(R u63 Z3138 63),Z6688,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4192 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R Z5041 u42 42),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R Z2479 u40 40),Z5862,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),Z7007,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4492,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1504,(R Z5196 u20 20),Z1504,Z1504⟩,⟨(R u100 Z2689 100),(R Z6128 u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3547,(R Z7285 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z745 79),(R Z4736 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z5346,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),Z6428,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R (R Z4773 u20 20) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R Z5398 u42 42),Z2083,Z2083⟩,⟨(R u90 Z3007 90),(R Z6546 u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u100 Z187 100),Z4060,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1083,(R Z4922 u20 20),Z1083,Z1083⟩,⟨Z2300,(R Z5736 u42 42),Z2300,Z2300⟩,⟨Z3190,(R Z6759 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z447 65),Z4268,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5068 u20 20),Z1355,Z1355⟩,⟨(R u113 Z2535 113),(R Z5963 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7133 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u28 28),(R (R Z5243 u20 20) u112 112),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2777 u38 38),(R (R Z6194 u82 82) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3615,Z7486,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R Z4797 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2135,Z5443,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6568 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4951,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2348,(R (R (R Z5820 u42 42) u103 103) u120 120),Z2348,Z2348⟩,⟨(R Z3225 u94 94),(R Z6847 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4340 u103 103),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5131 u42 42),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2569 113),Z6023,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R (R Z7216 u82 82) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z683,(R (R Z4664 u42 42) u120 120),Z683,Z683⟩,⟨Z1765,(R (R (R Z5288 u20 20) u103 103) u112 112),Z1765,Z1765⟩,⟨(R u63 Z2824 63),(R Z6226 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3668,(R Z7719 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z3978 u72 72),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z964,(R (R Z4852 u42 42) u72 72),Z964,Z964⟩,⟨(R Z2188 u98 98),(R Z5605 u120 120),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u92 Z3106 92),Z6619,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u102 Z293 102),Z4172,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1184 24),(R Z5008 u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2401,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6935 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4452,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,Z5178,Z1470,Z1470⟩,⟨Z2645,Z6087,Z2645,Z2645⟩,⟨Z3496,(R (R Z7256 u82 82) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z719,(R Z4716 u112 112),Z719,Z719⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5308 u20 20) u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2926 49),(R Z6306 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3737,(R Z7763 u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4020 u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1053,(R (R Z4894 u72 72) u112 112),Z1053,Z1053⟩,⟨Z2248,(R (R Z5690 u42 42) u120 120),Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6700,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4208 u20 20),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1259 u26 26),Z5045,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z5869 u112 112) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z7043 u82 82) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4502 u120 120),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1514,(R Z5202 u20 20),Z1514,Z1514⟩,⟨(R u49 Z2706 49),Z6140,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R Z7289 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4744 u42 42) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5352,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2966,Z6448,Z2966,Z2966⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R (R Z4780 u20 20) u72 72) u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z2107 u42 42),(R Z5402 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z3011 90),(R Z6554 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4076,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R (R Z4929 u20 20) u103 103),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2304,Z5741,Z2304,Z2304⟩,⟨Z3196,(R Z6763 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z459,(R Z4288 u42 42),Z459,Z459⟩,⟨(R u92 Z1369 92),(R Z5072 u20 20),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4636 u103 103) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5247 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2788,(R Z6202 u82 82),Z2788,Z2788⟩,⟨Z3620,(R Z7594 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4802 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2168,(R Z5460 u112 112),Z2168,Z2168⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨Z261,Z4140,Z261,Z261⟩,⟨Z1129,(R Z4963 u120 120),Z1129,Z1129⟩,⟨Z2364,(R (R Z5828 u103 103) u112 112),Z2364,Z2364⟩,⟨(R Z3229 u94 94),(R Z6901 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4356 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5137,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2595 49),(R Z6034 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z690,(R Z4680 u112 112),Z690,Z690⟩,⟨(R Z1787 u36 36),(R (R (R Z5294 u20 20) u42 42) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6231 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3688,(R Z7738 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R (R Z4856 u72 72) u120 120),Z969,Z969⟩,⟨Z2203,Z5641,Z2203,Z2203⟩,⟨(R u92 Z3115 92),Z6656,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4180 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),(R Z5030 u103 103),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5851 u42 42) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6987 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5183 u112 112),Z1491,Z1491⟩,⟨(R Z2668 u36 36),Z6095,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3503,(R Z7263 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R Z723 u94 94),(R Z4724 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z5312 u20 20),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u49 Z2932 49),Z6338,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R Z7768 u98 98),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z146,(R Z4032 u72 72),Z146,Z146⟩,⟨Z1070,(R (R Z4900 u72 72) u112 112),Z1070,Z1070⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5698 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4228 u20 20) u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),Z5050,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2520 49),Z5874,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R Z7050 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z602,Z4510,Z602,Z602⟩,⟨(R Z1522 u26 26),(R Z5207 u20 20),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2719 49),Z6164,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7296 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4748 u72 72) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),(R Z5365 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6504 u94 94),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4784 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2113,(R (R Z5412 u112 112) u120 120),Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R Z6559 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4098,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1091 24),(R (R Z4933 u20 20) u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2318,(R (R Z5747 u112 112) u120 120),Z2318,Z2318⟩,⟨Z3200,(R (R Z6829 u94 94) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z481 u42 42),(R Z4302 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5085 u120 120),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2545 49),(R Z5992 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R (R Z7177 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z657 79),(R Z4648 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5256 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2798 102),(R Z6214 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3637,(R (R Z7692 u94 94) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R (R Z4810 u72 72) u120 120),Z948,Z948⟩,⟨Z2175,(R (R Z5491 u42 42) u120 120),Z2175,Z2175⟩,⟨Z3083,Z6595,Z3083,Z3083⟩⟩,⟨⟨(R Z271 u38 38),Z4148,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1148,(R Z4988 u120 120),Z1148,Z1148⟩,⟨Z2380,(R (R Z5839 u42 42) u112 112),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z6908 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1439 92),Z5146,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2610 49),Z6052,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R (R Z7244 u82 82) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨(R u100 Z1800 100),(R (R Z5299 u20 20) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u24 Z2872 24),(R Z6256 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3706,(R Z7746 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3992 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4884 u42 42) u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2214,Z5658,Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z6675,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R Z5037 u42 42),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2475 u40 40),(R (R Z5857 u112 112) u120 120),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3263 127),(R Z6998 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z574,Z4472,Z574,Z574⟩,⟨(R Z1497 u94 94),(R Z5191 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6104 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3521,(R Z7270 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z4732,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1891,Z5326,Z1891,Z1891⟩,⟨(R u113 Z2947 113),(R Z6410 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4040 u72 72) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1075,Z4909,Z1075,Z1075⟩,⟨Z2272,(R Z5704 u112 112),Z2272,Z2272⟩,⟨Z3175,Z6727,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4241 u20 20) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1274,(R Z5055 u120 120),Z1274,Z1274⟩,⟨(R u113 Z2527 113),(R Z5914 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R (R Z7118 u94 94) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u92 Z607 92),Z4532,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5215 u20 20) u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6174 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z7359 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R Z4753 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1970 102),(R Z5369 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z2995 90),(R Z6528 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R (R Z4769 u20 20) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1999 u40 40),(R (R Z5394 u103 103) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u90 Z3004 90),(R Z6538 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u100 Z177 100),Z4052,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1080 24),(R Z4918 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u100 Z2283 100),(R Z5733 u42 42),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3185,Z6744,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),(R Z4252 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5065 u20 20) u103 103),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2532 113),Z5956,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z7124 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),(R Z4544 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5240 u20 20) u42 42),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z6190 u82 82) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,(R Z7451 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4793 u72 72),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2131,Z5417,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R Z6564 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4112 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R Z4945 u42 42),Z1112,Z1112⟩,⟨Z2344,Z5752,Z2344,Z2344⟩,⟨Z3214,(R Z6844 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z495 90),Z4320,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1428 92),Z5116,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u49 Z2550 49),Z6017,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7197 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z671,(R (R Z4658 u42 42) u112 112),Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5266 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R Z6220 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7707 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3946 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R Z4838 u72 72),Z960,Z960⟩,⟨Z2185,(R Z5504 u112 112),Z2185,Z2185⟩,⟨(R Z3096 u28 28),Z6612,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u102 Z283 102),Z4166,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),Z5001,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2393,(R (R Z5844 u42 42) u120 120),Z2393,Z2393⟩,⟨(R u127 Z3251 127),(R Z6916 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4440 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,(R (R Z5175 u42 42) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2633 113),Z6071,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z7253 u82 82) u98 98),Z3491,Z3491⟩⟩,⟨⟨Z708,Z4708,Z708,Z708⟩,⟨(R u100 Z1852 100),(R (R Z5304 u20 20) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2917 49),Z6288,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3729,(R Z7760 u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,(R (R Z4890 u72 72) u112 112),Z1048,Z1048⟩,⟨Z2240,(R Z5687 u42 42),Z2240,Z2240⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4194 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R (R Z5863 u112 112) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7029,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z587,Z4496,Z587,Z587⟩,⟨Z1508,(R Z5197 u20 20),Z1508,Z1508⟩,⟨(R u100 Z2693 100),(R Z6130 u98 98),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3551,(R Z7286 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R Z5349 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),Z6432,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4776 u20 20) u72 72) u103 103),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2095,(R (R Z5399 u42 42) u112 112),Z2095,Z2095⟩,⟨Z3008,(R Z6548 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R Z188 u72 72),Z4064,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1084,(R Z4924 u20 20),Z1084,Z1084⟩,⟨Z2301,(R Z5737 u42 42),Z2301,Z2301⟩,⟨Z3191,(R Z6760 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z449 65),Z4270,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R (R Z5069 u20 20) u112 112),Z1357,Z1357⟩,⟨(R u113 Z2537 113),(R Z5964 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7134 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4624 u42 42) u103 103),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u92 Z1651 92),(R (R Z5244 u20 20) u120 120),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2778 u38 38),(R (R Z6196 u82 82) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3616,(R (R Z7578 u94 94) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4798 u72 72),Z917,Z917⟩,⟨Z2163,(R Z5447 u42 42),Z2163,Z2163⟩,⟨(R u127 Z3062 127),Z6571,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4124 u20 20),Z247,Z247⟩,⟨(R (R Z1126 u88 88) u94 94),Z4955,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2351,(R (R Z5822 u42 42) u103 103),Z2351,Z2351⟩,⟨(R Z3226 u94 94),(R Z6884 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4344 u42 42),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5134 u112 112),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2572 113),Z6024,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,(R Z7222 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z686,(R Z4668 u42 42),Z686,Z686⟩,⟨Z1783,(R (R (R Z5289 u20 20) u103 103) u120 120),Z1783,Z1783⟩,⟨(R u63 Z2826 63),(R Z6227 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R Z7723 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u72 72),Z88,Z88⟩,⟨Z965,(R Z4853 u72 72),Z965,Z965⟩,⟨Z2189,(R (R Z5635 u42 42) u120 120),Z2189,Z2189⟩,⟨(R u92 Z3110 92),Z6624,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4174 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1185 24),(R Z5009 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5848 u42 42) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6941,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4456 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z5179 u112 112),Z1471,Z1471⟩,⟨Z2647,Z6088,Z2647,Z2647⟩,⟨Z3498,(R Z7260 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z720 u94 94),(R Z4718 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5309 u20 20) u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2927 49),(R Z6310 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3739,(R Z7764 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4024 u42 42) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,(R (R Z4895 u72 72) u120 120),Z1057,Z1057⟩,⟨Z2249,(R Z5692 u42 42),Z2249,Z2249⟩,⟨(R u127 Z3153 127),Z6703,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4210 u20 20),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1260 u26 26),Z5046,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z5870 u112 112) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7045 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z593,(R Z4504 u120 120),Z593,Z593⟩,⟨Z1515,(R (R Z5204 u20 20) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R Z7290 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R Z4745 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5356 u42 42),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2976,(R (R Z6494 u94 94) u98 98),Z2976,Z2976⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2108 u42 42),(R Z5404 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3012,(R Z6555 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z206 1),Z4078,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1088 24),(R (R Z4930 u20 20) u42 42),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2313,Z5742,Z2313,Z2313⟩,⟨Z3197,Z6790,Z3197,Z3197⟩⟩,⟨⟨Z460,Z4296,Z460,Z460⟩,⟨(R u92 Z1375 92),Z5073,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2542 49),(R Z5988 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,Z7163,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4638 u103 103) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5251 u20 20) u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2789 102),(R Z6204 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3632,(R Z7595 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),(R (R Z4806 u42 42) u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2169,(R Z5461 u120 120),Z2169,Z2169⟩,⟨Z3073,Z6587,Z3073,Z3073⟩⟩,⟨⟨Z268,Z4142,Z268,Z268⟩,⟨(R u24 Z1130 24),Z4964,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z5832 u103 103) u112 112) u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z6902 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z507,(R Z4358 u120 120),Z507,Z507⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5141 u42 42),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2596 49),(R Z6035 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R Z7239 u82 82) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4682 u120 120),Z691,Z691⟩,⟨(R Z1788 u36 36),(R (R (R Z5295 u20 20) u42 42) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,(R Z6232 u82 82),Z2860,Z2860⟩,⟨Z3697,(R Z7739 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3987 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1004 92),(R Z4857 u72 72),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2204,(R (R Z5647 u112 112) u120 120),Z2204,Z2204⟩,⟨(R u92 Z3117 92),Z6660,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4182,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),(R (R Z5032 u103 103) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5853 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6990 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z562,Z4466,Z562,Z562⟩,⟨(R Z1494 u94 94),Z5185,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2669 u20 20),Z6099,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,(R Z7267 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),(R Z4726 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z5315,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z6342,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,Z7844,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4034 u72 72) u112 112),Z152,Z152⟩,⟨Z1071,(R (R Z4901 u72 72) u120 120),Z1071,Z1071⟩,⟨(R (R Z2266 u36 36) u42 42),Z5701,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6714 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4232 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R (R Z5051 u112 112) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2524 49),Z5882,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7051 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u92 Z603 92),Z4512,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1525 u26 26),(R Z5209 u20 20),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2724,Z6168,Z2724,Z2724⟩,⟨Z3575,(R Z7344 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z4749 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5366 u42 42),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6512 u94 94),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2115,(R Z5413 u112 112),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z6560 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4100,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1092 24),(R (R Z4934 u20 20) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2319,(R Z5748 u112 112),Z2319,Z2319⟩,⟨Z3201,(R Z6835 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4304 u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5087,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7184 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),(R Z4652 u42 42),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2799 102),(R Z6215 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3639,(R (R Z7693 u94 94) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R Z4811 u72 72),Z949,Z949⟩,⟨Z2178,(R Z5495 u112 112),Z2178,Z2178⟩,⟨Z3085,Z6596,Z3085,Z3085⟩⟩,⟨⟨(R Z272 u38 38),(R Z4158 u103 103),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨Z2381,(R (R Z5840 u42 42) u120 120),Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z6912 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4422,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u92 Z1440 92),(R Z5166 u103 103),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2621 113),(R Z6058 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z7245 u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z695,(R Z4696 u112 112),Z695,Z695⟩,⟨(R Z1817 u103 103),(R (R Z5300 u20 20) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u24 Z2874 24),Z6264,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3716,(R Z7747 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4000 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R (R Z4885 u42 42) u72 72) u112 112),Z1023,Z1023⟩,⟨Z2230,(R Z5659 u112 112),Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6676,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4189 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1202 24),(R (R Z5038 u42 42) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2476 u40 40),(R Z5858 u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3264,(R Z6999 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z576,(R Z4484 u103 103),Z576,Z576⟩,⟨Z1499,Z5192,Z1499,Z1499⟩,⟨(R u100 Z2681 100),Z6108,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3524,(R Z7278 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),Z5341,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6412 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4044 u72 72),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1076,Z4910,Z1076,Z1076⟩,⟨(R u100 Z2276 100),(R Z5706 u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3177,Z6729,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4242 u20 20) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R Z5057 u20 20),Z1287,Z1287⟩,⟨(R u113 Z2528 113),(R Z5915 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7119 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u92 Z608 92),Z4536,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5218 u20 20) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6176 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7360 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),(R Z4755 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5370 u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2997,(R Z6532 u94 94),Z2997,Z2997⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z4771 u20 20) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R Z5395 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3005,(R Z6539 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u100 Z182 100),(R Z4056 u20 20),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1081,Z4920,Z1081,Z1081⟩,⟨(R Z2291 u112 112),(R (R Z5734 u42 42) u112 112),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3187,(R (R Z6753 u82 82) u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5066 u20 20) u42 42),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z7128 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z620 15),Z4546,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5241 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2775,(R (R Z6191 u82 82) u94 94),Z2775,Z2775⟩,⟨Z3613,Z7481,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R (R Z4795 u72 72) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2133,Z5432,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z6566 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4949 u120 120),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2345,(R (R Z5817 u42 42) u103 103),Z2345,Z2345⟩,⟨Z3220,(R Z6845 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z497 90),Z4326,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 Z1429 92),(R Z5124 u120 120),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2551 49),Z6019,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z7198 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z677,(R (R Z4660 u42 42) u112 112),Z677,Z677⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5267 u20 20),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2820 63),(R Z6222 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,(R Z7708 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R Z4845 u72 72) u112 112),Z961,Z961⟩,⟨(R Z2186 u98 98),(R Z5506 u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3097 u28 28),Z6615,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u102 Z291 102),Z4168,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),(R Z5005 u42 42),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2394 102),(R Z5845 u42 42),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z6929,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4444 u42 42),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1457,(R Z5176 u42 42),Z1457,Z1457⟩,⟨(R u113 Z2635 113),Z6080,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z7254 u82 82) u98 98),Z3493,Z3493⟩⟩,⟨⟨Z715,(R (R Z4710 u112 112) u120 120),Z715,Z715⟩,⟨(R u100 Z1853 100),(R Z5306 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R Z7761 u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1051,(R (R Z4891 u72 72) u120 120),Z1051,Z1051⟩,⟨Z2241,(R Z5688 u42 42),Z2241,Z2241⟩,⟨Z3149,Z6695,Z3149,Z3149⟩⟩,⟨⟨Z364,(R Z4196 u20 20),Z364,Z364⟩,⟨Z1247,(R Z5043 u112 112),Z1247,Z1247⟩,⟨(R u49 Z2510 49),(R Z5864 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7034,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4498 u112 112),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1509,(R (R Z5200 u20 20) u103 103),Z1509,Z1509⟩,⟨(R Z2695 u120 120),(R Z6132 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3553,(R Z7287 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R Z4739 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),Z5350,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,Z6436,Z2961,Z2961⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3845,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4777 u20 20) u42 42) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2096,(R (R Z5400 u42 42) u120 120),Z2096,Z2096⟩,⟨(R u90 Z3009 90),(R Z6550 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z194,Z4072,Z194,Z194⟩,⟨Z1085,(R Z4925 u20 20),Z1085,Z1085⟩,⟨Z2302,(R Z5739 u112 112),Z2302,Z2302⟩,⟨Z3194,(R Z6761 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4272,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u28 28),(R (R Z5070 u20 20) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2538 113),Z5968,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R Z7135 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),(R Z4628 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5245 u20 20),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2779 u38 38),(R Z6198 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3618,(R Z7583 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R Z4800 u72 72),Z934,Z934⟩,⟨Z2165,(R Z5457 u42 42),Z2165,Z2165⟩,⟨(R u127 Z3063 127),Z6572,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,Z4132,Z249,Z249⟩,⟨(R (R Z1127 u82 82) u94 94),Z4960,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2352,(R (R Z5824 u103 103) u112 112),Z2352,Z2352⟩,⟨(R Z3227 u94 94),(R Z6891 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u90 Z502 90),Z4348,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5135 u120 120),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6028,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3439,(R Z7224 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z688,(R Z4672 u42 42),Z688,Z688⟩,⟨Z1785,(R (R Z5292 u20 20) u42 42),Z1785,Z1785⟩,⟨(R u127 Z2847 127),(R Z6228 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7730 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3982 u20 20) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z966,(R Z4854 u72 72),Z966,Z966⟩,⟨Z2191,(R Z5639 u112 112),Z2191,Z2191⟩,⟨(R u92 Z3112 92),Z6627,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z300,(R Z4176 u112 112),Z300,Z300⟩,⟨(R u24 Z1186 24),Z5010,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5849 u42 42) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6944,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4458 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,Z5181,Z1473,Z1473⟩,⟨Z2652,Z6092,Z2652,Z2652⟩,⟨Z3500,(R Z7261 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u94 94),(R Z4720 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5310 u20 20) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2929 49),(R Z6312 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3741,(R Z7765 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z139,(R Z4028 u72 72),Z139,Z139⟩,⟨Z1058,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1058,Z1058⟩,⟨Z2252,(R Z5694 u112 112),Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4212 u20 20),Z406,Z406⟩,⟨(R u90 Z1262 90),(R Z5047 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2518 49),(R Z5871 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z7048 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u92 Z594 92),Z4506,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1516,(R (R Z5205 u20 20) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2712 49),Z6152,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,(R Z7291 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R Z4746 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5360 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2986 u42 42),(R (R Z6496 u94 94) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4782 u20 20) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2110,(R Z5405 u120 120),Z2110,Z2110⟩,⟨Z3018,(R Z6556 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z207 1),(R Z4092 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1089 24),(R Z4931 u20 20),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2314,(R Z5743 u112 112),Z2314,Z2314⟩,⟨Z3198,Z6791,Z3198,Z3198⟩⟩,⟨⟨Z470,(R Z4298 u112 112),Z470,Z470⟩,⟨(R u92 Z1376 92),Z5076,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2543 49),(R Z5990 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7164,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4640 u103 103) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5254 u20 20) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2796 102),(R Z6210 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3633,Z7623,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4807 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2172,Z5462,Z2172,Z2172⟩,⟨Z3074,Z6588,Z3074,Z3074⟩⟩,⟨⟨(R Z269 u38 38),Z4144,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1141,Z4980,Z1141,Z1141⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5833 u103 103) u112 112),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R Z4360 u120 120),Z512,Z512⟩,⟨(R u92 Z1437 92),(R Z5144 u112 112),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u49 Z2597 49),(R Z6036 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7240 u82 82) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4684 u120 120),Z692,Z692⟩,⟨(R Z1789 u36 36),(R (R Z5296 u20 20) u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u24 Z2866 24),Z6244,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3701,(R Z7744 u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3988 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1005 92),(R Z4858 u72 72),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2210,(R Z5651 u120 120),Z2210,Z2210⟩,⟨Z3118,Z6668,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z318 15),Z4184,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),(R Z5034 u103 103),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5854 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6996 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,Z4468,Z565,Z565⟩,⟨(R Z1495 u94 94),(R (R Z5187 u112 112) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6100,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3506,(R Z7268 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),(R Z4728 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z5316,Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,Z7847,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4036 u72 72) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,(R (R Z4902 u72 72) u120 120),Z1072,Z1072⟩,⟨(R u100 Z2270 100),(R (R Z5702 u112 112) u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u127 Z3165 127),(R Z6720 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4236 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),(R Z5053 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2525 113),(R Z5886 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7077,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z605 92),(R Z4524 u103 103),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1553,(R Z5210 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2727 113),(R Z6170 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R Z7351 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z758,(R Z4750 u72 72),Z758,Z758⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5367,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6520 u94 94),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2122,(R Z5414 u112 112),Z2122,Z2122⟩,⟨(R u63 Z3031 63),(R Z6561 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R Z4935 u20 20),Z1093,Z1093⟩,⟨Z2339,(R Z5749 u112 112),Z2339,Z2339⟩,⟨Z3202,(R Z6837 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4306,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5090,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2547 49),Z6000,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7185 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R Z4654 u42 42),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5261 u20 20) u42 42),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u120 120),(R Z6216 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3641,(R (R Z7694 u94 94) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,(R Z4812 u72 72),Z950,Z950⟩,⟨Z2181,(R Z5496 u120 120),Z2181,Z2181⟩,⟨Z3088,Z6600,Z3088,Z3088⟩⟩,⟨⟨(R Z273 u38 38),(R Z4160 u103 103),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,(R Z4995 u42 42),Z1168,Z1168⟩,⟨(R u102 Z2382 102),(R Z5841 u42 42),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),(R Z6913 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4424,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u92 Z1445 92),(R Z5170 u103 103),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2622 113),(R Z6062 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z7246 u82 82) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z696,(R Z4698 u120 120),Z696,Z696⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5301 u20 20),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u24 Z2877 24),Z6272,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3719,(R Z7754 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4002 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,(R (R (R Z4886 u42 42) u72 72) u120 120),Z1044,Z1044⟩,⟨Z2236,(R Z5660 u120 120),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z6683,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4190 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5039 u42 42) u120 120),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2477,(R Z5859 u112 112),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R Z7000 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z580,(R Z4486 u42 42),Z580,Z580⟩,⟨Z1502,(R Z5193 u20 20),Z1502,Z1502⟩,⟨(R u100 Z2683 100),Z6120,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3525,(R Z7283 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4734 u20 20) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z5344 u103 103),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4046 u72 72),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u24 Z1077 24),Z4915,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u100 Z2277 100),Z5707,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3182,(R Z6731 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4243 u20 20) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5060 u20 20),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2529 113),Z5918,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7120 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u92 Z611 92),(R Z4538 u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5219 u20 20) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6182 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7439 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z762 15),(R Z4757 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,Z5371,Z1989,Z1989⟩,⟨(R u90 Z2998 90),(R Z6534 u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4772 u20 20) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R Z5397 u42 42),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3006 90),(R Z6540 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u100 Z183 100),Z4058,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1082,(R Z4921 u20 20),Z1082,Z1082⟩,⟨Z2295,(R (R Z5735 u42 42) u120 120),Z2295,Z2295⟩,⟨Z3189,(R (R Z6754 u82 82) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z446 65),Z4264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5067 u20 20),Z1341,Z1341⟩,⟨(R u113 Z2534 113),(R Z5962 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R Z7132 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5242 u20 20),Z1606,Z1606⟩,⟨(R Z2776 u38 38),(R (R Z6192 u82 82) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3614,Z7484,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4796 u72 72) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2134,(R Z5440 u120 120),Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z6567 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4950,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2347,(R (R (R Z5819 u42 42) u103 103) u112 112),Z2347,Z2347⟩,⟨Z3224,(R Z6846 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z498,Z4328,Z498,Z498⟩,⟨(R u92 Z1430 92),Z5127,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2568 113),Z6022,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,(R Z7200 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z680,(R (R Z4661 u42 42) u120 120),Z680,Z680⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5286 u20 20) u103 103),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2821 63),(R Z6224 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3666,(R Z7718 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4851 u72 72) u103 103),Z962,Z962⟩,⟨(R Z2187 u98 98),(R Z5507 u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u92 Z3101 92),Z6616,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u102 Z292 102),Z4170,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1180 u88 88),Z5006,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2397 u112 112),(R Z5846 u42 42),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3253 127),Z6930,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4448,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1466,(R Z5177 u42 42),Z1466,Z1466⟩,⟨(R u113 Z2636 113),Z6084,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7255 u82 82) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4712 u112 112) u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1854 100),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2921 49),Z6298,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R Z7762 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4008 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1052,(R Z4892 u72 72),Z1052,Z1052⟩,⟨Z2242,(R (R Z5689 u42 42) u112 112),Z2242,Z2242⟩,⟨(R u127 Z3151 127),Z6696,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4204 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1256 u26 26),(R Z5044 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2511 49),(R Z5865 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4500 u112 112),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1510,(R (R Z5201 u20 20) u42 42),Z1510,Z1510⟩,⟨Z2700,Z6136,Z2700,Z2700⟩,⟨Z3555,(R Z7288 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),(R Z4740 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1923 u103 103),Z5351,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2965,Z6442,Z2965,Z2965⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),(R (R Z4778 u20 20) u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2104 u42 42),(R Z5401 u42 42),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u90 Z3010 90),(R Z6552 u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z200 1),Z4074,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R Z4926 u20 20),Z1086,Z1086⟩,⟨Z2303,(R Z5740 u120 120),Z2303,Z2303⟩,⟨Z3195,(R Z6762 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R Z4284 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u28 28),(R Z5071 u20 20),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2540 113),Z5978,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,Z7147,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4634 u103 103) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5246 u20 20),Z1659,Z1659⟩,⟨(R u102 Z2787 102),(R Z6200 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,(R Z7592 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z4801 u72 72),Z935,Z935⟩,⟨Z2166,Z5458,Z2166,Z2166⟩,⟨Z3068,Z6580,Z3068,Z3068⟩⟩,⟨⟨Z258,Z4138,Z258,Z258⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4962 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2358,(R Z5826 u103 103),Z2358,Z2358⟩,⟨(R Z3228 u94 94),Z6896,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u90 Z504 90),Z4352,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5136,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2594,Z6032,Z2594,Z2594⟩,⟨Z3451,(R Z7225 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨(R Z1786 u36 36),(R (R Z5293 u20 20) u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6230 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7736 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3984 u20 20) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z967,(R (R Z4855 u72 72) u112 112),Z967,Z967⟩,⟨Z2193,(R Z5640 u120 120),Z2193,Z2193⟩,⟨(R u92 Z3113 92),Z6628,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4178 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1190 24),Z5011,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5850 u42 42) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6982 u94 94) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4460 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5182,Z1490,Z1490⟩,⟨Z2658,Z6094,Z2658,Z2658⟩,⟨Z3501,(R Z7262 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R Z722 u94 94),(R Z4721 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1864 100),(R (R Z5311 u20 20) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2930 49),Z6332,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3742,(R Z7766 u98 98),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u72 72),Z141,Z141⟩,⟨Z1064,(R (R Z4899 u72 72) u112 112),Z1064,Z1064⟩,⟨Z2261,Z5696,Z2261,Z2261⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4224 u20 20) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),Z5049,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2519 49),(R Z5872 u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3274 63),(R Z7049 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u92 Z599 92),Z4508,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1520,(R Z5206 u20 20),Z1520,Z1520⟩,⟨(R u49 Z2717 49),Z6156,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3561,(R Z7292 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4747 u72 72) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z5362,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6502 u94 94),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4783 u20 20) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2112,Z5406,Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R Z6558 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4096 u42 42),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1090 24),(R Z4932 u20 20),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2315,(R Z5744 u120 120),Z2315,Z2315⟩,⟨Z3199,(R Z6808 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R Z480 u26 26),(R Z4300 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,(R Z5081 u42 42),Z1393,Z1393⟩,⟨(R u49 Z2544 49),(R Z5991 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7165,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z656 79),(R Z4644 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u20 20) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2797,(R Z6212 u82 82),Z2797,Z2797⟩,⟨Z3635,(R (R Z7688 u94 94) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z4809 u72 72) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2174,Z5463,Z2174,Z2174⟩,⟨Z3082,Z6591,Z3082,Z3082⟩⟩,⟨⟨(R Z270 u38 38),Z4146,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1142,Z4985,Z1142,Z1142⟩,⟨(R u102 Z2379 102),(R Z5838 u42 42),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3236 63),(R (R Z6907 u82 82) u98 98),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4364,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1438 92),(R Z5145 u120 120),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2598 49),Z6042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z7243 u82 82) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨(R u100 Z1799 100),(R (R Z5297 u20 20) u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2870,(R Z6254 u98 98),Z2870,Z2870⟩,⟨Z3703,(R Z7745 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3990 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1016 92),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2212,(R Z5656 u42 42),Z2212,Z2212⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),Z4186,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),(R Z5036 u42 42),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2470,Z5855,Z2470,Z2470⟩,⟨(R u127 Z3261 127),(R Z6997 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R Z1496 u94 94),(R Z5189 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6102 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,(R Z7269 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),Z4730,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1886,(R Z5324 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R Z6408 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,Z7848,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4038 u72 72) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1074,(R Z4904 u20 20),Z1074,Z1074⟩,⟨Z2271,(R Z5703 u112 112),Z2271,Z2271⟩,⟨(R u127 Z3166 127),(R Z6721 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4240 u20 20) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1271 90),(R Z5054 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2526 113),Z5890,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7078,Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4528 u42 42),Z606,Z606⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5211 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6172 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R Z7357 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4751 u20 20) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5368,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2994,(R Z6526 u94 94),Z2994,Z2994⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4791 u72 72) u103 103),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R Z5415 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R Z6562 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4106 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R Z4936 u20 20),Z1094,Z1094⟩,⟨Z2342,(R Z5750 u120 120),Z2342,Z2342⟩,⟨Z3203,(R Z6840 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u90 Z488 90),Z4308,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5091,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2548 49),Z6008,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3415,(R Z7186 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z660 79),(R Z4656 u42 42),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5264 u20 20) u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2806,(R Z6218 u82 82),Z2806,Z2806⟩,⟨Z3642,(R (R Z7695 u94 94) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3902,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,(R Z4827 u72 72),Z951,Z951⟩,⟨(R Z2183 u98 98),Z5497,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3094 u28 28),Z6608,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z281,(R Z4162 u42 42),Z281,Z281⟩,⟨Z1171,Z4996,Z1171,Z1171⟩,⟨(R u102 Z2391 102),(R Z5842 u42 42),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3249 127),(R Z6914 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4426,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R Z5173 u42 42),Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z6063 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7247 u82 82) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z697,(R Z4700 u120 120),Z697,Z697⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5302 u20 20),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2880 u40 40),Z6276,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,(R Z7757 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4004 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1045,(R (R Z4887 u42 42) u72 72),Z1045,Z1045⟩,⟨Z2237,Z5661,Z2237,Z2237⟩,⟨(R u63 Z3136 63),Z6684,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z354,(R Z4191 u20 20),Z354,Z354⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5040 u42 42),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R Z2478 u40 40),(R Z5860 u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z7006,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z583,(R Z4488 u42 42),Z583,Z583⟩,⟨Z1503,(R Z5195 u20 20),Z1503,Z1503⟩,⟨(R u100 Z2687 100),(R Z6125 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3546,(R Z7284 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z744 79),(R Z4735 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z5345 u42 42),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),Z6420,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3762⟩⟩,⟨⟨⟨Z175,(R Z4048 u72 72),Z175,Z175⟩,⟨(R u24 Z1078 24),Z4916,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2278,(R (R Z5729 u103 103) u120 120),Z2278,Z2278⟩,⟨Z3183,(R Z6737 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4244 u20 20) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5061 u20 20),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2530 113),Z5922,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7122 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z613,(R Z4540 u112 112),Z613,Z613⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5220 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,(R Z6184 u82 82),Z2753,Z2753⟩,⟨Z3595,(R Z7442 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4765 u72 72) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z5372,Z1990,Z1990⟩,⟨(R u90 Z3001 90),(R Z6535 u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26122 ok26122)
