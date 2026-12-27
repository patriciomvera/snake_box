import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s19152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135019266753396764) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 6936804511016068513804) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1126021967331868826) (lf 3326229)) (node (node (lf 80396297311661228071944203) (lf 1671288) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772698647) (lf 127555966140476) (lf 31339772698647) (lf 31339772698647)) (lf 1621357445551800420) (lf 3162451)) (node (node (lf 10182728842672787832836) (lf 1044940126038065160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1630403) (lf 16846315731) (lf 3539327)) (node (node (lf 88521223348365) (lf 1062972119954849848) (lf 88521223348365) (lf 88521223348365)) (lf 130305886822541) (lf 114852675792889672121417788) (lf 16912449552))) (node (node (node (lf 1204363) (lf 786478) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 134150351650836) (lf 32439284441139) (lf 32439284441139)) (lf 53332555735073) (lf 3326247)) (node (node (lf 1206980094170578948) (lf 16912449648) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 114362765934666) (lf 1515577) (lf 1515577)) (lf 16040943819) (lf 3490145)) (node (node (lf 3691192343) (lf 1004410478975811604) (lf 3691192343) (lf 3691192343)) (lf 12027736550504854511682) (lf 139104664576181) (lf 12080144436)) (node (node (lf 1269911) (lf 945870283775557712) (lf 1269911) (lf 1269911)) (lf 131405532717255) (lf 2105567) (lf 981870486713761816))) (node (node (node (lf 882786900221427845) (lf 12080578612) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8929061901273753084066) (lf 97867943788586) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1925351) (lf 3522871)) (node (node (lf 13892706443) (lf 1135020364117229646) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 7305793449980110340134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906726093) (lf 3260781)) (node (node (lf 10330428900450345598984) (lf 14966898758) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1908945) (lf 66528440295481) (lf 1597552)) (node (node (lf 1335331) (lf 666607517815701512) (lf 1335331) (lf 1335331)) (lf 14027448525) (lf 8658034785) (lf 119860458373144))) (node (node (node (lf 13356032135) (lf 12214796342) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447603) (lf 134152364916786) (lf 103916265447603) (lf 103916265447603)) (lf 1099008067021611204) (lf 3162439)) (node (node (lf 5570256915) (lf 1564767) (lf 5570256915) (lf 5570256915)) (node (lf 12685058205) (lf 1062977062656868444) (lf 12685058205) (lf 12685058205)) (lf 70926084186217) (lf 3424633)) (node (node (lf 14698111115) (lf 16376389748) (lf 14698111115) (lf 14698111115)) (lf 129206375243915) (lf 16846315739) (lf 1134992876326060048)) (node (node (lf 1368201) (lf 6789068428839538032652) (lf 1368201) (lf 1368201)) (lf 134154513055892) (lf 3260681) (lf 100066027552796)))) (node (node (node (node (lf 155655) (lf 981870488190664732) (lf 155655) (lf 155655)) (node (lf 15906349227) (lf 91269397528596) (lf 15906349227) (lf 15906349227)) (lf 53332555816989) (lf 3490073)) (node (node (lf 11476787339) (lf 13825409102) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 111063828348996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925227) (lf 3473751)) (node (node (lf 10182836931263069331460) (lf 14966423564) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 178127595151426) (lf 2007157) (lf 113260637044752)) (node (node (lf 846764701413228692) (lf 1099000917779185732) (lf 846764701413228692) (lf 846764701413228692)) (lf 1062962225558880396) (lf 141304224719037) (lf 138552156323856))) (node (node (node (lf 1597587) (lf 138552156323886) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 936830092528189460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 12987084341976450596896) (lf 3359023)) (node (node (lf 13758472331) (lf 113263388655694) (lf 13758472331) (lf 13758472331)) (node (lf 66524279119897) (lf 13959397456) (lf 66524279119897) (lf 66524279119897)) (lf 9224444023324234301610) (lf 3309923)) (node (node (lf 5838921751) (lf 14966636582) (lf 5838921751) (lf 5838921751)) (lf 13893165191) (lf 16443547829) (lf 1671203)) (node (node (lf 1237135) (lf 122609640112210) (lf 1237135) (lf 1237135)) (lf 8191291231262545068174) (lf 2056415) (lf 8053440536))) (node (node (node (lf 2617319431) (lf 112162266546228) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 111062083518506) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3506491)) (node (node (lf 44531361898505) (lf 113257751642190) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227823600260169882) (lf 846777891189915704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980484301) (lf 3285391)) (node (node (lf 3959660571) (lf 14966980688) (lf 3959660571) (lf 3959660571)) (lf 1663051) (lf 13872528070710259417144) (lf 16913031292)) (node (node (lf 1368227) (lf 101164197019656) (lf 1368227) (lf 1368227)) (lf 63227757748243) (lf 3187075) (lf 1135020364117164056))) (node (node (node (lf 13745036271621) (lf 927841585239539766) (lf 13745036271621) (lf 13745036271621)) (node (lf 134702859460787) (lf 114361557975096) (lf 134702859460787) (lf 134702859460787)) (lf 7986798663) (lf 3342663)) (node (node (lf 12013707411) (lf 14966030399) (lf 12013707411) (lf 12013707411)) (lf 1135011022429913244) (lf 1990771) (lf 3187075)) (node (node (lf 33537051025429) (lf 122606687322150) (lf 33537051025429) (lf 33537051025429)) (lf 8043708269824413548682) (lf 16846119099) (lf 112162266054672)) (node (node (lf 1515657) (lf 97865930522636) (lf 1515657) (lf 1515657)) (lf 12618104422856248573974) (lf 3178765) (lf 10469687324)))) (node (node (node (node (lf 1138821) (lf 1134992876326813724) (lf 1138821) (lf 1138821)) (node (lf 15906349197) (lf 103364025614356) (lf 15906349197) (lf 15906349197)) (lf 1567320846287716380) (lf 3359007)) (node (node (lf 13624500363) (lf 917590) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 127556503011396) (lf 135802102669491) (lf 135802102669491)) (lf 7449960523) (lf 3440987)) (node (node (lf 99516339626117) (lf 936853735249412108) (lf 99516339626117) (lf 99516339626117)) (lf 1459221259480481796) (lf 66528306044981) (lf 1335320)) (node (node (lf 270351) (lf 108864469696582) (lf 270351) (lf 270351)) (lf 44535523106831) (lf 1153060609606975676) (lf 119853210615824))) (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (node (lf 102816485367955) (lf 103365233573926) (lf 102816485367955) (lf 102816485367955)) (lf 876647) (lf 3522863)) (node (node (lf 918820095354028164) (lf 119860458553434) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064487979) (lf 129756465823826) (lf 33539064487979) (lf 33539064487979)) (lf 13429788193594314408036) (lf 3228009)) (node (node (lf 13745439023113) (lf 14966734898) (lf 13745439023113) (lf 13745439023113)) (lf 13356277897) (lf 8121147447) (lf 13825761358)) (node (node (lf 1318945) (lf 134155384815708) (lf 1318945) (lf 1318945)) (lf 1712209) (lf 1958111) (lf 1671192))) (node (node (node (lf 4765048839) (lf 98963563479092) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 101167015591986) (lf 33538661834773) (lf 33538661834773)) (lf 7047258181) (lf 3350935)) (node (node (lf 10035389081661512728588) (lf 119854284406874) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 68723570860061) (lf 7748569363040101335100) (lf 68723570860061) (lf 68723570860061)) (lf 7584210991) (lf 3506545)) (node (node (lf 6107389979) (lf 1826908) (lf 6107389979) (lf 6107389979)) (lf 12175256455500754599946) (lf 8389615675) (lf 10939662432)) (node (node (lf 10847144907794593103878) (lf 114358336749576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16309248211) (lf 3285391) (lf 138546787516440))) (node (node (node (lf 1122437) (lf 12483166266) (lf 1122437) (lf 1122437)) (node (lf 134702591025301) (lf 129754720993336) (lf 134702591025301) (lf 134702591025301)) (lf 16040911047) (lf 3293515)) (node (node (lf 14161436819) (lf 860280996443275272) (lf 14161436819) (lf 14161436819)) (lf 516143) (lf 8255332435) (lf 3416479)) (node (node (lf 33537050976269) (lf 1004410480989077554) (lf 33537050976269) (lf 33537050976269)) (lf 114912724082885) (lf 70926889558125) (lf 12214255632)) (node (node (lf 1400875) (lf 108861046964236) (lf 1400875) (lf 1400875)) (lf 67626206978123) (lf 3375377) (lf 10469965852)))) (node (node (node (node (lf 1138823) (lf 112162668757038) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 114359142055956) (lf 61026049777679) (lf 61026049777679)) (lf 778327) (lf 3522847)) (node (node (lf 15944059559941) (lf 917600) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 13288308806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040960235) (lf 3375457)) (node (node (lf 810733704834072708) (lf 14966489108) (lf 810733704834072708) (lf 810733704834072708)) (lf 1876165) (lf 13724918087124272316468) (lf 1335342)) (node (node (lf 1319063) (lf 1004418179181199434) (lf 1319063) (lf 1319063)) (lf 100949364644900102929432590) (lf 115457138689183988937637950) (lf 8053981200))) (node (node (node (lf 4630683653) (lf 12080300084) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 11140825126) (lf 133603213631667) (lf 133603213631667)) (lf 106994141370981130044981282) (lf 3326259)) (node (node (lf 3154239499) (lf 138552156323936) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550600218) (lf 16375513180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1639378441399517284) (lf 3506539)) (node (node (lf 31337759285257) (lf 14966816828) (lf 31337759285257) (lf 31337759285257)) (lf 15637995657) (lf 16577880247) (lf 14631329882)) (node (node (lf 2214797329) (lf 630578720796672008) (lf 2214797329) (lf 2214797329)) (lf 62128917192721) (lf 8658067577) (lf 917528))) (node (node (node (lf 11208351879) (lf 12214517814) (lf 11208351879) (lf 11208351879)) (node (lf 64325524332597) (lf 114361155321906) (lf 64325524332597) (lf 64325524332597)) (lf 15906709733) (lf 3227973)) (node (node (lf 1812111379) (lf 8053981280) (lf 1812111379) (lf 1812111379)) (node (lf 12685107381) (lf 945870277131780176) (lf 12685107381) (lf 12685107381)) (lf 16040943823) (lf 3277173)) (node (node (lf 14698127515) (lf 15838576703) (lf 14698127515) (lf 14698127515)) (lf 129206509478091) (lf 16980599027) (lf 927827290380009488)) (node (node (lf 15503646887) (lf 134149546344456) (lf 15503646887) (lf 15503646887)) (lf 1728661) (lf 3350935) (lf 98966515908636))) (node (node (node (lf 5033271307) (lf 1671254) (lf 5033271307) (lf 5033271307)) (node (lf 1098981675319574676) (lf 111063291478076) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15503777959) (lf 3490127)) (node (node (lf 29138736029715) (lf 1004413776705437704) (lf 29138736029715) (lf 29138736029715)) (lf 581699) (lf 16846332147) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 1004411580903374904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 112713566560397) (lf 68727329235005) (lf 13825064976)) (node (node (lf 10994736881380117200906) (lf 9395994636) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 104576584825608357357961242) (lf 3522833) (lf 981896879422521372))))) (node (node (node (node (node (lf 155653) (lf 927827291588378652) (lf 155653) (lf 155653)) (node (lf 1548459) (lf 7231952416195958210572) (lf 1548459) (lf 1548459)) (lf 1126021967331803290) (lf 3375385)) (node (node (lf 9597722763) (lf 16913105020) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 129754989428796) (lf 65424767508519) (lf 65424767508519)) (lf 1621361843598311524) (lf 3227987)) (node (node (lf 10182836931263069331474) (lf 1062954524547579912) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1663171) (lf 16846315699) (lf 1335363)) (node (node (lf 103914654638229) (lf 1099000916973879352) (lf 103914654638229) (lf 103914654638229)) (lf 1062963875027697860) (lf 139105067245805) (lf 113263388508176))) (node (node (node (lf 1335435) (lf 917550) (lf 1335435) (lf 1335435)) (node (lf 63225878437907) (lf 6936804515414115024916) (lf 63225878437907) (lf 63225878437907)) (lf 12986944728738600452128) (lf 3162411)) (node (node (lf 1206980094371930116) (lf 16912449656) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772813337) (lf 127556905664586) (lf 31339772813337) (lf 31339772813337)) (lf 16040943787) (lf 3514795)) (node (node (lf 5838675991) (lf 1062972117538930708) (lf 5838675991) (lf 5838675991)) (lf 12027736546106338197510) (lf 16443662517) (lf 12215148598)) (node (node (lf 1269903) (lf 1004418179583852624) (lf 1269903) (lf 1269903)) (lf 113813078204559) (lf 2105535) (lf 85768349646872))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 101166478721066) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990887) (lf 3359035)) (node (node (lf 13892706439) (lf 981897974907617358) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 7674737338654227218470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139104127590605) (lf 3309933)) (node (node (lf 1269787) (lf 13557555274) (lf 1269787) (lf 1269787)) (lf 1712265) (lf 70926621122665) (lf 1335416)) (node (node (lf 319523) (lf 91268592222216) (lf 319523) (lf 319523)) (lf 14027440332) (lf 8657969249) (lf 13690994712))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 103366441533496) (lf 101716973740181) (lf 101716973740181)) (lf 7449944167) (lf 3211591)) (node (node (lf 5570453523) (lf 122607895044152) (lf 5570453523) (lf 5570453523)) (node (lf 16980091061) (lf 1099005860212703324) (lf 16980091061) (lf 16980091061)) (lf 62129722695761) (lf 3449251)) (node (node (lf 14698373275) (lf 1004403883113906214) (lf 14698373275) (lf 14698373275)) (lf 129207314800843) (lf 16846315707) (lf 376848)) (node (node (lf 1908903) (lf 7231790286609372577804) (lf 1908903) (lf 1908903)) (lf 65426781003847) (lf 3293449) (lf 102265050841116)))) (node (node (node (node (lf 155659) (lf 85769423945756) (lf 155659) (lf 155659)) (node (lf 1548429) (lf 93468420816916) (lf 1548429) (lf 1548429)) (lf 68725718605853) (lf 3522841)) (node (node (lf 13624270987) (lf 138552290541646) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 114362363281476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449976939) (lf 3490135)) (node (node (lf 99516339626131) (lf 860280996711710732) (lf 99516339626131) (lf 99516339626131)) (lf 178125514752004) (lf 68727597867123) (lf 10939531280)) (node (node (lf 846764701413228684) (lf 1004413780866187334) (lf 846764701413228684) (lf 846764701413228684)) (lf 1062963875027648652) (lf 139104664527037) (lf 113257751363600))) (node (node (node (lf 7158066364012550996100) (lf 113257751363630) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 93469628776486) (lf 102816619602099) (lf 102816619602099)) (lf 876645) (lf 3440943)) (node (node (lf 10537246853) (lf 119860458373206) (lf 10537246853) (lf 10537246853)) (node (lf 12416639157) (lf 127557308317776) (lf 12416639157) (lf 12416639157)) (lf 1941613) (lf 3342691)) (node (node (lf 12282159251) (lf 12819185706) (lf 12282159251) (lf 12282159251)) (lf 1035941177349128326) (lf 1135041812513980596) (lf 1671331)) (node (node (lf 1826967) (lf 1062972121699680338) (lf 1826967) (lf 1826967)) (lf 8781650092566125297806) (lf 2056383) (lf 12080021528))) (node (node (node (lf 4764803079) (lf 1135019268364009524) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286643) (lf 114360618450986) (lf 33538930286643) (lf 33538930286643)) (lf 8929278100447367282850) (lf 3522875)) (node (node (lf 18143082815497) (lf 1135020364117442638) (lf 18143082815497) (lf 18143082815497)) (node (lf 1548349) (lf 8707746009480191049784) (lf 1548349) (lf 1548349)) (lf 1135037413930598604) (lf 3375473)) (node (node (lf 6107144219) (lf 14094426194) (lf 6107144219) (lf 6107144219)) (lf 58829979639883) (lf 2056315) (lf 138552156323875)) (node (node (lf 1400995) (lf 103363220307976) (lf 1400995) (lf 1400995)) (lf 12470512453668972421186) (lf 3195139) (lf 119853210615832))) (node (node (node (lf 1188959098322862084) (lf 13691732026) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702322573461) (lf 115461069619256) (lf 134702322573461) (lf 134702322573461)) (lf 7986798631) (lf 3162443)) (node (node (lf 14161191059) (lf 1004384089891045384) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 7852679251) (lf 3219847)) (node (node (lf 33537051025421) (lf 1099000915765919782) (lf 33537051025421) (lf 33537051025421)) (lf 8634004080183119200394) (lf 2072701) (lf 927840484519739408)) (node (node (lf 1908921) (lf 101164465455116) (lf 1908921) (lf 1908921)) (lf 1794139) (lf 3244301) (lf 119857237147676)))) (node (node (node (node (lf 1204357) (lf 12080021550) (lf 1204357) (lf 1204357)) (node (lf 129754989936780) (lf 107762072190996) (lf 129754989936780) (lf 129754989936780)) (lf 1826911) (lf 3440927)) (node (node (lf 7453250302387237781643) (lf 14630518874) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 129755526299716) (lf 100617327796375) (lf 100617327796375)) (lf 8255266891) (lf 3539291)) (node (node (lf 10537312389) (lf 1044940126306500620) (lf 10537312389) (lf 10537312389)) (lf 1679557) (lf 68727329300533) (lf 548888)) (node (node (lf 188431) (lf 122608834805830) (lf 188431) (lf 188431)) (lf 61028197556295) (lf 1153060609606910140) (lf 1135026961187029008))) (node (node (node (lf 4630585349) (lf 102266661453876) (lf 4630585349) (lf 4630585349)) (node (lf 133603213615283) (lf 107763280150566) (lf 133603213615283) (lf 133603213615283)) (lf 942183) (lf 3162419)) (node (node (lf 1171471) (lf 119860458618970) (lf 1171471) (lf 1171471)) (node (lf 32439015923739) (lf 134154512400466) (lf 32439015923739) (lf 32439015923739)) (lf 13429788193594314408036) (lf 3309929)) (node (node (lf 31337759301653) (lf 12819300408) (lf 31337759301653) (lf 31337759301653)) (lf 1712327) (lf 7986896983) (lf 1335382)) (node (node (lf 2214830105) (lf 5460866824533992112136) (lf 2214830105) (lf 2214830105)) (lf 62128917192783) (lf 1958079) (lf 13825064984))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299827) (lf 103366038880306) (lf 64325524299827) (lf 64325524299827)) (lf 7852630117) (lf 3547567)) (node (node (lf 10035389081661512728584) (lf 119854821277786) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 68723570810909) (lf 936852082760745020) (lf 68723570810909) (lf 68723570810909)) (lf 7449960527) (lf 3539313)) (node (node (lf 10537361555) (lf 15570108479) (lf 10537361555) (lf 10537361555)) (lf 12175328513094792527882) (lf 8255332443) (lf 196624)) (node (node (lf 10847144912192639614982) (lf 9127559176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1089990970752647314) (lf 3293443) (lf 10469359644))) (node (node (node (lf 1138699) (lf 12483231802) (lf 1138699) (lf 1138699)) (node (lf 846777897163571348) (lf 134152767569976) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040911015) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 1004400582565707784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564859) (lf 8255332403) (lf 3506557)) (node (node (lf 51129237020685) (lf 1004413779524010034) (lf 51129237020685) (lf 51129237020685)) (lf 130306155323595) (lf 70926889558109) (lf 1135007169977434128)) (node (node (lf 32438747488267) (lf 111060070252556) (lf 32438747488267) (lf 32438747488267)) (lf 51133398212635) (lf 3440913) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 1671214) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9932865556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778319) (lf 3162407)) (node (node (lf 9887580933094851559428) (lf 983136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 127556637229126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16846266603) (lf 3408225)) (node (node (lf 1237015) (lf 1004400583371014164) (lf 1237015) (lf 1237015)) (lf 1613957) (lf 13724936101522781798452) (lf 1597486)) (node (node (lf 1319055) (lf 122609103241290) (lf 1319055) (lf 1319055)) (lf 100949364644899552838074382) (lf 2105595) (lf 138546787516432))) (node (node (node (lf 10000343173) (lf 119858847760436) (lf 10000343173) (lf 10000343173)) (node (lf 133602945163411) (lf 127554489745446) (lf 133602945163411) (lf 133602945163411)) (lf 1892581) (lf 3506485)) (node (node (lf 5301723147) (lf 13691191408) (lf 5301723147) (lf 5301723147)) (node (lf 103916399648923) (lf 129757942218856) (lf 103916399648923) (lf 103916399648923)) (lf 1639378441600868452) (lf 3178861)) (node (node (lf 10330320810210796666888) (lf 13154902084) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1712325) (lf 16577781943) (lf 1335392)) (node (node (lf 6509830169) (lf 81372987424776) (lf 6509830169) (lf 6509830169)) (lf 1513271053890756686) (lf 8658067569) (lf 983064))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 11946131506) (lf 64325255864341) (lf 64325255864341)) (lf 16443580645) (lf 3260741)) (node (node (lf 3422724115) (lf 138546787516512) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 1044949469739319376) (lf 12685107357) (lf 12685107357)) (lf 16040911055) (lf 3309941)) (node (node (lf 12550627475) (lf 15839256684) (lf 12550627475) (lf 12550627475)) (lf 113813212455051) (lf 16980599019) (lf 981870486713761808)) (node (node (lf 15503515783) (lf 846751502910849032) (lf 15503515783) (lf 15503515783)) (lf 2007237) (lf 3178761) (lf 918833290499489820))) (node (node (node (lf 2885804043) (lf 14631403610) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675520925844) (lf 114361826410556) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 9076870068535266164902) (lf 3539279)) (node (node (lf 29139004465171) (lf 936853734980976648) (lf 29139004465171) (lf 29139004465171)) (lf 614467) (lf 16443662515) (lf 3408255)) (node (node (lf 85837127663781805736280076) (lf 1004413779926663224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 130305886871693) (lf 68726792364093) (lf 786448)) (node (node (lf 12550758539) (lf 127552744914956) (lf 12550758539) (lf 12550758539)) (lf 104576584825608357357895706) (lf 3178773) (lf 112160655802396))))) (node (node (node (node (node (lf 286725) (lf 927827292662120476) (lf 286725) (lf 286725)) (node (lf 1400973) (lf 7674692288364302270476) (lf 1400973) (lf 1400973)) (lf 9224371956382669815962) (lf 3424537)) (node (node (lf 11476770955) (lf 13825212494) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 134153036005436) (lf 30239992635415) (lf 30239992635415)) (lf 1908967) (lf 3359063)) (node (node (lf 10182836929063844724740) (lf 1099000913752653832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1728707) (lf 16309182643) (lf 1335312)) (node (node (lf 103914386137229) (lf 1004418178778546244) (lf 103914386137229) (lf 103914386137229)) (lf 936861435992506508) (lf 139105067245757) (lf 13690994704))) (node (node (node (lf 1597579) (lf 983086) (lf 1597579) (lf 1597579)) (node (lf 92484965266054652776169490) (lf 7674692292762348781588) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12987084341976450695200) (lf 3244331)) (node (node (lf 10537246859) (lf 113263388573774) (lf 10537246859) (lf 10537246859)) (node (lf 66524279136309) (lf 129755928952906) (lf 66524279136309) (lf 66524279136309)) (lf 16846250187) (lf 3539297)) (node (node (lf 3691175955) (lf 1099000914557960212) (lf 3691175955) (lf 3691175955)) (lf 12027736550504384708614) (lf 16980549861) (lf 12483584058)) (node (node (lf 1564827) (lf 114362027835472) (lf 1564827) (lf 1564827)) (lf 131405532684431) (lf 2056439) (lf 1134992876326060056))) (node (node (node (lf 1006706695) (lf 981896881033134132) (lf 1006706695) (lf 1006706695)) (node (lf 8929061900174174208146) (lf 103365502009386) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990891) (lf 3391803)) (node (node (lf 113259295359110) (lf 113257751511118) (lf 113259295359110) (lf 113259295359110)) (node (lf 9224227824150620029082) (lf 891803991859052582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980484325) (lf 3342701)) (node (node (lf 1946378259) (lf 14966931530) (lf 1946378259) (lf 1946378259)) (lf 1908873) (lf 66528306077753) (lf 1597560)) (node (node (lf 352291) (lf 93467615510536) (lf 352291) (lf 352291)) (lf 1728595) (lf 2105596) (lf 113256140750872))) (node (node (node (lf 1122313) (lf 981896881167351862) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 107764488110136) (lf 134702591025331) (lf 134702591025331)) (lf 7047274567) (lf 3227975)) (node (node (lf 10134659219) (lf 122609103093823) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971869) (lf 9003074085033454960744) (lf 139100905971869) (lf 139100905971869)) (lf 13577380161132323242064) (lf 3506553)) (node (node (lf 1286173) (lf 1004413778718703654) (lf 1286173) (lf 1286173)) (lf 129206509461643) (lf 16846250203) (lf 8053440528)) (node (node (lf 12416508041) (lf 91268860657676) (lf 12416508041) (lf 12416508041)) (lf 47834326425623) (lf 3326217) (lf 13691486236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134992876326617116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1941693) (lf 97866467393556) (lf 1941693) (lf 1941693)) (lf 68725987057693) (lf 3490077)) (node (node (lf 11476885643) (lf 14630469718) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 115461874925636) (lf 101717107957927) (lf 101717107957927)) (lf 7315742795) (lf 3359067)) (node (node (lf 10537312403) (lf 1004403881369075724) (lf 10537312403) (lf 10537312403)) (lf 1459221259480481796) (lf 68727329415221) (lf 10939662352)) (node (node (lf 846763051944411276) (lf 945864786217418822) (lf 846763051944411276) (lf 846763051944411276)) (lf 1695823) (lf 1153060609606975724) (lf 1135020364117164048))) (node (node (node (lf 1089541) (lf 8053850158) (lf 1089541) (lf 1089541)) (node (lf 100617462112403) (lf 97867675353126) (lf 100617462112403) (lf 100617462112403)) (lf 942181) (lf 3457327)) (node (node (lf 13758472325) (lf 13690994774) (lf 13758472325) (lf 13758472325)) (node (lf 12416630964) (lf 129756331606096) (lf 12416630964) (lf 12416630964)) (lf 68727060930667) (lf 3178857)) (node (node (lf 12282159239) (lf 14966669354) (lf 12282159239) (lf 12282159239)) (lf 1630405) (lf 8121147507) (lf 1671235)) (node (node (lf 1564815) (lf 1098993770618060882) (lf 1564815) (lf 1564815)) (lf 8781650092566125265038) (lf 2023663) (lf 12214255640))) (node (node (node (lf 2617368583) (lf 927840485727911988) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 127554758180906) (lf 31339638579221) (lf 31339638579221)) (lf 7315726437) (lf 3309885)) (node (node (lf 44531361882121) (lf 138546787385430) (lf 44531361882121) (lf 44531361882121)) (node (lf 33539064504349) (lf 936849883737489464) (lf 33539064504349) (lf 33539064504349)) (lf 1957999) (lf 3457393)) (node (node (lf 3959644179) (lf 14966997074) (lf 3959644179) (lf 3959644179)) (lf 50033081278475) (lf 8389615731) (lf 113260637192270)) (node (node (lf 1466531) (lf 107761266884616) (lf 1466531) (lf 1466531)) (lf 12470512451469747699730) (lf 3219847) (lf 1135026961187029016))) (node (node (node (lf 1188963496369373188) (lf 113262180548666) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447573) (lf 12348784696) (lf 103916265447573) (lf 103916265447573)) (lf 6912794663) (lf 3195211)) (node (node (lf 12013723795) (lf 12818907144) (lf 12013723795) (lf 12013723795)) (lf 516155) (lf 7852679219) (lf 3375485)) (node (node (lf 18143888187405) (lf 1004418177033715754) (lf 18143888187405) (lf 18143888187405)) (lf 8634058123378647646346) (lf 68727732084845) (lf 98962489376784)) (node (node (lf 1908873) (lf 103363488743436) (lf 1908873) (lf 1908873)) (lf 51133398278219) (lf 3293453) (lf 10469769244)))) (node (node (node (node (lf 1335429) (lf 12214255662) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 108861583835156) (lf 25841409253391) (lf 25841409253391)) (lf 794719) (lf 3473695)) (node (node (lf 1155085) (lf 14630649946) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 134153572876356) (lf 135801968418983) (lf 135801968418983)) (lf 7181262891) (lf 3277149)) (node (node (lf 12147990677) (lf 1062954524816015372) (lf 12147990677) (lf 12147990677)) (lf 15369609413) (lf 13724936103172250681444) (lf 10940022812)) (node (node (lf 86441664369572614215221262) (lf 1099000917913403462) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 43435743043599) (lf 1139548161054703804) (lf 8053850128))) (node (node (node (lf 1409392645) (lf 13691682868) (lf 1409392645) (lf 1409392645)) (node (lf 133602810945683) (lf 108862791794726) (lf 133602810945683) (lf 133602810945683)) (lf 942187) (lf 3227955)) (node (node (lf 3154255887) (lf 1135026966556016730) (lf 3154255887) (lf 3154255887)) (node (lf 67623924949035) (lf 15570108508) (lf 67623924949035) (lf 67623924949035)) (lf 1639371844329750628) (lf 3342697)) (node (node (lf 18143619751945) (lf 14966784056) (lf 18143619751945) (lf 18143619751945)) (lf 1908935) (lf 7986896951) (lf 1597526)) (node (node (lf 2214830097) (lf 76974940848136) (lf 2214830097) (lf 2214830097)) (lf 53331750412305) (lf 9445859000902036996286) (lf 14630469656))) (node (node (node (lf 10134560903) (lf 13691699254) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 107764085456946) (lf 64324987412501) (lf 64324987412501)) (lf 7315693637) (lf 3178821)) (node (node (lf 1204243) (lf 1135026961187209306) (lf 1204243) (lf 1204243)) (node (lf 1423171021246464028) (lf 1044938474623041596) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 7449731119) (lf 3178869)) (node (node (lf 10537361547) (lf 15570821224) (lf 10537361547) (lf 10537361547)) (lf 12175328519691862294538) (lf 8255332411) (lf 810733698323546128)) (node (node (lf 88859811120685952352403462) (lf 127552476479496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728709) (lf 3318163) (lf 112160655392796))) (node (node (node (lf 1812045835) (lf 138550948364346) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675520925874) (lf 107764756545596) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16577781959) (lf 3440975)) (node (node (lf 1220629) (lf 1004410478170505224) (lf 1220629) (lf 1220629)) (lf 1564855) (lf 7718199347) (lf 3539325)) (node (node (lf 51131384569877) (lf 1099000916571226162) (lf 51131384569877) (lf 51131384569877)) (lf 114912724082829) (lf 68727329366109) (lf 12482723856)) (node (node (lf 58827831894059) (lf 114358605185036) (lf 58827831894059) (lf 58827831894059)) (lf 50033349713947) (lf 3457297) (lf 927853683893977116)))) (node (node (node (node (lf 1335431) (lf 13825065006) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 127553281785876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1827035) (lf 3227943)) (node (node (lf 1206973497100812292) (lf 16912449632) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 129755660517446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906726091) (lf 3440993)) (node (node (lf 1677910035) (lf 1004403881905946644) (lf 1677910035) (lf 1677910035)) (lf 1630279) (lf 13724936103172250566708) (lf 12080021539)) (node (node (lf 1564833) (lf 1062960575552520266) (lf 1564833) (lf 1564833)) (lf 114912858300559) (lf 2105591) (lf 10469212184))) (node (node (node (lf 10000375941) (lf 12080382004) (lf 10000375941) (lf 10000375941)) (node (lf 133603213598867) (lf 129753513033766) (lf 133603213598867) (lf 133603213598867)) (lf 1925349) (lf 3424567)) (node (node (lf 5301723143) (lf 138552156323952) (lf 5301723143) (lf 5301723143)) (node (lf 138001394393267) (lf 134155988795496) (lf 138001394393267) (lf 138001394393267)) (lf 139104127639757) (lf 3195245)) (node (node (lf 10330428900450345598996) (lf 14966882372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1908933) (lf 135805928259766) (lf 1597536)) (node (node (lf 6509830161) (lf 6789068426640514777096) (lf 6509830161) (lf 6509830161)) (lf 1513271052884099088) (lf 8658067553) (lf 16912449560))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299797) (lf 127555295051826) (lf 64325524299797) (lf 64325524299797)) (lf 16443613413) (lf 3293509)) (node (node (lf 5570207763) (lf 138546787582048) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 1098992666073071696) (lf 16980091067) (lf 16980091067)) (lf 131407344877774) (lf 3252619)) (node (node (lf 14698111123) (lf 15839518828) (lf 14698111123) (lf 14698111123)) (lf 129207314784459) (lf 16980599003) (lf 85768349646864)) (node (node (lf 1035927981061849222) (lf 936823495458422792) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1613973) (lf 3211529) (lf 810733701276532764))) (node (node (node (lf 2885902347) (lf 1671264) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 115461338054716) (lf 1499191) (lf 1499191)) (lf 1908841) (lf 3211601)) (node (node (lf 29139004497941) (lf 1004418174752014344) (lf 29139004497941) (lf 29139004497941)) (lf 680003) (lf 16577880275) (lf 3473791)) (node (node (lf 86322065875085) (lf 1004417078461595704) (lf 86322065875085) (lf 86322065875085)) (lf 130306155323589) (lf 114852675792889672658419804) (lf 917520)) (node (node (lf 15772115115) (lf 129751768203276) (lf 15772115115) (lf 15772115115)) (lf 1126021967331868874) (lf 3277077) (lf 112160655933468))))) (node (node (node (node (node (lf 90119) (lf 1134992876326535196) (lf 90119) (lf 90119)) (node (lf 1941675) (lf 882782498953134092) (lf 1941675) (lf 1941675)) (lf 68725987057755) (lf 3473689)) (node (node (lf 13624254603) (lf 13825343566) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 108864805060676) (lf 65424633258023) (lf 65424633258023)) (lf 1908965) (lf 3424599)) (node (node (lf 10182836931262867980292) (lf 12818939916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1613893) (lf 9224480056519836713138) (lf 1597456)) (node (node (lf 720662262378037388) (lf 122608700588100) (lf 720662262378037388) (lf 720662262378037388)) (lf 8707800064226900869260) (lf 141304224719085) (lf 13691191312))) (node (node (node (lf 1335443) (lf 16912449582) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 882786896999645204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 106390194929471084095471648) (lf 3309867)) (node (node (lf 112710479093899) (lf 981897982155374670) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524279136281) (lf 115462680232016) (lf 66524279136281) (lf 66524279136281)) (lf 15772246187) (lf 3162467)) (node (node (lf 5838659603) (lf 12819152934) (lf 5838659603) (lf 5838659603)) (lf 15503843527) (lf 16980549813) (lf 13087752250)) (node (node (lf 1826971) (lf 122609505894480) (lf 1826971) (lf 1826971)) (lf 8781650092566125297862) (lf 2056431) (lf 376856))) (node (node (node (lf 1543577607) (lf 112162266415156) (lf 1543577607) (lf 1543577607)) (node (lf 8929061901273685835922) (lf 107763548586026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990851) (lf 3440955)) (node (node (lf 9346855575561) (lf 1135020364117311566) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150619963546) (lf 8707755006783841157158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906676941) (lf 3211631)) (node (node (lf 1946378251) (lf 13960208464) (lf 1946378251) (lf 1946378251)) (lf 1044949476048404616) (lf 13872528070710259515448) (lf 16912769148)) (node (node (lf 417827) (lf 97865662087176) (lf 417827) (lf 417827)) (lf 50033618214931) (lf 3162371) (lf 113257214492696))) (node (node (node (lf 13745036271623) (lf 112162400829494) (lf 13745036271623) (lf 13745036271623)) (node (lf 103915996995733) (lf 108863999754296) (lf 103915996995733) (lf 103915996995733)) (lf 7047274535) (lf 3293511)) (node (node (lf 10403094675) (lf 122609640030271) (lf 10403094675) (lf 10403094675)) (lf 16980091037) (lf 13577380161132323209296) (lf 3539321)) (node (node (lf 15944730714125) (lf 1004418176765280294) (lf 15944730714125) (lf 15944730714125)) (lf 8634058124478226456770) (lf 16846250171) (lf 12080021520)) (node (node (lf 15637880999) (lf 93467883945996) (lf 15637880999) (lf 15637880999)) (lf 12618104422856248672278) (lf 3457291) (lf 113260167282716)))) (node (node (node (node (lf 1106053) (lf 1134992876326748188) (lf 1106053) (lf 1106053)) (node (lf 1941645) (lf 101165002326036) (lf 1941645) (lf 1941645)) (lf 1567305453124927516) (lf 3522845)) (node (node (lf 13624369291) (lf 786518) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 13154091076) (lf 101717107957911) (lf 101717107957911)) (lf 7315742763) (lf 3391835)) (node (node (lf 12147925139) (lf 909832137485139980) (lf 12147925139) (lf 12147925139)) (lf 1459221259480481796) (lf 68727597867061) (lf 286744)) (node (node (lf 846764701413179532) (lf 1004418178912763974) (lf 846764701413179532) (lf 846764701413179532)) (lf 44535523139655) (lf 9445872513900345131196) (lf 138546787303440))) (node (node (node (lf 872488965) (lf 8053981230) (lf 872488965) (lf 872488965)) (node (lf 133602945179827) (lf 101166210285606) (lf 133602945179827) (lf 133602945179827)) (lf 827459) (lf 3506479)) (node (node (lf 13758603405) (lf 119860458422362) (lf 13758603405) (lf 13758603405)) (node (lf 1531963) (lf 134154378182736) (lf 1531963) (lf 1531963)) (lf 68727060930661) (lf 3211625)) (node (node (lf 100065692762246) (lf 12819251250) (lf 100065692762246) (lf 100065692762246)) (lf 15637995717) (lf 8121147479) (lf 1671363)) (node (node (lf 8191210140627507527822) (lf 1099000918718709842) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8781650092016033906830) (lf 2023647) (lf 12482723864))) (node (node (node (lf 4764852231) (lf 927840486801653812) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 134151828045866) (lf 64325255864371) (lf 64325255864371)) (lf 7852597349) (lf 3326269)) (node (node (lf 44532435656717) (lf 138546787516502) (lf 44532435656717) (lf 44532435656717)) (node (lf 68723570860085) (lf 7674755365147364638780) (lf 68723570860085) (lf 68723570860085)) (lf 7584211023) (lf 3482023)) (node (node (lf 3959644171) (lf 1564764) (lf 3959644171) (lf 3959644171)) (lf 12175328519692063694914) (lf 8389615707) (lf 113260637323342)) (node (node (lf 1368103) (lf 108860778528776) (lf 1368103) (lf 1368103)) (lf 12470512453668770955282) (lf 3227907) (lf 138546787385368))) (node (node (node (lf 1122439) (lf 12483035194) (lf 1122439) (lf 1122439)) (node (lf 134702859493557) (lf 127555697705016) (lf 134702859493557) (lf 134702859493557)) (lf 16577798375) (lf 3244363)) (node (node (lf 12013756563) (lf 14966390792) (lf 12013756563) (lf 12013756563)) (lf 516151) (lf 7986896947) (lf 3391869)) (node (node (lf 51129505521677) (lf 1004403883919212594) (lf 51129505521677) (lf 51129505521677)) (lf 8634058124478159274122) (lf 68727732019293) (lf 98963563118608)) (node (node (lf 127555698213000) (lf 107761535320076) (lf 127555698213000) (lf 127555698213000)) (lf 51133398278171) (lf 3326221) (lf 10469900316)))) (node (node (node (node (lf 1597573) (lf 12482723886) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 111060607123476) (lf 61026049810471) (lf 61026049810471)) (lf 778331) (lf 3490079)) (node (node (lf 15944059559947) (lf 138553095848026) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 114362497499206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 109412288176133265261412394) (lf 3318163)) (node (node (lf 12147925125) (lf 12819005460) (lf 12147925125) (lf 12147925125)) (lf 13758931077) (lf 13724936103172250681396) (lf 13087506460)) (node (node (lf 1319067) (lf 1004417079669555274) (lf 1319067) (lf 1319067)) (lf 100949364644900102929465358) (lf 1153060609204256956) (lf 138546787385360))) (node (node (node (lf 4630618117) (lf 113261777895476) (lf 4630618117) (lf 4630618117)) (node (lf 102816619585683) (lf 114360350015526) (lf 102816619585683) (lf 102816619585683)) (lf 876579) (lf 3309875)) (node (node (lf 5301739535) (lf 13691191392) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 15838576732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1639378441600868458) (lf 3391851)) (node (node (lf 31338296188949) (lf 12819333180) (lf 31338296188949) (lf 31338296188949)) (lf 1630345) (lf 7986667575) (lf 14631067738)) (node (node (lf 6509830173) (lf 6936606350433440595976) (lf 6509830173) (lf 6509830173)) (lf 62127843434513) (lf 2105473) (lf 786456))) (node (node (node (lf 11208302727) (lf 113261912113206) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286613) (lf 108863597101106) (lf 33538930286613) (lf 33538930286613)) (lf 7852564549) (lf 3195205)) (node (node (lf 1543675923) (lf 1135026961187274842) (lf 1543675923) (lf 1543675923)) (node (lf 11658900734477227950108) (lf 7453376426261984362564) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 110620845065368920025317422) (lf 3228021)) (node (node (lf 12550643867) (lf 15571083368) (lf 12550643867) (lf 12550643867)) (lf 120410416455883) (lf 8255266907) (lf 10469212176)) (node (node (lf 12282290311) (lf 129751499767816) (lf 12282290311) (lf 12282290311)) (lf 2007251) (lf 3326211) (lf 927827290380156956))) (node (node (node (lf 2885787659) (lf 13826097230) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296319124) (lf 108864268189756) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16577781927) (lf 3457359)) (node (node (lf 15944596496403) (lf 909832137216704520) (lf 15944596496403) (lf 15944596496403)) (lf 565315) (lf 16577896691) (lf 3359103)) (node (node (lf 51131384569869) (lf 1004410481391730744) (lf 51131384569869) (lf 51131384569869)) (lf 130305886871749) (lf 68727329366077) (lf 1671184)) (node (node (lf 10994736874783047434250) (lf 115458116829196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 67626072694811) (lf 3490065) (lf 112160655720476)))) (node (node (node (node (lf 1597575) (lf 704558) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 129752305074196) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3309863)) (node (node (lf 1206980094371930122) (lf 983152) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 134153707094086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726059) (lf 3473761)) (node (node (lf 1677910023) (lf 1004406080929234964) (lf 1677910023) (lf 1677910023)) (lf 47834057990151) (lf 16980549875) (lf 12080930868)) (node (node (lf 1826977) (lf 1099000918181838922) (lf 1826977) (lf 1826977)) (lf 131405666967695) (lf 2105583) (lf 112160655245336))) (node (node (node (lf 13221601413) (lf 12080513076) (lf 13221601413) (lf 13221601413)) (node (lf 6863008549520194945170) (lf 134151559610406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1990885) (lf 3506487)) (node (node (lf 5301985295) (lf 113256140816462) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109995) (lf 134156257230956) (lf 138001260109995) (lf 138001260109995)) (lf 16980484331) (lf 3244397)) (node (node (lf 10330428896601853558792) (lf 13289119814) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1613961) (lf 66528440393833) (lf 1335408)) (node (node (lf 1319068) (lf 6936642379230459625480) (lf 1319068) (lf 1319068)) (lf 1513271053890756624) (lf 8658034801) (lf 113263388508184))) (node (node (node (lf 13355901063) (lf 12214730806) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950966136882) (lf 129754318340146) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15906676933) (lf 3342661)) (node (node (lf 5570224147) (lf 1826879) (lf 5570224147) (lf 5570224147)) (node (lf 139100906021021) (lf 9003074071839315427408) (lf 139100906021021) (lf 139100906021021)) (lf 62129856946281) (lf 3375481)) (node (node (lf 12550627467) (lf 16376127604) (lf 12550627467) (lf 12550627467)) (lf 120410282221707) (lf 16980598971) (lf 85769423388688)) (node (node (lf 1515687) (lf 81373255860236) (lf 1515687) (lf 1515687)) (lf 2007189) (lf 3227913) (lf 810733702350274588))) (node (node (node (lf 5033517067) (lf 1671280) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 12617220156) (lf 31339772796967) (lf 31339772796967)) (lf 66528037642343) (lf 3244369)) (node (node (lf 29139004465157) (lf 122604674056200) (lf 29139004465157) (lf 29139004465157)) (lf 1614019) (lf 16577880243) (lf 3506559)) (node (node (lf 103914386186389) (lf 1004418177973239864) (lf 103914386186389) (lf 103914386186389)) (lf 114912724033677) (lf 114852675792889672658288700) (lf 983056)) (node (node (lf 15771984011) (lf 134149814779916) (lf 15771984011) (lf 15771984011)) (lf 999919527894007962) (lf 3293461) (lf 112160655999004))))))
set_option maxRecDepth 524288 in
private def p19152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75210ec2f104390d4e17d83528453071c114465380720c2a1e6c2fd07990c8e17c832287970bf41e543fb882e0fea1cbc41b072d184632986108c97194c32546418ca61902318c6530c61182e329860a8bf3194c2fc41958d460652306c6a30c19194635186788bef1a8c2fb46098d461822006c6510019193e328864e8bdf19442f745e58ca2179231cc6510c71174e34b85d28bdb1a5c2f640818d9e0202364c6cf0d9919de36786768c5b1b3c31646878dc61a1a30cc6f10c311b1e37886ee8d1f1bc434746458de21912353c6f90d4d175e37c85d68d1b1be434646858df21a12339c6f90ce5190e37c86428d731b2436c46958d921a5233fc6dd0cfd19be36e866e8bd71b742f544d78dd6135a33ec6eb0cf910e637484388b8f1ba42e346818dd21a022ccc6fd0b311ade38085988d571bec2cc46a98dfe1662353c6f70b31135e36384d6892f1ae424b46198d6e125a21cc6a70871185e35584388c2b1aa421c41958c2e0652309c6150329184630c81948bcf184c0ca45d78c220652040c5e7010100362eb800c8ba7174c00645cf8b9e00322e5c5cb0019171e2e3800c856f0bb415b42b985da0ae21fcc41707f10f9e20c83e687d310641f4439b88360e6a1ccc41b07310d4617d835086ab0bec1aa434f85f60d3a1e7c2fd079d109620a84248847105421149db883a276a4dcc2f3137112de20e84b688ef072c23b4b53837a2d4a5a6c49516b92d0e1818b42968b0c0c5a24b3d8a0a2d3259dc30316792c8e17b8b22964307345904b3585f22cd2588c41d16750ff61798b10875f107c1d743d3883a0ff21b7c30306dd0da6181836886cf0c0c1b343a9883e0ea21d3c41f074d0eb620f83ac85330bd414c429d85ea0a7214fc2f5053d0b2617982c885870bcc16142c185e60b020eec1c903b908fe0e6823e84870734121432b860a0f4a14bc2f5052d0a6e17a829a848f07341234241839a0902122c1cd048908060e5820086030c04195436b86060daa1b6c30306d9101620e84048803107420043ff883a0ffa201c41d08052bbe1818aee93830c044e0418f839a063a5c4c45b0a552e1e09e8b858d3a18163718604970700e41884b81820e2dfe5ab831096fb03741874b7b888614aa5bcc63f0d171a8c345463d8dc618f25bbc51916eb0c445b9c65d0db52dc606d830e96df17fc36d49db82c212da4e0c06108f20caa2afc1cd0abe156412349bf836e1a940bc860f8ca6183a4dcc55f058510a620a8428936f1a74370c6e30dc126ce4db89b902ea05dc4d949b9938205c44dc49b7937e26dc0b989da861f0bdc01c810516ae0c3a23bc303094e112a162c2f3058911ce23b84730b69089e0e3822696db123c0e28b2e962b01b42f1c6b30d2e178a314cb150c512dae05a821c88d711ac27782870872074c2ec86aa858f0bcc1634b6985e6157c1634b6782ae062a5b2c5b90a1e15fa5b1c45109052d860e2807703f120c6228830e85470a8c5b08831054e21025b0c2a30f550c3601b830c96bf0bcc27c84fb05852d760e2807f03f1172622a848f05ee071403b80370b91197634b865c8bff1a5c2ff4b5b88ba162c2954b5985ee05cc5918b3716af197c300c6510c012d5626882f1016a086a5a9c4150b860ee4213405d815e029402e805900552d4617b830d88aa0c323c2c0cd0f092cce03b8b329663114c59846338dd218ca5a7ca9308a62a525a6c0f107a50a2617782889697177432b4b4980660c325a3c02b15f208ec14d4b45810e0da25a1c15902aa0da23c1c3b907661e0a5a0c6f90c512cfe2738b150ce5156e2ad855908952cf6043836c967715841e8840096730b9c2ca46a18d461a820c7c50501e2090a0c6c18d032e063a597c439165e12e259bc25501b6041a59ac46d00a20c922eec6eb0bb92cce01780cd01390c2617b8308966315dc25c4b2f8d761ba43534b2d8aea146a188c2f706212cae24784b496530c34593c4b9164b196435fc6dd0d7d188e2bb851a8ba3174436c851a8b9307e431185c90caa0c42335c66b0dd21952591c45700720c42590c5030ad2091258fc0dd020d17f636485fc963b028433586e90bd112ee30486a30dc912de2ae8400885712ec21584b69637123425c4b118ace0b0a310c44b09ba13e42da4005800a000c310461b81ce03940d745979622186a02ec17d030202940d780e500b916562ca859b0b2d01760e480b1005605f40c0805c95eb07341358af48c4313b411343ab883e0eaa2ecc5d90c412c6630f86678d2e199a58bc57513f12c5637c86ca96271ba433546618b921982588c6e90d592c3e247848d14912c363748622961715d425c4b098af612e2583c6630cd92c062478b00960b119419146af890617362e686ae8cc717343314b03840a292a341c66f0dba1a0a580c6bb09712bfe1058a7a8ce3082c53a45d58baa19c257ec6e90c3518d631a86258dba189257dc69f0beb1b3c2fa4af9825a04ac0154af78aba056420046ed8c861be437642a385460aa415287ac8547218415187ba95eb03a427d824295e706640d0818a95e3055c11c82c095df05540ac836c95db066c0d1818a95d70724221823903b92ba65748aeb15da2a12574cae904b2092c5304aed849e294a575ca6315d329cc1298a5080bb01740d7430b85ee0c2a573cae715d200bc4ef4ae993762b9e01880351369) (ReplayFast.packedGroup 6 0x10c49d8955180e24fc17a8c0911da015c0f281dd126610ec2208c13182b1acc32e830898272f8c2a2895f0a4e132a604c46500960bdc36e86550cc20c8c1c686570b9a197c2f2803300d612041db83c3128d082617a82a3041126961ef8916933b012c03644ef888a14aa02ac05512750826156893280ab0924609892f00aa2f9c499405584920bcc127824d0496257c48b89370b160ba40b281850412241c495803706222f0c5f44043927613bc6038043127e01544ad46158b9a2f8a02ac95509da078447688e108ca071c17b82eb134a250c601892b091e302430a404389de2554603893f125e256c5fb846505ee0bcc17a894b09d6010c0ee84410886091c01080e90402245c4958039038a123c02a831080870bdc17982f50086006400d8057048e23b422286dd0402195449581c5133913be17982f509de24bc60a801b048e13ec4af4c15982a24bc60b893a9833012c09c806c982f0bcc17a81dd0886091c07480d50492257c48b8265061e24cc09c8c0c982b24bc609c2f305ea090411f84431823006c0ee44ef89de2552042c0850401303e03b809c89df13bc606c1e111d913be603893f05d624ec470895b134a13bc4a149a58066119402582f9038e123418886550cbe195c33084390bca2692277c03311c2119402582f9038e0bac601892b091e302435986150902120c27a84f309de16fc26f86a90d160c4432a865f0cc217941928b0b00d930260198be098070bcc5bcc4a7012208024d2c5cd0d460c9427a84f309de01b42408483099e2c2c2df89a18d161aa24cec46505f2198421c86a3092a123c1c6836b133926462478438931b078c4934867981a219a432c927180e16cc0d6833b075a21946048c0290cb21e419d8927180e0bd41ea8c09128626844c8898d07da1f04459886502460a2c2978b78934321ec4938c07035a16cc1d68877071e26941f689a0981b0a9c4404c0b883602fc0ca4c098b5606941ea8400980f0bd4602c47900c20772601c2f506ce0da4220801903b9300624e8b3a97ff15ac28d4bfd803202c25fdc07f092a0d525fcc4e9079d2fde17982f50a0b03c4282824697eb12742654bf3841609ea5f8c6bf09652fbe44f82a710bd2fb60828b6f0a312fae27d824097d301dc0504b61891e2d825f3c2f505592f96232804b06492f8e2328b6297c319741884bdf8d7214625bccb7907d12f7626884e497a30bb42a886a69757140c5d545818aa216025d6c0bf175915fe203854f0b7a06dc5d282d30afd1b960de80b717a210a2304c049006601b45a5830a8c0714bc09185c1037604f430186050c121a1434e86e507d210a42a4831d076211f41a34bbf82c615a42004bb98292154415b4bb585ba2da25d9c5bd080e109a5cbc1bd076a2ee25c8c31307c12c2e091852f07cd236610f850904f105ee168817a8c83190435248c995f200ac116829a85170a9c09085310515231620387a48f33153c58547958a5e151a0a0c5c1037605020abc157058d1e2e3c588d90f320ed4464478b8f160ee41db88c48f171e541d9878a971f03045c740a7814e0d6c1c248bb84922c145744787977e0c4216fc2df1765130e3c388b7077222ea25ec3130aba0d5c5c884c307a60e0c0d183d1097a2e5c1d4463f8d4e2ed229bcafb01a104a60948537032a18fc1444bb7976e03425edc1bd1742034a5eacbd502ba08fa5ecc45d0a552f5e02481d297ab063c5ea82408c1b18340bc4bd58a0610025e9c5a516420a6a5e8c397179f19dc34f4b0581d208fa2bfcb050afd2c2e2de8b0a979b0c1418183fe9733006c08c46f586ae1bd233ac123173219d25e5c6110cf51bd62cd859f0806068c1d5460d8c1a19220bdc1490aa21bd40bd4bc98c0a179a2eac399072e11942ea8354978f053415b4bc5813a2f0e2f7865e978307e402485d30c4d2efe2418bbd8b9a195a5ddc03b00a600aa5c8c55d17211a3e347869a977302dc0684b8582922e120a9c15302aa00aa5c2c2d117092ede2fa8612976b1b2c2724bb382ae2da25d8c153021a06225d7c59d0b4a164a362c5ef0d892eb626a8396975713fc2da4ba989aa086a2eac5d50c292e9e01b80a08da702d426886d2974b10342de8426974705245c2c55105712d265a484e4828310a45c281408d7b173435e4ba195f610a25cfcb410be12e7657c829c880b15a42024b6b899e2daa5cdc03d01612e66302813c8deb1604307c60f0de92e5e193844a96172c2c2134b95899e0e5a5c9c31316b92e461ab8402971f0d6c0494b8d8da2139a5c5c1630ad2100a2c6c3130715130e26185250b192dde350862e96d702dc1cb4b5d841a082c1c54b598bea034a5a4cb3708512d1e2138b378d421b42339c6730be12cb60838b2980160282585c581160b1b1c34d4af196a620c657d80d280ab197430a405380a601540d747018ba6185237fc1950d511b4e06884e50bf21b4a37ec45716ed1bee20684248df3051c2e346f78d921392378c0f10a0a091202ec03d00b91bbe17a8b468dd70bdc594446b838611aa374c45316591b8e2298b0a8dbb00cc41846d985e22daa367c2f716911b3601c8b588d470be4582469780722cda112c1c70449086e178821a83f307140fc41f7838a07da213c415084d19e617a8af086430be4190432585f20c92145c2ef0515074e0e181d283a3070c0e841d58386)) (q (ReplayFast.packedGroup 6 0x12c30b83b1064a0e4c1f28c2300da2ea4065813d0712181c25586f6985f255c4b4844f090530b601b83dd130d25a620f846708ca25a44e08992892f0e5c328849698570f7c48c491f841a247a612c3ed01092f0e27d80e904d609125d1c17701412c7e32f85ef01411a4e5f48bc316a11a464d6806a8c970144236832289e713ac3e68b1e809b13b4300845705ee095434b80db0a3614640d9814b09e608a4113840b07f20b4409086910d2618f43258611051601345d14b1d963a0d522e8c5d10cb51f6e42387db08122112609c3390cbd303620e841f18170244253836e97ef13ec122439587ca0f8c1ca83930dfd02f605d80bd0b8d2f9e20e88e08f8310243e04b6f8a4e16423e6cb6f0a351f2e14d829d045e076422546d78dae2f9c3e5840d0f992f9e204840b0f9d2f8608a81889753107c1e14b3d817e2ea259bc8e107c126b62f585de934b0ed4214494b8b860ee45a98907966e139a2e7c5eb0b9d03ae075832a83ab13b406d83110caa197c32d86330c020752470c3051679231620e841f06cf12741b347a38ad2058c16347a185a21eba36dc455180d13ce279855104511b5e3d088c50f451b565de84808d870abc5b046c1886a0f3a31cc3cd00120c922aec55d07a518de24e836a8c53129c1b64623891a138c25a45d980f2176230bc46500960c8a2ecc48d06a50df6232837c8b57097431181710db617fc58f458f88ce2f5a1c8c46509050ce6300810485d7023c04882c6844b07ec0af82c083ab1ae4114869705a2146a099c26f0559021607184f5079d020660586a8800b020419c893b120e00144998be7126e24cc49782490266245c138895f08ae13b40ea892b134a02144ad84890dad07ce35c86c083ab24cc138895f09da115c124893703e6000c0ea8b750a3507ce15884ed045218cc36a851b03ab15e44a74133826624ba0a7c2290c72185a09bc6670c9904ce06d8249026610b43614133926e092406d813312560ac401c82290c6e17fc6094133934a256c22a86288103082c483404d838601ec026800c800b24bc483800508aa256c4d2892b008609fc17982f510a60ac41088936800b24bc0408907000a092c2d54005922e001407183d91295001648b8133184a0f7c4af804304fe13b400286330daa14642a281ed12a904ce021827f07b2252c27a822717c218da040c92f01b600e4126808116fe0412040c24d0072036c021827f11c204dc099813911da0d0c4a38337127e0144021846d05ee070c17583110caa198457e86330b8e0c8c0ea8225029e0e3c1c881f30102184a1f5c5d90cbd0ce619c893b120e0fac124858f12be09ac1348917135a245c361c9370c5300e4188865f0c02304a2c7c9070b1e2fdc4a58339120e0fac124893b0d8618a448b8c0d0c4616aa606cc0d0db530a62e385fa8d87163c22280851256123c5fb894b09d60924361891704ce24dc36bc5770a361b5c35f8b308d872fdc4a584eb0492303436d851b0aee16ae105893687d724ec17982f5047e2c141208021122e111427d820112be24ac1f582110b56253c2ba895a8b5708444ad848f085f303436184b887d7257c48b8937085e0fac2c7c20f12b510be2d585a3041e163a1f5c25d0aee210a19cc33908ae24ea19ccbf705e60bd449d895f09f6091c120826b01aa252c48b803908a21154216842f0086070c17982f509f609041248269126e2554483895b134a24ac60985fb0d020f3c1f58c01128601fc2e3804900a223b419c893e9827041c0ba894e981b19745914c0786222c9425a49ad81aa26b2311c4eb0c4512ce24784b2810b0bcc0424c038a8a1462009c013004202c2600c37b18012696179849f01091b8e24786e2931b01e41f6835486fb012c1be492788ca243e2718480921701ac2f1848086fb0e3c1914043924e0784021837d11da00bc48340439826242c1be898d0086249c60385b3035a255449f8c2512760dfc1bc83ad128e250c271838f110d242e1be8043124e242c48781e11849242e1be8927120e00bc606437d808626941be890b121f24ec1c0895a92170df44d2898d0086249c6038955127e24ec1bf8379128e250c246866290b7242c601890e88071194240437d86fa241c4ad8043134a24ec4c68955124e301c49f8c291256123c331894706e2250c0d285ab0806253c03b81c5089a119417a81e103be23b4499804b1856176c2f486ad0d7626745f4848316360a9c205885a98570be433084390b8e0c9427483c901aa0cac4a54c29931a25542268c03128601e44a78203126e05dc2bd8be381421b1458d4663889a119427184810d7a12d21bec37d040e24aa1bec9a5131a010c4938c0712aa24fc49d890706fa0ddc03b894712860e3c24a83530cda198c351804b18192c1e58383528c4f189c2f68be8934b26344aa8451124e301c0f083110cae173432f85e503be24fc476893317c626742a28139134a257a613c0dd0209010e49381e30085309601988ec935b037417982f517ee091c27d89ac984700cc1888b4b00d5308632a8310983f00cc32f86570bca17340368865854e2d8a021c865008630764aa84511275010e4328043124d306e31e85e68d13110426546778cee1a2260bc27b0c5209d2609c1e1124d302607185c68c530bcc17a80e9048d12ee0918795041312ec09e405797ba18a436c40438412) (ReplayFast.packedGroup 6 0x89a1dfc25512610c9620e8409115508460f0892883cb13ec2954135826a0f6c49e4135985604d41df821108a202ec01c80dd0622197c32b86010b9a120c0f281010552041a0f2c90902e6254209ac211121224d404d80bb08a211f400480350622195c2e68483090216fc32f85e50caa1a0433083bf01ba1424494841311be0794477804b0c2e26741928c23099e04c409a83e30f2a02dc36f86e70c221a9c1fb84f1079d0efe1eb894c87371e5434286de84230f5c4a68c2b07960e6c01c84510622196c34a865f0c021954340841d12ba300422e83cd04220efc27d852b0ad625144a883c707da10421e6c41d18020374083894512a20f1c1f68bf916b50f2e1cd8451083a0924615803901ba0c4432a865f0d021804083895d180225144a883c7184a09a4498439b8736077c49443c792a205d449c43bf9262094449c439b813611441ef891900720c4432f86570bca1734493893512920d0c60c88ee872b0fb4360898c861f00c460c409b883e026a145c0390622195431980db044e0a2c187435597e219621a9c41f12f227044b140bb883e02ea146c5e50cd105be1468240829f0714226899081bf05bc40740cf81c613d40a74009801230341a988c506ee033c49688c506e625241aa88c506ee255c49e80df0cbe195c2f785cd181e11440d585af083e23bc0f081e9072a24a414e8935076e0ee4233886910ca1f121cac1e10902119c4944355918a0ddc4ab83550bde197c06f893c87271d743ac83b30ebd0d564628373181e03344a44353923225740048957181a24b44a8835307ba24f21a9c48f00ee113417b8037064225841ec894d061a172432a865f0cb20abc34085ef0d7e2f0c05084b91262102c0424351977a2d8a191c5750a290c8617b86e3164a0c3218fc48f0cc5074601081188323197c2f78c0e82df235420488da827f03a408c413b871e192a093cb1f06210386233804903a1037e2288310819f00dc49e40bb88ce119404dc92913822502004c0091231013e3ff8409116d00261ee83f5185624f40048945006e255c22882f707b2104c20f807901be239c4d780cf0dba013c32a865f0cae198457e8b130bca17bc2e6835506a6026c1f880bb131e27044b384670092163c0e886090906120429884d10242150c3c240bb88ca012c1c980bb0649037e01b898d0cd60c42067c95708a20f6447e83370622263c32a8b1306a60e3c1a189a280130f640048999091a12544d5820712d902ee241806d0a7e150c4d08b0a809f00dc22883110cbe17bc0c84009886a10c41fa8c2b127a00dc4ab8451012a104c20f83110caa197c33086810bde049c472899f009e23e405d808507960f3c005800901be038406784d3027625944e0813f013605bc0c8c0c7013905be5e58396813700dc0b780cb013504fe1d883468277195457e80370b1e07443488c1f017e04a2067c41d083e229c30b81908177239401b84510622195c2e6865515fa19842188413083e155c1f780bb0c2e262c4e089650092163c0e886090906308c240853109a204842a180c701961bfa05dc3ef0aae239401b84510622195c33e86550d02198432f843705ee025420980bb02760c7c1e3813f017a01dc067431f864222b40c8c98b06660e1209fc41f078e0c7c006898b009227044b240cf89a6239404a8413064622dc29f85430d521aac32881950c320e5c06784e3077d04ee3408437086a02540c9804701be171c1e6807702460c8c3e140bb89a60fbc2ab803708a20c4432d86b90cbe17bc32a86810cc210d420385150a7e150c35386a90d32194405d839b027e0f9419040bb832202ec09d8428827f19440ca8421072d013e6158127133e23941fa893d006e255c22883110cb61ae432a86810cc210dc21a843105ee0254209806506a2155c1f783371316013c2698321078e0f8c1f2831f017a01dc191813f080e14542a186a90686065421089968647134c1c4838509560ec424b413f88261f0c45b85450a8604fc30586b6864310d42188638863f0f1c18f85c6827700dc2048394809f0cdc4c5806511ca104c20f832106460f940278343070a265c45487bf08422f2409d4351806e1144188865b0d2a1ae432f85ef0caa1a0404a841d083e02141e78973001603541a888a706860e121a8c03b00ca025420e83510a8a25ec1a18263070a265c08c88af02ca0e561da809a824f30ac093896086a3145428c8573049204640b2809b081e0ed405b8bda824f0fd449e803712ae1144188865507da2c4c03c8351024e0cdc1a18941071e2522093c3f5127a00dc4ab84510622195434086570b9a10c424189570a8614fc21a88df11de124420984930d521a2c35083ed00f2107420f83cb079e002409380e107d20c741a383b10d2210a41ca88c28d2305bc065869101351e161f983f10dfd1bde20f896b13822652075c41d01d5181e074824487eb0fd41ec89a887eb30ac4cd8957136230b41ee8987089e0c4432b85cd0caa19844b488e9012a104c20e841f185e15143038343066e0e144d38993071e1efc45288a711520c8c09181bb027a0fd40278bc88c0f30ac4ab89b1185a0f7404a8987089e0c4432b85cd185e15142a18969083e23fc240860706660e144d387830f09181e4ab8c2b1362113c4b4899b130e0c4432b85cd090223fc32f85e50caa198404a8993068e))) (q (q (ReplayFast.packedGroup 6 0xa1a8c3510921189e3138b608793012c17e86610b8e0f245f24c5d81160e741b44c1b8242306c14447e38fb20b3c3f14ba380f22e8a62dc4590995316621f84ca97db13ac06e8bec8d1f0bbc0908610858b068416243fb884e1a3c1fd4c5786660eba62ac04908a2308a629c20f0315241e26885c318560ee44834c518e5e1cac015422781c6089a627c49d06d931362d282c49897072c1094c49870a30541c54bb988a22ee2623c22d052d31162b58c3c988700d40b880a098830b444354c3f88ce120261ec48f0971188e1848b730c4530ee0e280770b8d1c060e18700978b2f143674c3988be2fd233ec3790cf930de05a8bb682bb05840ae4c3588ba132a45fc1630ad20b122b2c30308ba22fa0aec15d005510160b184048ac315842b2844a9867106420a888e917f1274225467d807e02c2336c67d0cd9106e20d8419082a22fa60fc655061105360668c1e80fb2c3403e81f9029a171a113c4f5044d307e017806a97af119c0248655183e2bf45eb4109817e0422426c3b9076e21322f3c0d901ae036c2f34c3196f20eaa314c0910c510b961728594985f284c12a8a548a032eac12044fd8a0213f42da44f989f213dc2da43d18ac20f42616c4d10db11b1e25f86c689cb133c1db84e4918b048c4624c2b8b8606f41dc84289833277c12a89e8901f203c5204c15893a0dba23ac4750b69042626a8bad02120872607c6e10be5222e293859490db077c14f4135967a2eb4084c6510c5d040e09a89568007042400181028fcf1f9c43682d11115300e2e185bd11412ff63f6889d0816224a468c8d111b6102c40545ab806a16aa4d7c1fb135d2d8e2558b6290d3170443449798b7e25e2472c53911c90a26153828891cf158447344bd878212f25fcc52704f52f6e2e08424964b2c94184419183220c424d7c15f135d2f2e01c8a1896eb115c01c8b750a392d1e2e18b4709c92f2608b8040977b0ac452e49db977a274a31bc9db0c6d2ef64ec89cd136a26ec36689c68e0301443804bb988ae2af25d4c049009628d25d2c45508a22aea5c3c4eb0df92e16275851a958f012c0248ac696cb00e437e4b6388aa2d3a561c04b00922b0a5a5c34103dd215e153885684130a9c104492792e6249a59ac5c316912c7e1ab83a88f970aac26d87ca8f0311740f246918b821a441e645b1945a1e02251c5b30b62128c1008969011206ba58dc78105a61d9a585c05103a52bde08a818c8df716e437d4a2d8eae0b443ba46ed8dda2e124dfc52104f10b3e16682cf0fe505e616981789363126426549af85b20b1a3f5c4070fd51b1e262844a8afb1b1c2be49ab8ece26a63bf82a90ea5269e1dc887e934b1dfc3a982a70ee1268e2de839893431234597499f8652018a4cdc00f17f92666247863890d316e444e47c38b6616c42d6829f035e21a43e1499785b208ac11249958a4208bc13a48698b6616c40768868932707ec0494969811a25a24c8c7ed10de0b4444e498f881221ea4c6cafd0b1d262e50f825514bd261e27d824290e320fc43882cd0fdd25e62e0889892e706dc0dd879c92db0fdc464496b85a6228a4b4c4a30401259e432883e89bb10ec26e4019803a006400781d715f2018a4b2c8a10fde0b4443848978fe6102444b496387ee111a493c7b703661fb23c1c87f0f0621f226ec43d09b9243e22a8c2291fb16cc2d385b10b3e23f247fc00f0022031247ec47303b923e60e581cd0e6e1ffc39246ed8dda16020bcc54f0816052c0bc48e9880e2112428c1bd1349183e221844509b905e60bc860f16c9082609085310411179e42885e6819f071c06743d187a20d5c1e9460d807a046226dc1c9039a0a62269c4d305a2052430643ef89b60fba473c3d108412396117829a884706ec09084228b9f173c05042098412151a46fc02100360312211cb87084523564df84268bbb2abc50c825514b10a36146806a8513048414445cb8bba172a462c52f07d122de2e18428915b27041a345e38096178c20145498a620a9c2a44529863214a423048a5979204f2434c0ef035d214631e8288909f30545b1476f909e1dbc1da885090cb1ee4154889e901f095450547ff82c60b222cbc59709011f1644383b511311f0e15d82448f7f06ec29881210b8210a434e86050c7a1b84144813d04aa151a3ccc5b90a1e151a3c2c53102421bfa3acc5c1037610a2377c25514590fae1f5853e8ccf187c3338b348dd700c44e646e5970e10a236ec0e904851b0630d81188bc7178c03540a38092308a04fc0a30002027a34acb4b0d9d1a464db84288d1713b406d82288d0b1b54188466b87d60c421e5c0db0795198e36f854680bb072402e40cf85fa033a094c4190251111e22386ee8c7311543754623889e300a30cc07717450c8e22983228c17113448745ab88a616aa02acc1d00a915ce20387988aaf0ed4372405789a2015a1f2c1bd07c914fe2288b828a5700dc1884519889a249a28ac455163513c6226862287ef04b41fb44d385a22ee224bc1b717490c3617b830c8927107457b449188a21b3a0fbc077091e07da21bc35b01820ea2144c53105110e662138bcf073110860ac84008827096c4ec4411834206640c3440f80b606ba1fbc1d705390fd65d5824487df136422543e5816a0ee429b8b5287c702dc1db84cf07310f3e267894a879b17043ca43cb89da) (ReplayFast.packedGroup 6 0x3ec38287310e7606f438c84d116d60f8c0b18b350e320e641a5834d05f602d40e081f516a61b8c1f283cf0d3200bc025844d08ca1a3425c8b2f0d76154c03e83c907f107d638c8399037a10241f883f303ea2e5c2fa869f116d07d617d81bd0e3202d42e1841509a2050c16582f1120e22dc39a844d0d3200bc0258b410c861a9c31381f504390e661a681bd016a170c2688b550df618bc5a086a10bee1b2c1f380d317ba139c017844d17c5058e382873f01f61cc45b5873b0e32170c26881630c5e1b445aa8bdd036f139c2268bfb16262c0207dc7050e7e1cec38c84d1037a2cd43988719016a06dc20686e309a2125c34c8b41043a012432181bd0b861a84257841502860b2c178839905f2153c35480fb029207d20dbc71909a202d42e18731036e2e3438c80b509a206f40db862f043a2d5425684af0b861054234867b0bf2034c06880490e060f32234c719016a13440db862f043a2d5425684af0b86105417881c116d60f8c17d807f00a211a41e68b9707ca17c4203856f0d4e175429a853308e911a60de85c30e690f36324814305961c6417881c1005e189c5f485510bd21aa403e81f4836f12b40de86a10bee19445d980d301a200bc5b580791639058e3508c2a81ff14bc154879881f706f420a8719016a050c16582f10e061cc439284d502c6236416c87370e8e1c7c0a58409092e16f42a78573134615fc34c81b711aa123435385130a1a0f341a680ff01f611a4380440f8e9a1c2202fc05f081d1bd6600836d094a164a377ca8504aa294a25ec0c300550fee37a84bc836f052c0db83fa8dc70ee40de8af08ccf0b9c0c644758cce007a238c47108e9005e00b8c688d8f005c3634561802e15820aec01702b9054e00b81528dbf005c5ce467d802e1f2a00cc0170031188600b896c87df005c1f7455b802e232225ec017097911ae00b8bba80bb005c02e444b802e156a224c0170c41111e00b8af88057005c0154419802e112a191cc1913fd07ce37181f306450f360e681c90ddd0ace22482b2850b11241424377810e19f2095c12b188d0d961bb8c38859313641b2404d882e013215bc2ef0f090ace29c896282530bbc09442858a72111a10bc0c3133d06d615487be82871cac0da82c90285072e3ac82a70a8e1a720dac1b50e2a07340e5814313721c94166871f079a222a0dac2b70e4607340e5814313721c9420c81b50e761b7c0e68a530e32085410b841505e20acc23582848dbf06dc38a446b8b861cfa15bc73b039a072c0a189b9056e1c940a48714856f1c640da82b7042a10660e48a30856f050c15b83cd89921caa15bc415039a07240a1871905e22ebc2ca829f0532142408d82a1167a175c36f8733079a1d0a0dac73b0e32072c38287150e7e02d40da85c316aa0ee43178b410bee1b2c068846b17b9050e3a38719039a072c382873f09a216ec59e841902860b0439281490e2a0adc10984ab0e760ee45a44419967a1cfc2dd871909a21c1405a854f05e21ccc3a18711083214bc09186fe8a9f152c2a7855111f10ade057872a83eb0adc0fa82b8967b1cec0dd87108e1700dc5f4446b8956025410941f583ea11aa15ac31307110a1e29382e4850b0ad414282870dfd1c26384870a8e9b0ee41db874c8e130ecc38448d9839a072c16e89b8859313240578c4a82c7058c16445478a620484302863d0dc204f4144854701ea2362585c03304fe19ae335801e90a3021c5cd483188da1c023a4c48f0e8b00cc31c474185a2210a164c1cd039615a4164473d88ae0c4239cc4e7039e11f40f7472789a21c9a39ac0b7076a20c4428472f8b4e1642393c1cf043910962de8424805300cc014471b8b4a16422e5c5cb00d91b960dd86e48e2f083c383c3df03191a6e1738635841e06322bec5ad075d15760de88308a6f0b6427ac22b04e5020626a808087db02bc63343038afa1a6a071c4f501c508a657e801e81c7038c15882290c6a2d3217fc5d106110b161158299052e169416240298d2a01b2012c3ed17f5007e2368b0a802f1cf418187490aba1ce417f80950e821c6c3838029003e009400b83e508123144057871685ff0bfc181874909921cba213c0b5060b06f40684303884e0c1439e83030e2e101c39344278e7a1c1c1dc8740860b0c14255873d0b7a1c6c17f8095084e1c1a182c3050e81109e05a8405837a14dc21343058e7a0c0c38b8b3d0e72101c38d84d10e0e06f41dc8b4686071cf463887450b721cd438d82f106060c1420a81b7081a109434c86a10d522f442024c718e3613443a042ff85fe0c0c1c4872e98df2ae452d824f14d9157618183050ab92f362678b348e6b14bc39a4b9f845609d2393cb3d0e711016393854f080a1ce20ccc1a10332062259ec15917991bee5cb8b9f167912de5fb86f101de12da320c1bb0df619041444c6d98da28841298a0c98db094412e8a608ddb0b44376499382be264a46ac1b708122352635c08f06dd30be6178a948933126424d85b498d3131c260844a98cf0b840c644ef887a13ba1b2c0c106c92e965d28a93089a2a4243ac2d310e931960c2860c98c72c942154c61943a094452e4c5f88a2119c3424b8188aa0c220b4c16901b2041a1b2c36507552dfe01c8b808f8f0ed43e34677979e30aa1f3c1b70812109a1cbc52f02460edc26780b7072e19dc1f3400396fe)) (q (ReplayFast.packedGroup 6 0x15ec215404d81ba05cc01a804d0bf6041a239c6f117162382238c35f07fd11ae0af815b00551126047836c883f1bbc508441d88ee127c1c3440f83462d0c57784d907591006227831087f300cc25c43cb84aa0f2a1fac69716ae1cf2046c08d035d0dae155862086d30dac1b484a50801017e0d781530791000e001805e87d7000c23843cf800614021e4c0030d810f1e0018498877f000c1fa4395800613f21bdc00309f10d4e0018baa8697000c23540538006014a19cc00308e50176001805c864b000c22442278006186a108c0030b6906be00181ae835703640b381068007000c4a841a782962352082c457034d040e0058c428177036c26a409b85f62682027c3eb003d00ee0078b98801300ec09f400381360f7c04d800312ae0f241ee83d9001206ac49e894d12c213ac3114009801224d4027809b07ba000c4ab83c901760aa424186b30cba0c2449e409b8206089c5f383c5000600240d58957077e09dc04d4103809e24640d5813907b6040c15388ef066e24f400189570a7e195c30a894082070f6c0d5800312ae040c0278919027224f429f865515fa007c4a0833711dd013e027840f1279013e02780390006255c22881050611069e12a8b70809f000c4ab84510622013c477810501ea08440048935009e23bc001895708a20c4432b85cd0cbe180432a8afd0176120c2a2833712c225041eb801f054a144a082c009126a195c2e6800312ae114405d891909061514192404f8006013c48c895700120f740d38977092200cc304865f020a0d4a0d3c003009e24641ee89570176069c2a283511279069e001804f12320f741ef89571312124401986090cbe1bdc082c5e51339026e420854512c1013e0048935009e0c4c07a8339034e2f9c01880650006255c04d85e10bca17f432f83cf01b60934082409b806201b4187809a834f0024001822712fe069c1ed8984867303d403283c5044e002400181030657073c0f742279722013a001c04f0626000a026cb130d020e52001c93d068a000c1ef8961065606ac00183d9078e115c4a683f911de012c01986cf18461bf432a865f0cb618cc2f286b9009a2e141138579126224e41a0826712920d2c066890886570cac47781ab049e096422b824900060f1c0258c23126224e41a58909019a0d044a4432b80060c961ef89608357002449a4003868a24f4004833907c22f9c1e3850d00062474492891b08ae13b4127831102c6196c49186b90a3615e448f404d854e2672001cbe7078a0024027841d083e000c471898312de115c59184ed0d9a095406d84d516e2195432f865b02c624341a086330d7226041bd897d0a3601344bd838f081a230a001cbe70006096c126897480072f9c20e81ab01aa036c19588f312ea13a409c84571646000c32d81650d722ffc36b41ab864a06ac2fd8655020a2c8c09c8904864b23cc4ba8139064906ae31981ab09da14cc1e541ab920a04e40d5453388ae2c8c192865b054e2f7a19cc339127a00e448c450d8a1a00e401988ea8a1b248401888f4867324f428683d7129a246406e8009126a0d1418588ef0cbe04e419c450d87ae0cd4124834103c61432289c94d184e24621e3c335128106ae60986528013077c004401d88a2213a004c01d03560024138824907ae0f1a00ec1eb1252255c027831303d224f4228801d0a2506ae0f589571252013c1898009035616bc13781e9055a09f414f84fb16b62e9449e8513861219544c688ee8a1b013c189841d083e24a448c893d129a25044a481c300720bdc06e80510616195432c86610b8e1afc09d8073128a30541b78c0d12ba13bc496845518890f1e0278313123224f44a683c701ba135601c810716ae0c2a25cc0cd17890efe20e83bf11c225321fcc4eb09da0fe44a6449789da058a004c1eb001103ae28d8435166100264ab8009081e125c48c83c90176258425c80eb127a0bdc102820f125a2db44ae40eb89d213ac075894c897315e41058938892f24f44b080f507c214fc5f3865f1262180434b820b078d0026004840f8626013a004c961127a242400480f50d9a0f841fccbe712610f8e3b0875b080e1d721e7c8f3092225c21e6c4ed0dd10c9659180391825069e4ab810317ae12420cfc1511149013e027841d10fa125c28685a909aa16842c9819f034e314a027c87d09aa14342d485a10b22142420e83f9033e069c25c83df03120f3419283e3079e103c02744b9883a107c45588a7108a22c41d984b88a1b1074234c46910f9135643e841d095e21f420e82e708d10fe626a82e305c20fe226ac19f034e13545f083f889ab16a42d08b6e8973142420788b2895f263c3f244978f821e7a23ac8810f620aa441a409b8092026a234c87b080e220a20ac1230dc9103e0dd82a90d210fe620e83f387e222e4457840b0ff50fc61f88801080e1fe21f8c409081a22d207dc0fb10950f8e20e87da877f24641df8960879f0ecc3fe840911610f3620e841f114e22a420487f48793113c4b04325864a1fda1ccc0af03190d363d0879c869703a463241f584b604e45f6416388ae15d42e88b5081f723a442340278bd22fa2011c58f003b09f41564015802a03ec1e08162802b009c00e8023002a31420e0c0b50dc5058e5c9814281f707040b180fb0e9e0ed43a841c18e1a058e20780fb8e7e1cec38286770e7e) (q (ReplayFast.packedGroup 6 0xffa3e0c18d16ce181a39ac73514fd165e1788c3689ab287412e8abc86170fbc3fa42d59632007a081c51f0b060fac36340bb8f821fe405d89ef148e284c52a82b105a902ee2cb810313be02ec4f442d582e20b52081c30b0cbe17bc457817102061352457ca0b0c32286a03fc07f14f51cde13c83e10e6e1a0a012c30b0caa197c58985ef115e27cc4fb89f9004a279a457cbe9014201e452447f98ff2165c185865f0bde22bc50b89df1746286a401c18f083d1cd639a8ab88ebb1d7c3ae83b71005112624e8448892b1254121412f893a0e7409748b194fe28440b989ec915f05c40ba89f88f7f29ec557825d14310b4e1d9876b0f7e0b4c3af48ab9026209415487a6909f0124233884e811b05cc313408981120232454c0e9077d04ee2a2844f0275214615388528dc72bcc0c58aed0dc516f600d80c50e3d10961ba8850860716f41818424914f0dd42528b3a8df706a45e486fa91472c6c3ab47e18fc21e7415387f0912b123c36d487b83521bea43cc83d10eb1edc154889a800704340be80030055219e057858c90c7102c4694855806627222b7c9af0ade0b0a163c9af058608c4163802b0342068c031484f962a1202009c0130c19213628f852508311b7e05580a50dbd212e52a824f152921264ec824f138d211e0fe84188217042c02e435588aa0d5418844f38aee13ca1a6c34d0f79211638f8242906714e414e451d84220fac29e45178a720a62216c51d085a145a34bc1170d2d20c623383508f23102c3c8482989a22cd240cc71f048919361f783a689fb30d430d85230b410b5627e864d05a9203e4fe8171143d202e3f8887305a2228a404c8a1080e22522b4c569040622fa402c7a3189d1f1e3e387b68f1b0f1c62d43b5932225941dc8a2c87670ed41d98797076e231a1d9c3b307721e32400c993005517662ec8a5880ff29dc5228a3100fe29e23ebc4d1099e1f5a3fdc7fb10691ffe14782bb035d1ff62718a9084a72a541298a54883f31b420f47fb91060b4c3f247f98ff2281c0ba89e28ff305dc0b88a268f8327b45298a1114ea1f0453f47f7845e26fa3fac5870b0610f23f5cc350b8a0f1a3eac32706b210623e3c75307721f1a342c5ad0d091e6e21d8b7a8c1f091430783be876b1e6c46d83b511951c7e076871e8f9b15ec55c47cb901e293a3e0c17301751dbe4c384fb092b03bc076849504811db6307837a894b1284252476b8ede21343b583b30ed9128e1d483a7033606a425147bf8e4a1da61dc83b30ef11a2642487690772211a30dc43b0d1110f617a861a883b110421e84450839165e01b85968f331e645bc47a18c5222fc5bc479f8b5a169c28383ee89fb05c427e4799917e302a336c0db00ee123c33647858a4615941c2475f900a1d7c1da880a8eb70fbc1d647518b4a169c23d474f8a721b7a38cc44518b11a4e52a8a1304a229d2200c03908010fd601c83f4835700d40d54563806e1a4a238c5630e3105860b084708e9b0edc5b5474780e201bc3a1c01500550ce60e783388e8300cc5e2473f85de306a03ec1c500f9179e17785e68ab7136c2ad473b90521f5416888188e6f1e8c47044d989b229a2392c72511391cd61298a5a8103227444d85b901011cce14d84db088d1b0636081c9052d020649380810f6d1cc62e38c208103223c410889b10de22143f6889d0a5e048c17880808e5725ac3f84725907a0b4c3f646538ca6227236fc4db0dbd1c8e41b8bad102504be09781ae8e3f03bc0d7471984660b0a38ac7ed107a0b34437471184620b02040c55101011a0e34182788e1b1d0441942cf859e21d2384c86b0fca0b4444140e394b22a9c5508a4b01c629ea382c5a70b2502060a480808e07042c088802a8e03004462744b588aa2c9425a433980860ce20aec15d07fd1bee0d08093088d1bde163815b08ee0b0a377c2f5088e00ac0d780ef053d04be0ae844880a7014c097452b8a5627aa2cbc03913bd0bfe5dc82fe892b0bcc0d7438f88ce165c2c7436f87b60d1a0fac26903c9023e047815d06dd04ee01881f480ff125403f838f160e04ea336c2f9106117662768aae877b0e3c2ec866d07791ba61ee827a88df11bc29e46e380c6054a36ac60102d11b2e3d88881118a21e22fcc7b10bf2219a360c53905351ace29c829e872b0dec1ca46a988ae2d8c55f40df81be103420388088d2f043c01546858b4a1a12346c40d0fd51a1625485388d0714141f045698ad21ffa33dc37b17b119761ad83aa8ca720f4287889a8c47008406246219822090a30dc539042118565398a5104aa283a2fec0f3005517ee24d8563083115fe2bf88a28bab21742ea889a837706ec3a94395872a0f822fcc2a710a914e629d85390831129625282108bd3111429e45e1829604a22eac2a70f6d16d604480c4895f12bc43e404d809a2812083c7cd020d16be5f886b0809b2b4c5678a25009a2b422d4c47b0895168629e83c68aff218c15387bc8ae7068c0cd818889b3136450c456f846200aa097c12f035d15865228a7f14f2294c53e80250d0630922a9ca79071e29da2a7c4510d0914ae22886d50a5514fe0248467121514d612d8a848a6703a40154513811e06ba286c093005514062b083d289fb00d42ff85ed165913e6076812e89b3096c55744b997de1ee224fc57b0af22b7a24ccbbf16f111de1a982428857) (ReplayFast.packedGroup 6 0x62e44e87f682f32d7c5ec413d899e1f9a071c0e3059e1f8a071c70d0fc5029e053802a805b200c1f04025841e04f401681e903160e141068143004a148c1328af7098e038c10384ab124e077c0f5834710be05e43ea8991033e069e1da83b2833f2aa44fa81770791065e1db8884817705dc05d418b804a083c106813d15ee131c0f4802d01c6081c15081df03d60aac1a3885f0e6e03d41318179101625941a6899103160ee430183b50f1d05e61c2814308e21e8c11281788317249c405834d132225e40e5841510b105e63ea8c48827b0094071820d040e083c30d8719055614f409e8c3504ca1fac57b83fd0e1224da09ec0250556077c01681eb01c607a4103820d041e12ac57b8737021e098c08b872f068e050c3c1885f06521c24112802a81cb0ee406f40bb897a1e92012c20d028607a401682ad004a131c260853903d60d1c07185c505ea083c1c280bb0f3619ec1d083248177083c012802d070a08340a181e9055a131c260853903d60d1c0ef80e30b8a0bd413e820709560a8405d80e507322bcc08680f507b20a7c210813d002e1f543e083eb0362152c3b5878b12f20ecc287857d0f8e12ec1818407111904f617a867906a60e8430740e5870a0d1c072885f0237228c39283b9107d03962e282f50286040c3ea83a106a61cd4072839482070ecc3c582d30a1e2a12072c03b01ea249c17a814308860c041ab83a10dae0d4c108829f0bf6046c09e86050d3a03944518725185621c2072c5110b5229d205dcaa9017605944fa8a4b151601dc46540bb94f6249c40b87250f46037c3468b3509a2209a012c02d03d207ac0ef80e3055a09f4103820d041e1c645ec8347028602ec0b2818d022604341ec802509861864039802b06521e0a012c4ab004a127457788b3031500960b2802481771c645ec84ab0e5e130c34487fb0a2100b607181e9041a081c10782a10762077c0f5821706e60f04199802d04920aac072873704ca02ea072caf70836131c0a184ab01ea0f6408b8103002e1d440a183d3058e0392081c143088611c428080e58102249c60184290792067c34f8409034e1b243b8842309ca1f9a016c2170782038c2e282ad05ea00b43b68bd8805b083c103820d028607a40ef821706e60ab426084c70a72158419983c103d60ec45c8802d15e62bb40818113021a018c0cb850c805b03d407184ab0542249c01684cd0b4e1fe41e9857d18060f2459a819f107e05e444f402d841a050c29c82f504fa038c2e281e9095610f423d85fb005a03942ac456187b211cc020887b053d0f263f787d71669085e1d8820d041e12ac10b8af70e5d085e107820d03d2038c1e1871903be050c5ec82ad05ea0f24020818d07c206fc41a841f051e11cc10b812e8793083c106820703d2038c0f583c3055a0bd438c81df0762050c25583c9051e181c07482170f46158445987008afb1edc329889b111e25e425d456182861cbc576811310010f261e183d9055a0bd413e871917b20ccc1d88143095615841ce83c91166040a1e4c4ab037e0f241138011100a00b22b0c5610ff62bcc576857d053d12f640888070c062032185c0c10979040e37181130319038e07185870a4e0c2c0f4820d02860ab417a81eb02060d1a2acc2ad053e1bc445483e0875f29ec4fa81771551038e30e82ab03d60c2c0f4834701c613241068143040e1cdc13189b90ab21b1c193878281c707ac18581e9068e1874155820d040e092426481430e6e0f6413189b901c615641d78366902f1fdc53d461d83d6077c18584c903d2081c106820f055a18743c184c909561cbc0b2866707b20d9c012ca8b13ea00dc012472f924e22ba30ec2f504fa0d1c36584c9028612ac19383290d8e1cbc40b84c3116a059457688e70756313c03986198d1214444658a33152227bc4e68a470b1e00bc30e85eb0c322a3a465cbb90612195432f8afd0bde2e9c464c9fb136a163c4f248b58d12144444ec71510e20ee43bb4511950a27b42888a75148a22744e54817828629ec3fb8af315da22d433347f7924e205a397c23913710ebe19386c6861712fc26484c5041a050c1d7851f0a4e0f0c18582ac8d97167c39745078d0e1b2a1d7c4c9098a081c10687f70a0e1e8c4dc8bb50346057c627814307860ccc15683af04720fba380c701025d141e3fb84c9041a141c1f086f10b23107c41a4507841a1c6c3fb81eb076213240f48143041e12ac1ec82ad04fa0bd40ef83c3066616442cd859f08f61b1c28380e9051e085c01688c395da22d6089805f116706c4457c87f103620a443e419f911a10543da41198ef62084447886f0f6e224c17880b50246067a016c119124e00b440b8a7517720c445188a81139622864c68654902f21c438a8b3509a2204c40b82cd0fa51fde3fb820d040e1e8c4dc8263115d1fde10688a10ab3156438d88b30fee1a0a459c3d904c6141a457cb3704f1228610681430d8e083438d81eb0666077c2c8859f08f51c6e2ce871a8c6f05c450e43678c6e0d9a19cc3390d8d217e4e587f514622a0462a8a74826f04dc16b4831819a23b22d4c9cb150220c451845038a06055a2c8c143098a1642211c8990f72108c42f4447888e0a7a2c8c5910b4e16a244ec07707f11fe644e8b3511411dc63bd87710ea51fd64f680cd14f5108659084208ee3108c3b8415982b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb40aac0af15ed046e1a18b4a823300440e841038226043401540a78606103420488d680af288c56481731401002601683130232009401684c90956002442088690206298c02b8a6902360094255810309922104434805714d21dac10784c709820054053815505d60cdc21b810d0e8d0bae081884110d2015c00a83fd066a078c534876b086e044c086830b084200aa0aacaf30d81015e1d8834100ad040e43c89ab115620fc0de84d100ab0ee459a4009805a13242e2820f0232009400a8ae901d205540538009007606fc09f8a6d00aa03141c2810306ae298c39280e511450156012801507820d0447f81ef00aa183c575801709962112053c0e9040e029c36e8503047d055608c802515d203a401684c90b8a005443c82a313560bd405380090996005c11c80e30c1e29fc1e083d101ca0312053c4c1098e14e401283f701d213242e2820f040e0bac0538017090a132c0ec8071066e0552053c2f501d208e43078113014d0bae17a820707820d0c30784cb0cf2005a0e5c0ad00810466012807f064e00b42648015040e083c2e2811900e20d1419b81e102aa0a8c5318a69031a046a0aac4c709820bd43a7853902be0a7414c8021086e005c43d860f08f6169c1754119841e010401684c90b8a009403f8841064e131c26084ab002a0554242833503c6005c0c6892702be0a8c08c8a6313d60d3445180cd02e226f20afc2f50e9e14e40e58021086e183c14c4155841e081c26483fd068e07bc26589c1002e0acc5c7815502be038c1ccca85150215145314327804a00b42558399076201fc4938118848321ec14d40ef848609040778b6885a70194195402d818200b20c5c1e103c622b202fc9f5154e00dc5c3402d8316017c08a802c831709ec02fc0c100bd01760e7804300b9017e41a805f0e32062c5748607040e1e8c23a846914d9062e31a802c80af0d0c0f781cf102620fc02b87668233204c169883c80ff01fc08c85351421046612c8257144101fe5318a7304ba283a02fc0c1031600b403f84750d12131425f8015040e083c16f88bb0a720fdc34488bb05ea2ba4378849301ea00540898aed15e604640d8805e85ff083c1ee866680ff01fc41a418b8d3600b2097c1bd0ecd01fe0628ae9005a081c16f869b0c0e13fc45d83f706860d040f7829300fd03165348aaf04b229ea03fc20705be22ec17a820f09560054461402d818201fc01682ff0ff6298a016c0c1025e062c0628ae9002a00b403f84ab097e13140ed823901260bfe03f847483b714e420c83ef090a0764193847a831704bc0608ae900fe062c38c8607040e1e8c3fd8a7f07e221e4531418b805a030403f812f15d20024265801509561b1c11c84750127062c531402d80fe0304103812f0546024c53180c503b60ec444e87a3005a117c19e832d097a2da4224833f07d207ba123c0b50e7d076e060812f00fe081c04984d9067600b2049cae9054600ec45d813f01261b7400487a315d600440d18c4f03de076c1d88783066a0ea20edc34114d104be03f8834818b0f0c3c184d881271b745828b690e3101fe060827b04ea0f7404980c50456081c107807f025e0d0c0ed870914c5076e3848a81150a29ec2a284c2825f07bc0e7812f068e0c742838500825f12ac097407f890e0cd41a081e317ea1c2403f40c58182024c38c8c1704f617141ee827501d200541238207022e03140ed8337068601bc2b785a709761e0c2fc8a6883b712ac1fe812f87621cba049c0c104f609d40748015097e1314103820f025e265429c86c70cfa132c0d081a9066e0d0c3a3809307b21d6c1b3412f818209ec1ee827501d2092400a855f16de045c2cf85a30bf206fc097833706861442097c51d0ad600541fe81ef07860c2c0cf812f03b61b1c2748a6505fe29ca097c4f9025d147600a83350682144625d878314d1143629c867c8a0f16c44b2873b016a134410e85070c5514063bb87f51395132e24281d903dd0ff61a38c0503dd0db6395884086cb21b415642898c7a0a2209eca2d0a190306012831301821714103820d004a117c4d884cb0e32144409e83fd0b220db4120413d8a22009422f80c10996126c38c89b10b8a0d94106827906da04f41d88783097a0eac0d6851c827b03042e2802508be132c106851104f20db410787190c3626c41b284ab06760cb41d3813d05e6168209ec33b031a1414280892712ca264409e8b348a230f7401243fd89360bcc1fe86f706db0bd414883c681830834365871b03d6077c25f84c9002a009422f833b065a11ec20c85110f060eb41d381a301822c441b64511804a13241ee820d041e0634255872e8233046420bc9a70eed046608c8417112514363b087730f2617843c745018f7e0132272c57301610fa61d383a900b223f21cdc52f02460e6c1f444bd802a1c645fa864d0f050aee15d82e8857b0a4415e821089770c2c1d644a385e608fa238c02b061619721a9c3530ef9039e07380e288df006437740038302000a211caed08432bcc03141cb8472072a1f5c57901750e565bc84a286a71da43bd40c58e3211bc3c6405b80b603121a6c7dd0eaa0ee43ef432587b22efa181c86311b90c06019803913750b4e414883e859f0294055802a842f160c2c385210671042e0e780430215039e01e860d027e039c16041cb844a111a0cfcc570785) (ReplayFast.packedGroup 6 0xbf622782fc878f114427682fd8af20bf21dac4530a362dcc18642fd8a362dcc248421d943200c44e841f789a208720b3c41908960f1c2c940d780ee11541fc82f7091e05b40b3802f0c721b6c36787410b7619540638b0d03ee134427386d1032a035c0238c3a852f0bf414b42fb88a2100a0b0c5ad0769056e0ad8710818303040b0405980b216d202fc2fb00bd039e16580e68483136c1204003807a000a16ac2d50c9510fe155853683270bbc2dc85310b3105060c981408607121c18141ab888e0ab206cc0d9185206aa21dc1bd17420f3a217caab08a22a2a1a8c5750765082601a83110cbe1804093800b0201068e024803308aa1244233865518be308c014835115fa13840dc82090b1d001e228800683371b1459540a3819a028a0c3c1a30336061a06fc0df11a110862068790852f071c604412d825a0a5a011c65515fa008a20dc3dd012a00121fbc4931125088e2aa8223178d0fc606d817582ea2dfa1f7c45516110fae19d83e0852729bc2718a688393290c538831f14cd00ae0e4871f0056200440c402b83921c7c14985130055057e0af8bfc876b167414880ba872f01543f2886b059a20d41cb88830596222a1cbcc410fc90a7643d868505390ce61c884030c2e2f941cb899c800f308c003874085a3033419c40a180ee18942f586bf16c202841688c3c85bf113424086bd16550026143805514e20a1c16f8a65050e0ed400480af0ad621fc2718a69040a0d0c521874913910026143800914dd0fa622a84e318c50a1e14383b5015e11d21dac2e700aa0ed42ca43d18dbe2bcc14e42ff96ee2d52143c055050d0b7e17f83db167103be10282de80130b9c0048595076a07ac1ef80ee879f0344182816081df0b9c0048baf03c61b7c07780af04e60a8c1a08a690793105c43e40ef83c600241738baf09f608140f586df0a4e03ba1dac3df0ccd002617380088033006415643b397d21b1461e4111822201021d0c4e3180d063e0c78bbf17a9064e34f819316b1041e27680db020d0e6624781f8824f00dc09343938b3e1c121c2c21105220f3a1b4c2550d1505e60d1817886cf0c6c020435f87ba0e221abc3dd068d0d4e21d843f0c410ce6271853e8583302c160432588ce074a163c1a312d230c2162c48f040d0a6e22684e30b5e146212cc98b157d094e3548b4e84630724030802a842f13ec077420788a610ba0e8c35f071106ee6308a80834f115c2e84197832e2aec2298abc832f113c2268abe82c305840dc877a82f306a4079830a82c303043db415f8d1a225a09ec451061104be1298a74821f0d4c3e283b9032d03060de81ba8177128c23b409386d20ffa040c2450c461f0a02fc2f705f22b5a02ac20d0011014e19d832d075101360a985fc805b04bc41e402594da29fc12c8ab88013002400bc02507b60302004c00907b600240268527009a00b41a18071068a0cdc0f083990012117410784ab002a148c1eb83df124e09cc10f809309820e1400b805500be0bac536805314c6015c3ad83ef021e0d5c0598231027a03944c84055924e0054162874f03b614e40b0841b08f6133405d805514f602043b4880880ab25942d88055132102ee55481a714fd024e22e84ab097a1cba026c02d068601c419b81e10732002422e820f040e12ac00a83d7009a147c26484bf012603bc0e881db06cd024e00a89b90a2e0a8c049404d88ba081c2778bd902f217140af8c34805b0e64004845d041e081c00a802d01760924293852307ae0f7c1398041042e07bc19a8485064a1e142b2849b097a0b1c384804c842f171422e81e303160ecc1a387d5070902ee00a8009005a0e6410783df008202ec0f78335090a085c28f86c6842f117410384ef17b217140bc8c5b02bf057c1518a62817711741078207039e078c19c818b00860d1c1fe878109de2f642e2837b0a720a6c1d0887a805b0e64004820f095600541d8811b0726085c2e283df124e09cc10f83b3078202ec0168a6d00a60f243f643b3839e010c3f5829509f90e4e004811b039e010c00a833909de2f642e2839318690ce628f85830b0e0ce20bcc17901c50e6638b800887270f043b6437390ae22221adc8bb00fd085e0e48216869b07342994329854e151a193c0870de9043e1e0810e864b1164181c4850831043e0878470846701fc09f8ae883a321ec419410f865212ea05dc4cb045e005a047c97308510026107800880af1d7c3ae83b90725014e02b817702ea2782016c927064e0f441814009801200b4189802480130c94016831300120e1424e827b07b203d413a81d1002a13240298485068a005c117823300be0bac5318a6d13d60ed405d405f93ea29ec5348aa902ee1f82029c313070a09ec087811704ea06fc1248015069a062c0f7806f0e8e023c045805f0f160ecc1cc83b505e608ac029405f80be29a21a6c10f022e0c4c1ad830b0d2e1d1c194801907f90c96016837306860f041d8831303a20024255801509921304263802504f609d407a821f040e0d3419283d114c629b44f583eb14e50f4649387e1064e17543d388270c822052192c92709560c0c19283271016298a1a6c6fb0a190c962558303124e08ac192832714da029e05387f0864f175441484b8860720bc3b287a9105620b40dc8bcc80bf2a2c5558aaf0a8a017a175c5d5134a0ee425c41d18012)) (q (ReplayFast.packedGroup 6 0x316296854d0a1616e41d68662810b0214535408782fe060c0d7408380721baa029c3d507b60cb400a878306360c640298395058e18a41d381950c9a08f43cf4053865a015401f83db067e0cf40298083019a1dda041c9fd13e227ec18f89e680a7275c4e989cf13b227544e28575091e0a6a01fc0530106082c0f4803f07ba066201fc08303be0cec105814300a600fc1ed832d07aa0f7418c831d00c6054c0ae80c501e6083c07d82ad046a021a07dc1430476021e3ad81d5010d0316105805302860b3a043ca7b1552127c441408384160f6c19d833f0dd20f7409d80c5067a021c1ea808301f6057602a859482770f6c10583dd00fe09ec34440b1847e140c121408394522b3456c89dd15b604ec56e405380a60f7410583db0655014e105803f0162020c4cd820f06ee00541ea888b02ba0cec02983f3064d0cae01f831d06760cac3df837700a60752195c03f063a021c19d87db06ee014c193c1d515510c7604184e482b31efc5578a19155a29ec2798aa6812722f41dc88b8810f0f741058143007e021c049899b07aa0572049c08707aa0562043c20b02860cec196808706ee103c2b9833b065a0f5418c88e70eb6024a179c8b10fc90bb60b987e485bb082c3df42c7977e2de416383fe82a3054443942998d0a0a62080c5ed0bfe05cc08042b985de0bb44294287816a034c3398bac84d3123433f866f0d7e0eec1a784070961084601b803313690736276825516c906c64e48413137505be154888882a321443d7412d80aa2eba076c1d7025902061f184210f2610243cb402185ba1bc200dc58b02a207ac13481e90b120b742c2834b09f605bc010824501da006c05f81b106de06fc17983a5010105462c580bf04d20b740a884b708ea12bc53640218406162c27d826905ba09140a884b7017e06c42c48585039a06fc1798c5d06860084108834b09520a5429d82b903dd00861cf8020836309a416e8bea82a30f6c105820904d2162405f82dd037e008205fc2e70a4a1c1c05780be81df2bec61540bf81de2f0c2b98095072613ec0e6850908e21bc419584b703620a1c05f8b45064e16dc0a883b109861d6c18e8417111e0e6c3db415187560fdc3bd886f10421edc0a880b505da10cc091888e8757206c3bb819f816a10ea05fc19f07561e0c440897910ee1ddc40d887d017e10ea238c2650011064e6198192803b30cc00e4031986600c20bdcc3302f5035e61980d688d330cc2cb446398661bfa22fcc330c7d117661988a488b330cc39f444998661a3a21ecc330bcd10ce6198bb6883730cc30943cb9866175a1dfcc330c210ed661986b6875b30cc35342118b12161410843a9869a1cca15cc45b057210621c2c4570e7a1bf432b84330d5d0dee02a81fd04250cbe59d8441167617a4197400d8eae00343b3428d8c2e012c1464005975e11ec00240bb887a02ea1b9ca1d00722a420b3c9fb0c6e2a02002c00502cd00ae002802a81130014044434b800a0e12198c0050ffd0af600282bc80070014001432f800a229a195c00510310bce002871e85bf001425242cd800a0efa15cc00506f50ade002834a844f00141134211800a08420d7c005035d0a2e02a8212850b0a1420c4257809600a2010c0050c1e00842de424b82722842123cc3b004d08261e0838a834b09742bb83b4833b05cc10441898496095c506406b83fa07ec3a740438a8a2882002c2b703d600140218247128e106c0ce81a512aa01ac4ad820b051606241bb41ad86e61eca035c20f00870154123806b1222010c48a81ad1226119c22684e30c161ac435f84f11656216a0d6c33d000901ae0d68043009200bc02a82b703d60ae4066806b0bca1ad44aa804308ce182c4ad42b9848e251a15bc005067a06b403282b6835b091c0d688fb067e00120d6c00500860bcc0d6832f06622404233805512061134271848105be1ac447886bf16f213c447b41ad835a16cc12383ad03aa0012145c04308ce182c35886bf09e2250a123c33b000900361668774800b091c4aa800503d200344764005926624ec12382b9000a00dc02181cf03de119c145895f0a8a0bd2145c93b000a00dc0218451051609a4497827f066e19ac49f42f588a21e1a15cc2f505450036002893b048e3074145895500ca0ae4021804900660bdc0e182f5040608344ad892b121e01dc2488029024e197c00680f7055a09b448b428b80aa0a2a15cc247056f0cac021428b92760014179809504262de44ad8937006e250c24686390af6253a123c341008607b44768049000a24ec123890f00aa256a123c831128d0866057838a83ab0c4c3c1419586160ea2080cb29020102f622b81d4808b0bdc02587308063114c2768031034e2c8c5b285710ada1954022865680f700e40d3404587ea04140d9863306d205241e584ed01b6071c01c82f7017a0ae42478439008a112423182b6808b011403d85c6817b14c4177812101b6071c01c82f70c8e1924322863d0dc20654355828b0a9202f423184df0916086426b417b829216040bd86ed0de630ec0228194812f123403c8b310d8a310a00ec4910cbe179432a8afd08ce0124070858f003a1824123806a801b025c033800c889f2b54571857715c1112634786e70a91100e1c583890782302a075c57708a603aa1dac3b5040f10d410343f981b62dfa0d3c1a70e79) (ReplayFast.packedGroup 6 0x134405a82f1037a22dc18a8829120e039434c86a500ce01a45a08b550db2123c03b811d00fa0504013411d88920f2c2c7811d0c3d050605a8149028a0602077c48f00ee00bc03685cb0bb6177c58684390142088c1cc402d80aa20d4189802d107a03bc41f876706920802090c1cb06920a1c15a402d856a00b41c140ef907e1d9c07783b9107903be41e884101de1eac15387590d3a1a643438b411072231416a883f0ece30b440940ef90821eac41e88130eb21a7c2fa869916821a7434387670372050403386a5107e16fc38e8721016a134412186d901de112409080d90dc903be16a88c5107100b641f80af0fb20ec404a883d0b8600b43b388130da60f942688243081a10242f885f7108619dc41d8b410da203bc39181b716a90a6e2e0829a806300e401841118156044210bc01b042d096e45f825a82fb005c10940bd855605f201cc03901790c1602a886680a70ec4029410180aa297a00ec033003900d601a810084ab0dd4197410784aa041a119c24904650116019804481b300d406c409381261e22181c849139105d622a817481df0f0418140e5877203bc182408181ca020218ac3b90aba30aa187c06114e90c2e00c81ee849b093455540438086283a126c24d14d10c0617880b5077d00161c9800481070c040414297961e18e20f3c2971559005600a81e680af005402b417d802a05f20eac01503a90c0e00a83fa8533005414c42cf802a0b3a002c015000902ee00a80ba80d7005403542f3802a1c0a177c01506050b4e00a86b285a30054223429d802a0a72081c0150205076e00a81da858f005428b42c5802a11ba15dc01509750ade00a830a8567005434b42a9802a0daa142c015089509fe00a8418844f089c0ca40c5861a195401b845105ee071444a82c508fe031211ec27f00a20c920a0c1410eb106ae2268a8282870bbc11e40c589be031201fc313007d031625680c481f7138c62f40cf819e291c2478a9280c30cfc4e5806113da06ac01f8a7b07020de45418a7f065a0cf454084e3089a29e453b855301f60df2030c06100aa2a0a030c33b14f6050c19e8a81012a0cfc4e584ab01e628c41428a7900c2084a142c33d15020cec53d833f1396138c04a87f5077a0cb453b414387ba02540c682f280c327b40a183710122129c53d87f5055229dc23c806103be301418a831705090aa6271844d005e178a14fc4310db5035e03b845501ae049a14bcaaf13a228640188a58850f02542024281850e0b4c084425196fa0f5c55341d988ae1a54187415785e2055a0d7c0b5076a118c31882810db1062623284671581060e22181d90db9047e0c18189141e0944528411d823a047c2e94191806e0642043c1af010e0aec14f426b90261e9c07e87d2817b094405e42458f6203f43f2421d87ba2a2a0f3c1e7108e09120e5c74d179e2d4a0b7c16f106d0656001860c82f326ec12e89d881bf0054426404d802a013200cc0df08b60a5c00a833506820064291805681bf0f7c14b834107b6015410c81eb08b60a5c00a83350682006402b84fb086e0d141eb83db00aa072c0bc82b3163e0a8c168851f14da0e2c5ae808101be08145318b5f07721c5202bc195060500661a2834107b6015400a826b07be00641818b89091215ac087821d05522ab200cc297056e02bc13580ad01520d0400a84fb09ee006415982a307be015c53442b786820f6c02a838b052d09ae08781e303d60d141a083db066a015415b8a6904d60b1c54542b7868a0d041ed833500aa0ada154c6391515015e3c5876b00ae1f1c07e82a9141d0b9605b84cf167e2e52041c08314250a5e1e4829685a307ac15bc1e314d22a2c15b8aac858f2ab44e88a1908aa2b0c09c8028852f0d041a28335052e0b1c168845507be0874188865f0bca274454b830f14310b461a0833d15150b1e1a0805515590ade22a89d1152e28dc5858a58852f0d040f58a6880a70c4c029423f88ce0bd2025c04b052d08f6090845c845701541724201899e170c2ab41e7888a08e410041ad934a12e41db81ac80172e0c32f85ef02e2310c0058b7e83570dfc01f41858c2a08fc11e41818db22f0410d417d85b208ac21f899701da00f42358c4d0ab5030e24c86288033079c0d54003830206145d8814302fa029415b8003059e02bc08a80c300320f0a061c181030a2ec40a1817d014a0adc00181eb06ad006606180188587080c13d42c188ca119c562429b8f2a26dc5ed4269819a178a12dcc6b058109362a28aae84870ee4213416d8ace05b20fac01b03e902fe02a80be805700ac24a40d980ea0362120c451074108fe127825b141902160428a50847b2884530824d0c2908ee1498a7082f727ac0bd89fe82ab0b840aa4235816a08464838c2b08fa1a645a0872703dd07f626885f10bee2d04368873903ed07361ff83d303422f4a0d9c11708e905ee12789e882db07f416141258422273401789ee81ef0124019845105ee070c03c81270e82124401481b3018e195457e85c70b1e049407b814508b90316062843880630954018410589da00dc17b82550d9a036c03d8b2307ea0734082865502da16e4098863302f60da20eac685048106561ac864c83072844531824d14a505fe450849082af106c316821a82a706344d987e4827716742d285ad02ae0b3207dc2690cc903ce017844d05a1))) (q (q (ReplayFast.packedGroup 6 0x82c1ee8125041a0f7c12983d9040600b407a803b03da0c0c0bd83110caa01745308a4f153e2acc03b804a80bb07b4129831102f601741278a410196040202ec6550d0231bc129808501a6102c02e403b80ce03d4007820d000200ec1ef83dd00d60a840f581df010e082c092825304062d741af83b106920ab4104827d028e043401682e9040215a428780a7151e2ad416082f4810f02444ec406b81d203d4007820b04060834000803b07be0f7410f808b00d605840ef80c3037e04fc12982ad051e019c13e81250412051c47f8087021b15ac095810393ae02c654981571575022e007820d00760f7406180b1076204fc493820b054206cc1af8349135622ac14082090115030e1a080b080d729cc521806b14c902c600783dd00eb2d74033403b801e00041068203041603d40b2803b03d6077c1ef83dd00e9027e066809f029901d60928075136a275c4e989d9139a0c844e2407584a60a840488ba901620c4461180290cbe17bc03a89e5004627ea03ac1b9024e1c2c0638075149a28ac0a1817e8163291c5478a9306a227ba048ca3f152a2af40d18abe80770f7c1ee800f05b60594000820d0406082c01680f504a6049401d8a7300ba087c30384e914da290c03580911596280c28783b2812301ac0f98aca80d727240928a71019627aa02ec17b03da049c03b8a4280770004012c9ab1156259c00bc23510f1003e0008017005a0f7c57480e902ba015400781e3004a0174102803b00d60d6c0fd810280d703a402a81e300ba0f442e285ad090e044c03582cc80bb084c058813b0dbd009600b83df02ba01540168ae901d218341ec80250426057c5df818f16f20732007c017005a0f7c57481ef03060f74074805508c20174119860d001e084a02ec017005a0f7c57483dd00aa07bc074805d042600561ec8011849a019a007c00f002200540ee401783d2005c06180030426077c086811300761d0c048835f00cd030e00b83df0b2a0f740f5846107b204640ef81e9055a0d5c061812f177e06540b682d2832b005c07482510472065422082130806076c1e1412f84fa046401680e313962a04097860708860942097c12f02fe28c2061c1bf055a005c1ef859507b20f7401681a103520a3c11387350426093406183ff07e5014602883d284a303a400a81950515093615a8499080500ee211803a840308044348c0311b90806128824d04021e5c46687cf037219d43a6420184021d4c20a878e84a31f4446d8415119d09363e488c7082a230210ec21d09b108f616c802c84530b84016421185c600b2107c2ff1855041e0838a68806309bc1368261157a28740188a5c83f3249c3f687f10d221fa208dc00102360c2c26c41ed909629920ecc3db07ba01fa0e9c27515d200b20e5c11500590726159802c837b0f7c23041af84e6047c016418584ee0614016405b8746016a03fc07f032709ec016412d85ce057405f812d15e6072a090c0b70b8604820b5c0011391055e0bf8a3c828f27140a0ca2b149a05fc523412b891e30f431c86bb150e08a451940d38cb21afc5218c3d14e1019625c84d1134a02d417880650be217dc5a086d103ee139c1d682830a822182032c9a5037202d425c82a101a6019410885d481331f8449384b909a2269405a82f10f761eb4389870f025614c40c9814708be17d431684ad01a2034c04c8140825712e426889a505e21eec3d68531035d01c604a816b051607c40ab405186ba0d8c1e140018686074c03381bd003e015419f834501521d1c037807103d20cdc0f08205041600040e481d900a204aa0ecc4e3025500060008a8080a30cfc02a83450686074c0f4823b03c206f400f8ba5066e2a7451e8051183d000655d8a4d091e2ad42bd83ef0c721aec0008373161a07e41a68bbc837b015419f834506862a2c0e08345067e01540e981e1041606f2095c967025612e20e9c343067e06b602a838b00cd01463308afd00a211b432581d3071a09f40d641c18ffa2a4a0decba5152628cc548830f187e1ac435f842b151d053e1248474829711d409582ea827b0f5c026401f866e2a5c09e8019007e10bc545814b03d207845348a3700322aac23282f50622195457e823d003e296413e82a5054e2bd41288a18829700cc4e8813d07be2f2a09ec14b027a07b40f4824c827b04f450c8aaf1646196c35c81ed1556053c55682dd085a15dc57f414f9796005c26c8384827b04f41ec8aa6827b083c55784eb066e2ab409e81ed155504f654b821d05ee119409e8655029e2c0a0a5c03f151504762278a810af215ec5724107951628644e88a9703b22aba077c453020d011e1dc85c307ce1a7c36485f50d32190c5a086a5029610240de82f109a202d418081f716aa090c0e08bdd1296011c23380770132113408e80ee850b00cc111c4b50862153a0e5c3650011064616b82af0a09032e18686590d7e197c2f78655161a114c190819116c22fa461e80cb09a506de07e812683370a14254827e83030e7446f410593a22abc5258aa90aea1d2204fc9ad013d00e601c810482e727a44ff83cd13f105be1878a950aee2a4a0a4c30f14fa2df45084145859613d41cb410782e615d408340e583362cca045c16f0f6500de5388037053e14aa02dc08b00b500de01b89ea80d309244c3406790360f2443f877710fa1ca439687b1004f) (ReplayFast.packedGroup 6 0x9e450f821f1646197c0588c23070a18042f280c902d211640364061805a077c01f8029174a0254493806104c6081408283090cb6196401d86b90d7e0fa404e80eb157901865d2808300f601844e180fb13a10186030809989c60a12030ca370092018203dca1d157a0474103807a80532e945498a3315222a2c0b784670382182c35882050d7e12cc523401d805a002c01f8ba5012a00c449381df07620ccc00e8abb1506275c51e8a9d158e2a4c0148abf04ca09c405f4029805a2a0c0148a1f009f098c0638100805300cc20086550cae308c1c28afd0b9a150c07086d305f5007619983b1005a002c01f8ba5012a00c449381df05420074284826504e2020c02780970052272c4dd89c707e2274a014cba90d9e00a448782230caa195c27086610b9a026404d8a9914ae0fc450a409b8c2e2f941c880b70f2a303c1e7409995fa0bdc5088a53146204c40e380db01c211a437c8b7e812f28745408a5d07e22ad2027c02d04ca00e601f820507ae033a00ec333005a00fc5d281df003a098c212820500722c3c5c0803b164d007619983b1007e2e940ef8083003a013c04b89cb13b226ec2bb840100f6196421a86bf07de274a04bc3b1012a249c5d4806080fb119c351828d05aa19a433080b50bca1ab41e7899d09060a242f94061805a00a448783110446195432d865909c22bf435c86bf00c208fc2c780e1065202d42f983ce80c328c40758a3e809f275450e8a3b157a2a6c08e8ba916462dd403d8c230caa19644bc84350cc21afc1aa864b0a2a0b9200ec02d04f2087c01f808306662e9449381df054227345198a87152205bc5d482f9040a01945238215091e30f435d866115fa01f45f281290b1d002e01881df005a01845d28125003a026403c804f04e2025c11184e30015025e4fd89d51476028c555404f805a2e9404c8125012e098c1c5804f0fca21fc27183ae813327f44eb8a3d027e2ab204bc125013601e411184e314f627d450c81a5155d01e60798a8a803b0184018802d0556077c150801d04ca09c403c8abb13fa275c4ac8a3d152603dc55280ff042501e619983b1024a2e94493802d012e01e404c80a113d2277c06d817513f1026617b89cb1422294c4f68ba901b60c4432a8c3b013101e609289cd1466295454389ef061e284c5d481c301b60be40b882130b9e1f9403c83c10f322a2204bc95313f6275450e81671522035c09387e5149a01e41e08799154500760168061024a00c4155801d04c6025c55d8a8313ae2afc0808a93018f0f1c55b409787622e94016804f012e0c4432d86b9013a05cc050c3110cb2249c0508098813b294c54283cd14fd025e2ca89ef061e05bc54781770fe5013e55e8a9114ba125c55a401d86660ec40168061024a2e9401882ab124e077c150801d157627f454189d7143e28f44078abf153a2b1c5498b7f009e0e1461180c7087900765d2892701360494016821300ca07c404b801d013226d44f289df13fe2ea407a873d0262308c32f86d508d10266032830d0446197c26884e10bde026410d862b0c5e1a84214889b0f6e0ca442e401d85ee00b413c821f1396284451889ed1752070c06c801c812f00b413c89cd150e27bc54a830f02de284c0b885ab012e2a3409a85050c2e0abc09b409b93f6287455e8a81034a2a42030c3db005a00c404d826315ce065c19d806100a60f5409d409b86760cb4016803106ae09e2018c20b006100e65198a5515222a540c48a8f1512070c2768575013500c6016826f04da098416581df024200e404e8031025d00e64fe89d712b200e2018c26d15ce03cc018812d89c6088a04ec02d03be0984136826f024200b415582d905720274016826f04da0f82018c03113a90276199826d15ce09bc0cb8261078a276c04e8ba9025a03bc1888c230caa197c32b86610bca173403382b506920ce44f88a1514ae2a7c3668a9881df284c52a89ef152a03bc547412184060cec1968ae7032e014c09040cf974a28cc52a8a470ce22a4454684670562033a0a1c0db02ea2aa209fc0a3152503ce4e68a33152203cc4f7400b974a29ec4fa8a1900162a2a09dc9f5143205c40ac412f83ce2a2a096c9fd0073287c55f810100722a4a090c5d914b227d451b8a19155a292c3368a9682272c5c4ff410d950206ac0a440ff8f422de425383c104b503d603287b7109e083c3a940e98af60a5a061ca93017f040450f83f1156d029e1878a1107f2294a04ecabb00622a4204cc0b501720272048c9a50baa08d425c408b80320172043c9650b6208d44c84085852a0aa203fc0b501a216fc0fe404b897215fc0a885bb0aa2012a02bc487021e0bac117805680cb2084032808511560214016807f104a17043d381b5102a021c1358415103d021e02a82e70012077c0ae812d175e02fc05280ab05a102161718055111501fe3b183b910450196032882680d7003c50740658ec6209441183b90f4e1d6434e86e100ca00b407f881e80cb01940aa806680cb1f4c41183b9081a019c02a80650782048440e406587722aa202ec00f00fd016e4b382a3076e09f44f282d513e1012e0328098807700ec2ba857b150900ee53f85771571004e4348c031135003e007833307ba01d401d805507ba003c01683df035a00f40098383046606fc02d822680770f7402a821900cd003e035800f0002)) (q (ReplayFast.packedGroup 6 0x76145803f14ca21545388a63003a10940748a6c803b0a2c01f8a6510aa29c4521848f003a15ac31c401d851600fc532885514c61714043843f0f4600fc5328a6314da0954074400f87b60172005c0010006002c2b5820b04060b8c0078ae7004a29c4521801d091e0cec31c8a648017080c105800b0492000c0118ba500ca005c521806b13d600445328077036d005e4b380171355008e001830707b60cec029821c803b27245378a71148627ac1498a69089a0392005c00b000607bc0e7820b00ca0f6c03a801b8762019c1e0801d02120d2415a4011974a00841998010801700b4170800303de073c00583dd08c2006a010c9c914de29c4534809914c9006e01682670406082c16c8117003600340ea834900ea01941d8810900ce0f0400ec8850ef208d4443401b939229c45398a65006629b2008c9c914ce095c532400b8406082c01682d90015003603282eb0095002e2e28ae70006061403282f1032e07bc016852906ce00c400584cb052a08bc042827f05be003400882c90315004601880650666017c03381d10022226c44f82350efd0046008801b0272010c50e401b93aa15144ec40118ea61ee438787b70f6a011c3ce400d94de29c45218a7313d6283c53280c50709002e03281ef180a14141fe83b10096272452189eb141e29ac5338a65038a01dc06e8044800b0924007400383d2001400180af00cd000e001824901820ab413e800f000a0d9c00680670b1a063410482b507620ccc1a4801107ae077c01085090596000c124801b02062e9457381650542080c16d814700ca002c10f8bf704be035431d801d0bee194405c8077175a03443bc400b8822061c0318ba515ce0594026800b00e603e400e4021939e28d454d817f150d00760e282f9003a158c02289b4803b27344f78ba9048d004600280030492003c033858d03be0634156827d001a040c1f58ae702ca092410182db028e1bc4191856301dd00361898066801704945d2803900da06744e68a911526002c52a8a33006a0884024861f06490016001824903be004401f8ba5001e020c156802104160074284827d02060254150820500ca00a42b585250a3e003410f8005021e076c244802309c60fa44e6838f1465008e4ea87451521001601f82ad04fa040c0078083000a28dc4e88aab1516008c5a840058726147c5d785250ad60f5c01f8103174a0254199800508f6166c06f819b091201441ba8b45071a013c31c8026809f28ec16a8a9a801b15ac12481bb0d2626e41f4871510e2170c0cf800c8053249c12487251146038c1b680290f460ee4040829b1121008600180110492003c0ef803f174a020c156827d0206082c00e817909aa025410280650282123c01085950053004c392819f114500861d88241005100765408061061d0046001824903be003c03c801b0022008200dc9bb1412287c50e89df1426008c186401180220ccc0018249001e01e4020801b03be0ab40df827d051e0a44081817d01120b1400e850907ae09341228153141228740d18a12803b000c230859500ca09241d8800f0b8a0fac00980b303e21bc4078837b057e02ec15b8473099a0d2410d81350c5e1a8404788848023006c0018249001e107c1eb817d00f2004200dc0030492003c0ef804f043e080c03c801d003600861c58244803b2b9c4dd8a09143e28744ef8a131416032c0d1401b8666000c124800f00f22e9402781df055a09f4081801d003600841f5401d849209f40df800f0082080c57382e90b8a0abc11b8331057a0adc26e81f5028e04ac03d801d022603f4313407b8f7601b428785c9152901e60018249001e00c619d8053062600c2027c00303be01ec1018ba50492003c573804f026609f403e856b0206051c095848f066618e403c407d8492003c57382e9055e040c0058b81028e19542e48afd1191013e1248323185e09643e5804f061a15ac32a82e9161a1b0a03dc0030492003c19d83db00a61772036c9b513ca18244f74061939628c401183108017002c509404f985e09644cc87ca8073274c51c8609151d00c655489f505da2862005c9ef151e0234523400383d200b401c827104ca000c018800b02ca063401f8ba5014e030c016827104ca013c03084e307da21fa030ca5914322aa41f88a8a807300b400582ab000600c40b281df00c22aec4eb8a3d155a2afc5418ab7009200e4549803f013e27f2030c02d0016000c01881df00c20454041818d005201ec11184e313a22abc0198aa880c300b40058031007e2bda001c00b00060cec199803103be00b413881990ae6018c0c682650222029409e4003805a0cec018800b02ca0aac03080031576275c55f8a93156e00e617e8579092213b4275865f02022ac432781908007077c018802d0016000c0304027939a28cc543804900f9000e1558333067608ac01c8027000615cc0cc8063040a0b3c0ad8682804f0ccc19d83b1031a108c13182f3042608940328b790f7a0ad402f88bd11721e243a5802680c30c3c54189cb150a29fc019c03302c615d421a8744809f025c54840398aee1f3200eca210aea286a005c1df005a00c4005803f174a0074027826504e200e403080c3150501860418097025a29ec50c814314b1013e01f892703be00b4014806115762a0c4eb8aad157e013c51e804900662afc5418ba5005a) (q (ReplayFast.packedGroup 5 0x6c4101820b03c60194178800913520cd408d80cd0095002e0018019000e06140018487042208f4114833d08fa0154014803903c6019402082f100120034011801d053a0bbc2508341066a0aec0878106801305ac5078a7114ca290c06b89ea800f07ac001c00f0012001c0018305029d000e0078009000e0154001801100de0784005801f015e052c167400f800e019402a80030686005c008400b80aa002c0138008800f01540018001000e002c0108055000629c4537844d0016298c000800700120cec002804714ca020c3838a6d062208142bd80d2801300040048055002a002c00181ef00ca073c01089a910ca02d40fb862f0bee003c04a824310e9003e0a7800f07150086007802080130d0c02a80150006019400b80550006002c00a81ef039e01941d8892714c600940eb802b012a0814004802d141e097407e81f8805b00f4018802f175e0ea2015c0550016005400181ef004a075c109833b037e001402380490082047c27d824500560f0402c402580aa000c005801503de00b41028005008e047c01f8035004900b602a80030016005453189eb067606fc00280470092047c034803302e21f940c08388802b00540164011802200b2003c0070059003e124800e802f092400b404d8492022a025c24900b50126124806a808f092402e404580ae00b2021c88b005900fe124821680730b0c0164037973e00b2015c249005500d61248352806709243b7403184920462017c24901cd00a65f9802c804f2bdc016402584920792011c22f00590076116802c8037099c0164015800200460058003000e0054008811503de06bc00d803f0156029404283fc802b000c0058007002207bc032833b02220054145801b15e6024426581d711ca0bcc0ff81bd04fd006e383827a802b019408580a5035e021404840118036004410281d90029006e008820503de0764032824904f6006c1fe853716f20f5c1c381450039006e0e7801a802307bc145801100ca024403381d701520aca008c28b17f206bc13d81ef03b2073c032824900220d1c1fe80bd045a0f5c00e8397015202b4118401d9396284409c810c8027004c53d4011812a249c1d88091017a004c008824b1395004e405896500fe16c2008c92700131d4c05a80d10be22d040fb87b8800f019400580031392298c5378a71001208144f5801314ca00840088037061a001c19984d1046a195405a8a6700ce19845f2812302aa249c03887ec802700bc5378a71089a0cb419d8a6714d208ec134400994e229bc4e4828b012a00fc532802110aa02641998a67003a002405783c30182004c1c6828d016a067c06881fd1131) (ReplayFast.packedGroup 3 0x200240018007000a0132004c00b000600640028007067a01540e9800900ca003401b800f012a072c4938341066a010c04380131506011401d8092801f001c00180050032015419e81d3001a008c177821306821074033400d800e000c002801900aa0cf4004809100c9002653288550011002e0018019000a001c0c9400994c629c453985770c7210d40d340058006006400580050011002e105820300060cf402a82530012001c114823d0422006c24381e30682002c00680ed058e0a640e4836100cd002e0b58a6513d628bc0518a688013000c00c800b0006001c19e847d00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19152 : (runProg 6 (evenMask 217) (s19152,get4 s19152 0) p19152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h82 h84 h86 h88 h100 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5164 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u87 87),Z6971,(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R Z2344 u110 110),Z3420⟩,⟨⟨Z218,(R (R (R (R Z5723 u32 32) u38 38) u96 96) u124 124),Z218,Z218⟩,⟨Z1349,(R (R Z7245 u18 18) u82 82),Z1349,Z1349⟩,(R (R Z2670 u20 20) u36 36),Z3697⟩,⟨⟨(R Z481 u42 42),Z6018,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2955 113),Z3886⟩,⟨⟨Z708,Z6488,Z708,Z708⟩,Z1969,Z3201,(R (R (R Z4858 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5460 u32 32) u87 87) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1236,(R (R Z7052 u18 18) u82 82),Z1236,Z1236⟩,Z2469,Z3506⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5751 u32 32) u96 96) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1394,(R (R Z7265 u18 18) u82 82),Z1394,Z1394⟩,(R u113 Z2738 113),Z3762⟩,⟨⟨(R u15 Z518 15),Z6132,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1786 u36 36),Z2998,(R (R Z4379 u32 32) u96 96)⟩,⟨⟨(R u79 Z747 79),Z6630,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2015,(R u127 Z3251 127),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z5540 u32 32) u96 96) u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1283,(R (R Z7189 u18 18) u82 82),Z1283,Z1283⟩,(R u113 Z2530 113),Z3579⟩,⟨⟨(R u79 Z341 79),(R Z5827 u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,Z7353,Z1494,Z1494⟩,(R u86 Z2789 86),Z3814⟩,⟨⟨(R Z590 u44 44),(R (R Z6200 u18 18) u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u108 (R u100 Z1861 100) 108),Z3080,(R (R (R Z4544 u32 32) u96 96) u120 120)⟩,⟨⟨Z811,(R Z6744 u110 110),Z811,Z811⟩,(R u100 Z2057 100),(R u63 Z3270 63),(R (R Z5024 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R (R Z7226 u18 18) u82 82),Z1315,Z1315⟩,(R Z2593 u82 82),Z3642⟩,⟨⟨(R u1 Z424 1),(R (R Z5887 u18 18) u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1543 86),(R Z7849 u110 110),(R u86 Z1543 86),(R u86 Z1543 86)⟩,Z2870,Z3860⟩,⟨⟨(R u79 Z659 79),(R (R Z6232 u18 18) u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1907,(R u127 Z3162 127),(R Z4767 u72 72)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6889,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R (R u106 Z2187 106) u110 110),Z3355,(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5184 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1111 86),(R (R Z7037 u18 18) u82 82),(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2352,Z3437⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5730 u32 32) u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R Z7249 u18 18) u82 82),Z1364,Z1364⟩,Z2700,Z3721⟩,⟨⟨(R Z485 u42 42),(R (R Z6036 u18 18) u82 82),(R Z485 u42 42),(R Z485 u42 42)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),Z2965,(R Z4018 u72 72)⟩,⟨⟨(R Z720 u110 110),Z6568,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1975 u110 110),Z3216,(R (R Z4875 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5480 u38 38) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1260,(R Z7154 u110 110),Z1260,Z1260⟩,(R Z2479 u44 44),Z3536⟩,⟨⟨(R u86 Z283 86),(R (R Z5792 u38 38) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1410,(R (R (R Z7274 u18 18) u82 82) u110 110),Z1410,Z1410⟩,Z2750,Z3773⟩,⟨⟨(R u15 Z531 15),(R (R Z6172 u18 18) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u100 Z1798 100),(R u106 Z3011 106),(R (R (R Z4517 u32 32) u38 38) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6660 u110 110),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2025,(R u127 Z3255 127),(R (R (R Z4964 u76 76) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5556 u38 38) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1288,(R (R Z7194 u18 18) u82 82),Z1288,Z1288⟩,(R u113 Z2538 113),Z3595⟩,⟨⟨Z360,(R (R Z5835 u120 120) u124 124),Z360,Z360⟩,⟨Z1499,(R Z7639 u110 110),Z1499,Z1499⟩,(R u86 Z2799 86),Z3823⟩,⟨⟨(R u15 Z621 15),(R (R Z6208 u18 18) u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1871,(R Z3096 u44 44),(R (R Z4552 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6752 u18 18) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2099,Z3318,(R Z5035 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5628 u112 112),Z152,Z152⟩,⟨Z1321,(R (R Z7231 u18 18) u82 82),Z1321,Z1321⟩,(R u49 Z2608 49),Z3651⟩,⟨⟨(R u65 Z440 65),(R Z5938 u110 110),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1549 u96 96),Z2912,Z3866⟩,⟨⟨Z677,(R Z6280 u110 110),Z677,Z677⟩,Z1919,(R u127 Z3166 127),(R (R Z4817 u38 38) u72 72)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z6904 u18 18) u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R Z2214 u44 44),Z3372,(R (R (R Z5142 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5192 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1122 86),(R (R Z7042 u18 18) u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R (R Z2373 u38 38) u42 42),Z3460⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5740 u32 32) u96 96) u107 107) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R (R Z7254 u18 18) u82 82),Z1371,Z1371⟩,(R u49 Z2712 49),Z3737⟩,⟨⟨Z502,Z6074,Z502,Z502⟩,(R (R Z1737 u38 38) u42 42),Z2980,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z728 15),(R Z6586 u110 110),(R u15 Z728 15),(R u15 Z728 15)⟩,Z1984,(R Z3226 u110 110),(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5510 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1267,(R (R Z7177 u18 18) u82 82),Z1267,Z1267⟩,(R u49 Z2514 49),Z3543⟩,⟨⟨(R Z295 u72 72),(R (R Z5808 u38 38) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1452,(R (R Z7281 u18 18) u82 82),Z1452,Z1452⟩,(R Z2774 u38 38),Z3795⟩,⟨⟨Z567,(R (R Z6184 u18 18) u82 82),Z567,Z567⟩,(R u100 Z1848 100),(R u63 Z3025 63),(R (R Z4522 u32 32) u96 96)⟩,⟨⟨Z758,(R Z6700 u110 110),Z758,Z758⟩,Z2030,(R u127 Z3260 127),(R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5581 u112 112) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,(R (R Z7215 u18 18) u82 82),Z1294,Z1294⟩,(R u49 Z2544 49),Z3613⟩,⟨⟨(R Z377 u24 24),(R (R Z5863 u112 112) u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1510,Z7712,Z1510,Z1510⟩,(R u63 Z2815 63),Z3831⟩,⟨⟨(R u15 Z634 15),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1893 u38 38),(R u63 Z3128 63),(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R Z940 u20 20),(R (R Z6757 u18 18) u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u106 Z2115 106),Z3324,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1330,(R (R Z7236 u18 18) u82 82),Z1330,Z1330⟩,(R u113 Z2632 113),Z3668⟩,⟨⟨(R u65 Z452 65),Z5970,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u49 Z2929 49),Z3875⟩,⟨⟨Z688,Z6412,Z688,Z688⟩,Z1951,Z3188,(R (R (R Z4827 u32 32) u72 72) u96 96)⟩,⟨⟨Z1023,(R (R Z6908 u18 18) u82 82),Z1023,Z1023⟩,Z2303,Z3392,(R (R (R Z5146 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5445 u38 38) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R (R Z7046 u18 18) u82 82),Z1148,Z1148⟩,(R u63 (R u15 Z2420 15) 63),Z3467⟩,⟨⟨Z258,(R (R (R (R Z5747 u32 32) u96 96) u112 112) u120 120),Z258,Z258⟩,⟨Z1389,(R (R (R Z7261 u18 18) u82 82) u110 110),Z1389,Z1389⟩,(R u113 Z2727 113),Z3758⟩,⟨⟨(R Z506 u76 76),(R (R Z6104 u18 18) u82 82),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u106 (R u100 Z1752 100) 106),(R Z2989 u42 42),(R (R (R Z4326 u32 32) u87 87) u96 96)⟩,⟨⟨(R u79 Z743 79),Z6608,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2002,(R u63 Z3247 63),(R (R (R Z4901 u72 72) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5536 u32 32) u96 96) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1274,(R (R (R Z7184 u18 18) u82 82) u110 110),Z1274,Z1274⟩,(R u49 Z2524 49),Z3561⟩,⟨⟨(R u15 Z314 15),(R (R Z5813 u38 38) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1471,(R (R (R Z7289 u18 18) u82 82) u110 110),Z1471,Z1471⟩,(R (R Z2778 u22 22) u38 38),Z3808⟩,⟨⟨Z579,(R (R Z6192 u18 18) u82 82),Z579,Z579⟩,(R u100 Z1854 100),(R u127 Z3057 127),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),(R Z6727 u110 110),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2050,(R u63 Z3265 63),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5602 u32 32) u96 96) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1301,(R (R Z7220 u18 18) u82 82),Z1301,Z1301⟩,(R u113 Z2568 113),Z3635⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1531 86),(R Z7819 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u127 Z2846 127),Z3847⟩,⟨⟨(R u79 Z648 79),(R (R Z6225 u18 18) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1900,(R u127 Z3151 127),(R Z4760 u72 72)⟩,⟨⟨(R u84 Z952 84),(R (R Z6763 u18 18) u82 82),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u106 Z2166 106) 108),Z3328,(R (R Z5104 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1339 u82 82),(R (R Z7240 u18 18) u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u113 Z2636 113),Z3686⟩,⟨⟨Z462,Z6000,Z462,Z462⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2943 113),Z3881⟩,⟨⟨Z694,Z6460,Z694,Z694⟩,Z1957,Z3196,(R (R (R Z4851 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z6913 u18 18) u82 82) u110 110),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2318,Z3399,(R Z5160 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5168 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6972,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R Z2345 u110 110),Z3432⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5724 u32 32) u38 38) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R (R Z7246 u18 18) u82 82),Z1350,Z1350⟩,(R (R Z2671 u20 20) u36 36),Z3701⟩,⟨⟨(R Z482 u42 42),Z6022,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2956 113),(R (R Z3931 u32 32) u96 96)⟩,⟨⟨Z709,Z6492,Z709,Z709⟩,(R Z1971 u110 110),Z3208,(R (R Z4868 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z7107,Z1254,Z1254⟩,(R Z2476 u44 44),Z3517⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5752 u32 32) u96 96) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1397,(R (R Z7269 u18 18) u82 82),Z1397,Z1397⟩,(R u113 Z2739 113),Z3763⟩,⟨⟨(R u15 Z519 15),Z6164,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1788 u36 36),(R u106 Z3001 106),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6632,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2016,(R u127 Z3252 127),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5541 u32 32) u96 96),Z88,Z88⟩,⟨Z1285,(R (R Z7190 u18 18) u82 82),Z1285,Z1285⟩,(R u113 Z2531 113),Z3589⟩,⟨⟨(R u79 Z344 79),(R Z5828 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,Z7363,Z1495,Z1495⟩,Z2796,Z3816⟩,⟨⟨Z618,(R (R Z6202 u18 18) u82 82),Z618,Z618⟩,(R u108 (R u100 Z1862 100) 108),Z3082,(R (R (R Z4546 u32 32) u96 96) u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6748 u18 18) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R (R Z2080 u72 72) u112 112) u120 120),(R u63 Z3272 63),(R (R (R Z5025 u38 38) u76 76) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5607 u32 32) u96 96),Z139,Z139⟩,⟨Z1317,(R (R Z7227 u18 18) u82 82),Z1317,Z1317⟩,(R u49 Z2595 49),Z3644⟩,⟨⟨(R u1 Z426 1),Z5906,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1544 86),(R Z7850 u110 110),(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2871,Z3861⟩,⟨⟨(R u79 Z660 79),Z6248,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1911,(R u127 Z3163 127),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6891,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,Z2203,Z3357,(R (R Z5127 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5187 u112 112) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z7038 u18 18) u82 82),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,Z2358,Z3439⟩,⟨⟨(R u65 Z233 65),(R (R Z5731 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R (R Z7250 u18 18) u82 82),Z1366,Z1366⟩,(R u49 Z2701 49),Z3722⟩,⟨⟨Z491,Z6042,Z491,Z491⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),Z2966,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R Z721 u110 110),Z6572,(R Z721 u110 110),(R Z721 u110 110)⟩,(R Z1976 u110 110),Z3221,(R (R Z4881 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5486 u87 87) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1262,(R (R Z7173 u18 18) u82 82),Z1262,Z1262⟩,(R u49 Z2510 49),Z3539⟩,⟨⟨(R u86 Z290 86),(R (R Z5802 u38 38) u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u84 Z1422 84),(R (R Z7275 u18 18) u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2753,Z3774⟩,⟨⟨(R u79 Z550 79),(R (R Z6174 u18 18) u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1817 u107 107),(R Z3013 u124 124),(R (R (R Z4518 u32 32) u38 38) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6668,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2027,(R u127 Z3256 127),(R (R (R Z4968 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5558 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1289,(R (R Z7195 u18 18) u82 82),Z1289,Z1289⟩,(R u113 Z2540 113),Z3596⟩,⟨⟨Z364,(R Z5836 u120 120),Z364,Z364⟩,⟨Z1500,Z7650,Z1500,Z1500⟩,(R Z2800 u120 120),Z3826⟩,⟨⟨(R u15 Z622 15),(R (R Z6210 u18 18) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1885,Z3124,(R Z4617 u38 38)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6753 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2104 u42 42),Z3319,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5654 u32 32) u38 38) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1324,(R (R Z7232 u18 18) u82 82),Z1324,Z1324⟩,(R u49 Z2609 49),Z3661⟩,⟨⟨(R u65 Z441 65),Z5960,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1553,(R u49 Z2920 49),Z3868⟩,⟨⟨Z679,Z6292,Z679,Z679⟩,Z1920,Z3177,(R Z4818 u72 72)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z6905 u18 18) u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,Z2295,Z3375,(R (R Z5143 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5420 u32 32) u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z7043 u18 18) u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,Z2401,Z3463⟩,⟨⟨Z244,(R (R (R Z5743 u32 32) u96 96) u112 112),Z244,Z244⟩,⟨Z1381,(R (R Z7255 u18 18) u82 82),Z1381,Z1381⟩,(R u49 Z2717 49),Z3741⟩,⟨⟨(R u106 Z503 106),Z6090,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u106 (R u100 Z1749 100) 106),Z2983,(R (R (R Z4079 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z6588 u110 110),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1989,(R Z3227 u110 110),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5521 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1268,(R (R Z7178 u18 18) u82 82),Z1268,Z1268⟩,(R u49 Z2515 49),Z3553⟩,⟨⟨Z300,(R (R Z5809 u38 38) u124 124),Z300,Z300⟩,⟨Z1464,(R (R Z7282 u18 18) u82 82),Z1464,Z1464⟩,(R Z2775 u22 22),Z3799⟩,⟨⟨Z568,(R (R Z6186 u18 18) u82 82),Z568,Z568⟩,(R u108 (R u100 Z1849 100) 108),(R u63 Z3030 63),(R (R (R Z4530 u32 32) u96 96) u107 107)⟩,⟨⟨(R u15 Z759 15),Z6713,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2038,(R u127 Z3261 127),(R (R (R Z5004 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5587 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1295,(R (R Z7216 u18 18) u82 82),Z1295,Z1295⟩,(R u49 Z2546 49),Z3620⟩,⟨⟨(R Z378 u24 24),(R (R Z5864 u112 112) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1519,(R Z7714 u110 110),Z1519,Z1519⟩,(R u63 Z2820 63),Z3832⟩,⟨⟨(R u79 Z645 79),(R (R Z6221 u18 18) u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1894 u38 38),(R u63 Z3136 63),(R (R (R (R Z4740 u32 32) u72 72) u76 76) u96 96)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z6760 u18 18) u82 82) u110 110),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2135 u107 107),Z3325,(R (R (R Z5091 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5661 u32 32) u96 96) u124 124),Z194,Z194⟩,⟨(R Z1335 u82 82),(R (R Z7237 u18 18) u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u113 Z2633 113),Z3680⟩,⟨⟨Z455,Z5980,Z455,Z455⟩,(R u127 (R u79 Z1595 79) 127),(R u49 Z2930 49),Z3878⟩,⟨⟨Z689,Z6420,Z689,Z689⟩,Z1953,Z3189,(R Z4837 u72 72)⟩,⟨⟨Z1037,(R (R Z6909 u18 18) u82 82),Z1037,Z1037⟩,Z2304,Z3394,(R (R Z5147 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5455 u32 32) u38 38) u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z7049 u18 18) u82 82) u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3498⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1390,(R (R Z7262 u18 18) u82 82),Z1390,Z1390⟩,(R u113 Z2731 113),Z3759⟩,⟨⟨Z512,Z6120,Z512,Z512⟩,(R u106 (R u100 Z1753 100) 106),(R Z2990 u42 42),(R (R (R Z4328 u32 32) u87 87) u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z6616 u110 110),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2003,(R u127 Z3248 127),(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5537 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1277,(R (R Z7185 u18 18) u82 82),Z1277,Z1277⟩,(R u113 Z2525 113),Z3569⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5814 u38 38) u120 120) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1479,(R (R Z7290 u18 18) u82 82),Z1479,Z1479⟩,(R (R Z2779 u22 22) u38 38),Z3810⟩,⟨⟨(R Z587 u44 44),(R (R Z6194 u18 18) u82 82),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u108 (R u100 Z1855 100) 108),(R u127 Z3062 127),(R (R (R Z4538 u32 32) u96 96) u112 112)⟩,⟨⟨(R u15 Z765 15),(R (R Z6731 u18 18) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R Z2051 u36 36) u38 38),(R u63 Z3266 63),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5603 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R (R (R Z7223 u18 18) u82 82) u110 110),Z1304,Z1304⟩,(R u113 Z2569 113),Z3637⟩,⟨⟨(R u1 Z414 1),(R (R Z5870 u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1534 86),(R Z7827 u110 110),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u127 Z2849 127),Z3848⟩,⟨⟨(R u79 Z656 79),(R (R Z6226 u18 18) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1901,(R u127 Z3152 127),(R Z4763 u72 72)⟩,⟨⟨(R u84 Z953 84),(R Z6835 u110 110),(R u84 Z953 84),(R u84 Z953 84)⟩,(R u108 (R u106 Z2176 106) 108),Z3351,(R Z5106 u38 38)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5720 u32 32) u38 38) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1340 u82 82),(R (R Z7241 u18 18) u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2645,Z3688⟩,⟨⟨Z465,Z6002,Z465,Z465⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2947 113),Z3882⟩,⟨⟨Z695,Z6464,Z695,Z695⟩,Z1960,Z3197,(R (R (R (R Z4855 u32 32) u72 72) u96 96) u112 112)⟩,⟨⟨(R u86 Z1057 86),(R (R Z6914 u18 18) u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2319,Z3412,(R (R Z5161 u38 38) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5169 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6985,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,Z2347,Z3434⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z7247 u18 18) u82 82),Z1355,Z1355⟩,(R u100 (R u84 Z2683 84) 100),Z3716⟩,⟨⟨(R Z483 u42 42),Z6028,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2958 113),(R (R (R Z4006 u32 32) u72 72) u96 96)⟩,⟨⟨Z714,Z6548,Z714,Z714⟩,(R Z1972 u110 110),Z3210,(R (R (R Z4872 u38 38) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5462 u32 32) u87 87) u96 96) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1256,Z7121,Z1256,Z1256⟩,(R Z2477 u44 44),Z3521⟩,⟨⟨(R u86 Z281 86),(R (R Z5790 u38 38) u107 107),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1398,(R (R Z7270 u18 18) u82 82),Z1398,Z1398⟩,(R u113 Z2743 113),Z3764⟩,⟨⟨(R u15 Z524 15),Z6168,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1789 u36 36),(R u106 Z3008 106),(R (R Z4470 u32 32) u96 96)⟩,⟨⟨(R u79 Z749 79),(R Z6638 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2022,(R u127 Z3253 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5554 u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1286,(R (R Z7191 u18 18) u82 82),Z1286,Z1286⟩,(R u113 Z2534 113),Z3591⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5833 u112 112) u124 124),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1496,(R Z7366 u110 110),Z1496,Z1496⟩,(R u86 Z2797 86),Z3817⟩,⟨⟨(R u15 Z619 15),(R (R Z6204 u18 18) u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u108 (R u100 Z1864 100) 108),Z3086,(R (R (R Z4548 u32 32) u96 96) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6749 u18 18) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2083,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5620 u38 38),Z141,Z141⟩,⟨Z1318,(R (R Z7228 u18 18) u82 82),Z1318,Z1318⟩,(R u49 Z2597 49),Z3645⟩,⟨⟨(R u65 Z434 65),Z5922,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1545,Z7852,Z1545,Z1545⟩,(R Z2883 u24 24),Z3863⟩,⟨⟨Z671,Z6264,Z671,Z671⟩,Z1913,(R u127 Z3164 127),(R (R (R Z4811 u72 72) u87 87) u124 124)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6901 u18 18) u82 82),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2204,Z3359,(R (R (R Z5139 u32 32) u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5189 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z7040 u18 18) u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,Z2364,Z3456⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5738 u32 32) u96 96) u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R (R Z7251 u18 18) u82 82),Z1369,Z1369⟩,(R u49 Z2706 49),Z3733⟩,⟨⟨(R u106 Z492 106),Z6056,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1735 u36 36) u38 38),Z2972,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z722 u110 110),Z6578,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1977,(R Z3224 u110 110),(R Z4882 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5504 u87 87) u112 112) u124 124),Z35,Z35⟩,⟨Z1264,(R (R Z7175 u18 18) u82 82),Z1264,Z1264⟩,(R u49 Z2511 49),Z3540⟩,⟨⟨(R u86 Z292 86),(R (R (R Z5803 u38 38) u107 107) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z7276 u18 18) u82 82),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2755,Z3793⟩,⟨⟨(R u79 Z555 79),(R (R Z6176 u18 18) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u108 (R u100 Z1846 100) 108),(R u63 Z3019 63),(R (R (R Z4519 u32 32) u38 38) u96 96)⟩,⟨⟨(R u79 Z754 79),Z6670,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2028,(R u127 Z3257 127),(R (R (R Z4980 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5562 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1291,(R (R Z7199 u18 18) u82 82),Z1291,Z1291⟩,(R u49 Z2542 49),Z3603⟩,⟨⟨Z366,(R (R Z5859 u107 107) u112 112),Z366,Z366⟩,⟨Z1506,(R Z7669 u110 110),Z1506,Z1506⟩,Z2806,Z3829⟩,⟨⟨(R u15 Z630 15),(R (R Z6212 u18 18) u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1886,(R u63 Z3125 63),(R Z4634 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6754 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2107 u42 42),Z3320,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5655 u32 32) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1326,(R (R (R Z7234 u18 18) u82 82) u110 110),Z1326,Z1326⟩,(R u49 Z2610 49),Z3663⟩,⟨⟨(R u65 Z446 65),(R (R Z5962 u18 18) u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u49 Z2921 49),Z3873⟩,⟨⟨Z682,Z6328,Z682,Z682⟩,Z1922,Z3182,(R (R Z4822 u72 72) u112 112)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6906 u18 18) u82 82),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2300,Z3378,(R (R (R Z5144 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z7044 u18 18) u82 82),Z1141,Z1141⟩,(R u63 (R u15 Z2411 15) 63),Z3464⟩,⟨⟨Z247,(R (R (R Z5744 u32 32) u96 96) u120 120),Z247,Z247⟩,⟨Z1382,(R (R Z7256 u18 18) u82 82),Z1382,Z1382⟩,(R u49 Z2719 49),Z3746⟩,⟨⟨(R u106 Z504 106),Z6094,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u100 Z1750 100),(R Z2986 u42 42),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R u15 Z741 15),Z6600,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1990,(R Z3228 u110 110),(R (R (R Z4899 u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5533 u32 32) u38 38) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1271,(R (R Z7179 u18 18) u82 82),Z1271,Z1271⟩,(R u49 Z2518 49),Z3557⟩,⟨⟨(R u15 Z308 15),(R Z5810 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1465,(R (R (R Z7287 u18 18) u82 82) u110 110),Z1465,Z1465⟩,(R (R Z2776 u22 22) u38 38),Z3800⟩,⟨⟨Z576,(R (R Z6188 u18 18) u82 82),Z576,Z576⟩,(R u108 (R u100 Z1852 100) 108),(R u63 Z3031 63),(R (R (R Z4532 u32 32) u96 96) u107 107)⟩,⟨⟨(R u15 Z760 15),(R (R Z6714 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2039,(R u127 Z3263 127),(R (R (R Z5007 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5599 u32 32) u38 38) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1298,(R (R Z7217 u18 18) u82 82),Z1298,Z1298⟩,(R u49 Z2547 49),Z3632⟩,⟨⟨Z406,(R Z5867 u120 120),Z406,Z406⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z7727 u110 110),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,(R u63 Z2826 63),Z3842⟩,⟨⟨(R u79 Z646 79),(R (R Z6222 u18 18) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1896 u38 38),(R u63 Z3137 63),(R Z4754 u72 72)⟩,⟨⟨Z943,(R (R Z6761 u18 18) u82 82),Z943,Z943⟩,(R u108 (R u106 Z2164 106) 108),Z3326,(R (R Z5093 u38 38) u87 87)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5662 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1336 u82 82),(R (R Z7238 u18 18) u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u113 Z2634 113),Z3683⟩,⟨⟨Z459,Z5992,Z459,Z459⟩,(R u127 (R u79 Z1598 79) 127),(R u49 Z2932 49),Z3879⟩,⟨⟨Z690,Z6448,Z690,Z690⟩,Z1954,Z3194,(R (R (R Z4838 u32 32) u72 72) u96 96)⟩,⟨⟨Z1038,(R (R Z6910 u18 18) u82 82),Z1038,Z1038⟩,Z2313,Z3395,(R Z5157 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R (R Z7050 u18 18) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3501⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5749 u32 32) u96 96) u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1392,(R (R Z7263 u18 18) u82 82),Z1392,Z1392⟩,(R u113 Z2732 113),Z3760⟩,⟨⟨(R u15 Z513 15),Z6124,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1765,(R Z2991 u42 42),(R (R Z4377 u32 32) u96 96)⟩,⟨⟨(R u79 Z745 79),Z6622,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2007,(R u127 Z3249 127),(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5538 u32 32) u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1280,(R (R Z7186 u18 18) u82 82),Z1280,Z1280⟩,(R u113 Z2526 113),Z3575⟩,⟨⟨(R u15 Z318 15),(R (R Z5815 u38 38) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1480,(R (R Z7291 u18 18) u82 82),Z1480,Z1480⟩,Z2787,Z3811⟩,⟨⟨(R Z588 u44 44),(R (R Z6196 u18 18) u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u108 (R u100 Z1858 100) 108),(R (R Z3068 u107 107) u124 124),(R (R (R Z4540 u32 32) u96 96) u112 112)⟩,⟨⟨(R u15 Z767 15),Z6736,(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2053 u36 36) u38 38),(R u63 Z3267 63),(R (R (R Z5011 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z7224 u18 18) u82 82),Z1307,Z1307⟩,(R u113 Z2572 113),Z3639⟩,⟨⟨(R u1 Z415 1),(R (R Z5871 u112 112) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1535 86),(R Z7829 u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2855 u87 87) u120 120),Z3854⟩,⟨⟨(R u79 Z657 79),(R (R Z6228 u18 18) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1905,(R u127 Z3153 127),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R Z969 u87 87),(R Z6865 u110 110),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u108 (R u106 Z2177 106) 108),Z3352,(R Z5111 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,(R (R Z7242 u18 18) u82 82),Z1341,Z1341⟩,Z2647,Z3690⟩,⟨⟨Z471,Z6008,Z471,Z471⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2952 113),Z3884⟩,⟨⟨Z702,Z6468,Z702,Z702⟩,Z1962,Z3198,(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120)⟩,⟨⟨(R u86 Z1058 86),(R (R Z6915 u18 18) u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R Z2342 u110 110),Z3417,(R (R Z5162 u38 38) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5182 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z6997 u110 110),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,Z2351,Z3436⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z7248 u18 18) u82 82),Z1356,Z1356⟩,(R u100 (R u84 Z2689 84) 100),Z3719⟩,⟨⟨(R Z484 u42 42),(R (R Z6034 u18 18) u82 82),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1712,Z2961,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z719 u110 110),(R Z6556 u110 110),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1973,Z3214,(R (R (R Z4874 u38 38) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5463 u32 32) u87 87) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1259,(R Z7133 u110 110),Z1259,Z1259⟩,Z2478,Z3524⟩,⟨⟨Z282,(R Z5791 u38 38),Z282,Z282⟩,⟨Z1404,(R (R Z7272 u18 18) u82 82),Z1404,Z1404⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R u15 Z525 15),(R (R Z6170 u18 18) u82 82),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u100 Z1797 100),(R u106 Z3010 106),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u79 Z750 79),(R Z6640 u110 110),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2024,(R u127 Z3254 127),(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5555 u38 38) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1287,(R (R Z7192 u18 18) u82 82),Z1287,Z1287⟩,(R u113 Z2537 113),Z3593⟩,⟨⟨Z354,(R Z5834 u112 112),Z354,Z354⟩,⟨Z1497,Z7368,Z1497,Z1497⟩,(R u86 Z2798 86),Z3820⟩,⟨⟨(R u15 Z620 15),(R (R Z6206 u18 18) u82 82),(R u15 Z620 15),(R u15 Z620 15)⟩,(R u100 Z1867 100),(R Z3094 u44 44),(R (R Z4550 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6751 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2096,Z3317,(R (R Z5033 u76 76) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z5623 u38 38) u124 124),Z146,Z146⟩,⟨Z1320,(R (R Z7229 u18 18) u82 82),Z1320,Z1320⟩,(R u49 Z2598 49),Z3649⟩,⟨⟨(R u65 Z437 65),Z5930,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u86 Z1546 86),(R Z2884 u24 24),Z3864⟩,⟨⟨Z676,Z6272,Z676,Z676⟩,Z1918,(R u127 Z3165 127),(R (R (R Z4815 u32 32) u72 72) u96 96)⟩,⟨⟨(R u84 Z1005 84),(R (R Z6902 u18 18) u82 82),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z2212 u44 44),Z3366,(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5191 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z7041 u18 18) u82 82),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R (R Z2370 u38 38) u42 42),Z3458⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,(R (R (R Z7253 u18 18) u82 82) u110 110),Z1370,Z1370⟩,(R u49 Z2707 49),Z3735⟩,⟨⟨(R u106 Z495 106),Z6070,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1736 u36 36) u42 42),Z2978,(R (R (R Z4077 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z723 u110 110),Z6580,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1978,Z3225,(R (R Z4893 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5506 u87 87) u120 120) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1265,(R (R Z7176 u18 18) u82 82),Z1265,Z1265⟩,(R u49 Z2512 49),Z3542⟩,⟨⟨(R u86 Z293 86),(R (R Z5807 u38 38) u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1447,(R (R Z7277 u18 18) u82 82),Z1447,Z1447⟩,Z2764,Z3794⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z6182 u18 18) u82 82),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R u100 Z1847 100),(R u63 Z3024 63),(R (R (R Z4520 u32 32) u38 38) u96 96)⟩,⟨⟨(R u79 Z757 79),Z6672,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2029,(R u127 Z3258 127),(R (R (R Z4991 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5563 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1292,(R (R Z7201 u18 18) u82 82),Z1292,Z1292⟩,(R u49 Z2543 49),Z3604⟩,⟨⟨Z368,(R (R Z5861 u107 107) u120 120),Z368,Z368⟩,⟨Z1507,Z7705,Z1507,Z1507⟩,(R u63 Z2814 63),Z3830⟩,⟨⟨(R u15 Z632 15),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u15 Z632 15),(R u15 Z632 15)⟩,(R Z1892 u38 38),(R u63 Z3127 63),(R Z4638 u120 120)⟩,⟨⟨Z917,(R (R Z6755 u18 18) u82 82),Z917,Z917⟩,(R Z2108 u42 42),Z3321,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1327,(R (R Z7235 u18 18) u82 82),Z1327,Z1327⟩,(R u113 Z2622 113),Z3665⟩,⟨⟨(R u65 Z449 65),(R (R Z5964 u18 18) u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u49 Z2927 49),Z3874⟩,⟨⟨Z686,Z6404,Z686,Z686⟩,Z1923,Z3185,(R (R Z4823 u72 72) u120 120)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z6907 u18 18) u82 82),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,Z2302,Z3380,(R (R (R Z5145 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R (R Z7045 u18 18) u82 82),Z1142,Z1142⟩,(R u63 (R u15 Z2417 15) 63),Z3465⟩,⟨⟨Z249,(R (R Z5746 u32 32) u96 96),Z249,Z249⟩,⟨Z1388,(R (R Z7258 u18 18) u82 82),Z1388,Z1388⟩,Z2724,Z3756⟩,⟨⟨(R u106 Z505 106),(R (R Z6102 u18 18) u82 82),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u100 Z1751 100),(R Z2988 u42 42),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R u79 Z742 79),Z6604,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2001,(R Z3229 u110 110),(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5534 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1273,(R (R Z7181 u18 18) u82 82),Z1273,Z1273⟩,(R u49 Z2520 49),Z3560⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1470,(R (R (R Z7288 u18 18) u82 82) u110 110),Z1470,Z1470⟩,(R (R Z2777 u22 22) u38 38),Z3803⟩,⟨⟨Z577,(R (R Z6190 u18 18) u82 82),Z577,Z577⟩,(R u108 (R u100 Z1853 100) 108),(R u63 Z3037 63),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R u15 Z762 15),Z6720,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2040,Z3264,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5600 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1300,(R (R Z7218 u18 18) u82 82),Z1300,Z1300⟩,(R u49 Z2549 49),Z3633⟩,⟨⟨(R u1 Z408 1),(R Z5868 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1525 u22 22),Z7733,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2829,Z3845⟩,⟨⟨(R u79 Z647 79),(R (R Z6224 u18 18) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1899,(R u63 Z3138 63),(R (R (R Z4757 u32 32) u72 72) u96 96)⟩,⟨⟨(R u84 Z951 84),(R (R Z6762 u18 18) u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u108 (R u106 Z2165 106) 108),Z3327,(R Z5094 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5717 u32 32) u38 38) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1338 u82 82),(R (R Z7239 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2635 113),Z3684⟩,⟨⟨Z460,Z5998,Z460,Z460⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2940 113),Z3880⟩,⟨⟨Z691,Z6456,Z691,Z691⟩,Z1956,Z3195,(R (R (R (R Z4850 u32 32) u38 38) u72 72) u96 96)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6911 u18 18) u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2314,Z3397,(R (R Z5159 u38 38) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5458 u32 32) u87 87) u96 96) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,(R (R Z7051 u18 18) u82 82),Z1235,Z1235⟩,(R u127 (R u79 Z2447 79) 127),Z3505⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R (R Z5750 u32 32) u96 96) u120 120) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,(R (R Z7264 u18 18) u82 82),Z1393,Z1393⟩,(R u113 Z2733 113),Z3761⟩,⟨⟨(R u15 Z517 15),Z6128,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1783,(R u106 Z2997 106),(R (R Z4378 u32 32) u96 96)⟩,⟨⟨(R u79 Z746 79),Z6628,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2013,(R u127 Z3250 127),(R (R Z4912 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5539 u32 32) u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1282,(R (R Z7187 u18 18) u82 82),Z1282,Z1282⟩,(R u113 Z2527 113),Z3578⟩,⟨⟨(R u15 Z320 15),(R (R Z5824 u107 107) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1491,(R (R Z7292 u18 18) u82 82),Z1491,Z1491⟩,(R u86 Z2788 86),Z3813⟩,⟨⟨(R Z589 u44 44),(R (R Z6198 u18 18) u82 82),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u108 (R u100 Z1859 100) 108),Z3073,(R (R (R Z4542 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z6737,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,(R (R Z2056 u36 36) u38 38),(R u63 Z3269 63),(R (R Z5021 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1310 u18 18),(R (R Z7225 u18 18) u82 82),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u113 Z2573 113),Z3641⟩,⟨⟨(R u1 Z421 1),(R (R Z5886 u18 18) u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1536,Z7832,Z1536,Z1536⟩,Z2860,Z3858⟩,⟨⟨(R u79 Z658 79),(R (R Z6230 u18 18) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1906,(R u127 Z3154 127),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z6884 u18 18) u82 82),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u108 (R u106 Z2178 106) 108),Z3353,(R Z5112 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R (R (R Z7244 u18 18) u82 82) u110 110),Z1343,Z1343⟩,Z2652,Z3691⟩,⟨⟨Z476,(R Z6016 u110 110),Z476,Z476⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2953 113),Z3885⟩,⟨⟨Z703,Z6472,Z703,Z703⟩,Z1963,Z3200,(R (R (R (R Z4857 u32 32) u72 72) u96 96) u124 124)⟩,⟨⟨(R u86 Z1059 86),(R (R Z6916 u18 18) u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R Z2343 u110 110),Z3418,(R (R Z5163 u38 38) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19152 ok19152)
