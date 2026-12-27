import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s29249 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 1080981571400237142) (lf 1564833) (lf 1564833)) (node (lf 15503909063) (lf 9150512907644345892928) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 747672309497905160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80396297311661228071944203) (lf 3539291) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 303113) (lf 9150449830861283524624) (lf 303113) (lf 303113)) (node (lf 12470512453668770955282) (lf 9298239996915272777818) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 801731996492808228) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 981891930814890000) (lf 1204243) (lf 1204243)) (node (lf 12685090995) (lf 1117009266021957656) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 122608163455012) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 1062960569982205988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 878307492667850806) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 7896071250339426730030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 122608163520572) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 101160975892536) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 2214797329) (lf 1117024662070427760) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 9298167925027583557696) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 74772159954952) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720907) (lf 3195245) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772115115) (lf 9150548910053085855760) (lf 15772115115) (lf 15772115115)) (node (lf 134705007206611) (lf 1004403881100640264) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407238955417700) (lf 828760191729549348) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1243008891927830546) (lf 116558433640472) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 123709890928797) (lf 14965997604) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 1099008059235991588) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1080971125435793466) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 8855419035764380090414) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 129749620613188) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 891816085010546748) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 81373256810629) (lf 3293509) (lf 81373256810629) (lf 81373256810629)) (node (lf 8265006124671490523280) (lf 6420169578360718196752) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14765605004) (lf 9150566958536455831630) (lf 14765605004) (lf 14765605004)) (node (lf 16175194343) (lf 828739302619283468) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 7449468971) (lf 7895990173451506008088) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 1004403881369075724) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513108) (lf 990893079265738788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 837759151358033948) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 122606687125542) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 909818389160558630) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 1080969471201927232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557171361) (lf 1117009268035223606) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 122609640030288) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 945864778902454340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 9150368766067990708240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 1080987070099226720) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 1044916484390027284) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 532497) (lf 7600923333064909127704) (lf 532497) (lf 532497)) (node (lf 1549291054346977304) (lf 122605479264276) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2039929) (lf 5369266212) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 864786790463569966) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 8855419025868775440412) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 1004413779524010034) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 7748461271151486107698) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 119860995842138) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178127595151426) (lf 963886880972783674) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449976939) (lf 6789032397843495747592) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 1062977062656868420) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 155659) (lf 155659)) (node (lf 1826971) (lf 1008926174237950042) (lf 1826971) (lf 1826971)) (node (lf 15637995657) (lf 1008922877649223744) (lf 15637995657) (lf 15637995657)) (node (lf 1639371844329750628) (lf 8560036922513145774088) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 466953) (lf 8043708236831480463376) (lf 466953) (lf 466953)) (node (lf 133605361361107) (lf 12818571300) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 909818389160312868) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 5570453523) (lf 5570453523)) (node (lf 16443220147) (lf 8855401009271242670104) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057693) (lf 108864469516324) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410180968632) (lf 127550328799268) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6789122479188201341064) (lf 1080971125167358006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 9298023799943902789678) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 111057050353732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 1098979471933341752) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 6420151563962208682000) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 963886882314960974) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 666609716033650700) (lf 1941733) (lf 1941733))) (node (node (lf 10537246859) (lf 3285391) (lf 10537246859) (lf 10537246859)) (node (lf 12684976269) (lf 9150666003643397701648) (lf 12684976269) (lf 12684976269)) (node (lf 134155184283858) (lf 909801897895477256) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114419) (lf 945853783786012708) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321931657363) (lf 981891931351760920) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 8855220867485170778140) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 127556167467044) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 828753595465138214) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 927847081589604387) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9150666020136072118318) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 990895278289092668) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 954848892573417488) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 891789696731480076) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 122604942393356) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 103358656905252) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 116561320050716) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 7896134290838605381660) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095537232) (lf 1004418176765280294) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104664395965) (lf 8560199068592405823526) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736230924) (lf 1135014321366990912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151800) (lf 9150593966940080570422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 122609640079442) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 945866977925742660) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907719) (lf 3277139) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 8264961079325340647440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1135039061720793200) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 765693305882492948) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5435957261) (lf 878287698908119056) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1062930883168428052) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528305946681) (lf 129749620391972) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759285257) (lf 116561320198190) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 1062972119552196658) (lf 876579) (lf 876579)) (node (lf 2105567) (lf 945853783786160178) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 123159530176579) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259480481796) (lf 9150548933142830039098) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 666607516205088776) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 120952453791824) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 15570878600) (lf 8043744292016778559552) (lf 15570878600) (lf 15570878600)) (node (lf 139104396091627) (lf 828737102790721544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 963886878154211344) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 666607518017028104) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1044926379994693668) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 783715955561054232) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 8855419023669752184856) (lf 16443187349) (lf 16443187349)) (node (lf 139103322218715) (lf 122609103093796) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 1098993765584617508) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278472) (lf 864793393975787578) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472891) (lf 981901278676992046) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 115454224400447) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 990893079265935416) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 7600743184681767469072) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 1117009269645836366) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 891789696731217932) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537279629) (lf 3195253) (lf 10537279629) (lf 10537279629)) (node (lf 12617859212) (lf 954848893110288408) (lf 12617859212) (lf 12617859212)) (node (lf 134155184283796) (lf 990866691188293640) (lf 134155184283796) (lf 134155184283796)) (node (lf 139104933028053) (lf 1098976173398310948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 1008913529116033048) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7084387479601361141788) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 129749620613156) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 846767993974652966) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 116561118781504) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 954868686333149238) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 1044943972181205062) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 7453376421863937851452) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 1315106069256880132) (lf 6715398548333900709904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028331806791) (lf 1008923978503028822) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 747678904554389524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 8855256894083166552088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 122605478903828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 945859281344233508) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 1080971123422527516) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 981901277469032476) (lf 8120639513) (lf 8120639513)) (node (lf 140752589668572) (lf 1004400584847409194) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513899808129212) (lf 1044926379995103270) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 963883583041880142) (lf 121508719730843) (lf 121508719730843)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1098993770618060882) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 127550328799300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268844169) (lf 3227993) (lf 10268844169) (lf 10268844169)) (node (lf 7046750245) (lf 8855274904083629555728) (lf 7046750245) (lf 7046750245)) (node (lf 1513271053890756686) (lf 9150566962934502342742) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 846758098370002964) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 954876380901392408) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 105014769303588) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 945864778902454308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 1008913530592428078) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 8855256906177794457646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 990889780731052082) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 131955623329859) (lf 778273) (lf 778273)) (node (lf 56630151012359) (lf 9298167921729048674362) (lf 56630151012359) (lf 56630151012359)) (node (lf 16846266603) (lf 846751500763168776) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 1044950569250914386) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 1117015860944044099) (lf 2214830105) (lf 2214830105)) (node (lf 50033081278475) (lf 9298122889031309770816) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 846751501300236296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206973497100812292) (lf 3309923) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550791339) (lf 1135023663994601488) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 122604673597448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867109) (lf 909820588183601188) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520901268) (lf 9298167903037351002136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16980353243) (lf 115461539381284) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 134148203937828) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 116561320296506) (lf 6107144219) (lf 6107144219)) (node (lf 1581245) (lf 1135023666007867438) (lf 1581245) (lf 1581245)) (node (lf 7315693605) (lf 120952655151172) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 1044936275599753272) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 15100813465) (lf 8264825971336519286800) (lf 15100813465) (lf 15100813465)) (node (lf 14832722061) (lf 9150548944137946316878) (lf 14832722061) (lf 14832722061)) (node (lf 7449927759) (lf 1044912086343516172) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 129754989936780) (lf 9150287705672744402968) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106587159) (lf 105012755988492) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114389) (lf 909828284765110308) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876933) (lf 1116999920173121560) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 134155384815652) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 8117414160427787976742) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 9150512902146787754038) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 1004418179181199434) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 945859281344397372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 6912663591) (lf 954858788178214928) (lf 6912663591) (lf 6912663591)) (node (lf 100949364644899552838074382) (lf 1008926177526284378) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 891794094777729044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 925743) (lf 7896044216647034552344) (lf 925743) (lf 925743)) (node (lf 53332287348761) (lf 1004406080929234964) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 1062952873400696868) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 819750800632234030) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 1135023664799907868) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668512) (lf 1099000916034355242) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007735) (lf 8560280135584721895466) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 1080977173353726030) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 9150449853951027707962) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 129757338239064) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 1098993765584617540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 3825524745) (lf 7896071233846752313360) (lf 3825524745) (lf 3825524745)) (node (lf 1513271053890756624) (lf 9150666042126304673878) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679219) (lf 945837291111743508) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724123619464) (lf 927831143100301328) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 9150512885654113337368) (lf 16308920467) (lf 16308920467)) (node (lf 8191345281055680184474) (lf 101159298072612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 111056043720740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107194376) (lf 1116999921649516590) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 8855274920576303972398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 122607895248952) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 7748479288848530505784) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 981902377450422358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 7896134310629814681664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 990866690986508296) (lf 16040943787) (lf 16040943787)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 1117010366271782998) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 9298086860234290741312) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 747672310303211528) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3277149) (lf 9597722763) (lf 9597722763)) (node (lf 860197) (lf 9298023783451228373008) (lf 860197) (lf 860197)) (node (lf 120410953392339) (lf 9150666047623862812768) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 828753594659684388) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 1008895936393117712) (lf 3422724115) (lf 3422724115)) (node (lf 12416606357) (lf 1135023664531472408) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 12818350116) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 115454224498724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349909) (lf 927848737836482614) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 891816085010505788) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 990893079265837112) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 4362346521) (lf 1135039060579942512) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 990866690986770440) (lf 1974509) (lf 1974509))) (node (node (lf 9731940491) (lf 3244397) (lf 9731940491) (lf 9731940491)) (node (lf 15771984011) (lf 8855419019271705673744) (lf 15771984011) (lf 15771984011)) (node (lf 121510330785941) (lf 846751503112175624) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407239156768868) (lf 97861098684452) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1243006692703223812) (lf 116561320017944) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 7084333436405832597532) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 120959097602084) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 6936741474914936373286) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1116999922454822970) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 8855446057362144362542) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 129757338239044) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 103359462277180) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 6862891436130552741904) (lf 303139) (lf 303139)) (node (lf 15839346828) (lf 8855446074954330406990) (lf 15839346828) (lf 15839346828)) (node (lf 16175194319) (lf 828739303156154380) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 7449468967) (lf 8264925054926368129048) (lf 7449468967) (lf 7449468967)) (node (lf 103366625961301253300994070) (lf 846753702135431180) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 1044936275599491108) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 1004411579695415334) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 91264834371622) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 1080971125838446656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 141300197728417) (lf 8265105215404137693238) (lf 141300197728417) (lf 141300197728417)) (node (lf 16577781927) (lf 14965997648) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 108857557303364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 9297942718657935556624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 1117015867118256224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 1062930883167944724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973577) (lf 3539327) (lf 1140973577) (lf 1140973577)) (node (lf 925761) (lf 954868684319883288) (lf 925761) (lf 925761)) (node (lf 1549304248486510616) (lf 1004418175557320724) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66528440393817) (lf 115454224400420) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8855446047466539712540) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 122607492530226) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 9002839868166017318962) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 119860996104282) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178125514752004) (lf 1080980471284629562) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742795) (lf 630578719186059272) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 1099008059235991620) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 1900742) (lf 1080980471687282752) (lf 1900742) (lf 1900742)) (node (lf 1639378441600868458) (lf 8560054936911655288840) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 860217) (lf 8265069165716397735952) (lf 860217) (lf 860217)) (node (lf 120410819158163) (lf 105015709261880) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 91264834125860) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 1116999919636250640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443138197) (lf 9150548914451132366872) (lf 16443138197) (lf 16443138197)) (node (lf 1567320846489067610) (lf 122608834625572) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056315) (lf 129749620490276) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 1116999922186387510) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 954876382377787438) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 122609103093828) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 8117459206319666413624) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 6715299469142098378768) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 981901280824475726) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 8559955859918876213260) (lf 2072813) (lf 2072813))) (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 15906349227) (lf 9298239956233342550032) (lf 15906349227) (lf 15906349227)) (node (lf 120960574963860) (lf 945830694914506760) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549875) (lf 97862440861732) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876947) (lf 1008889885857439768) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 9297942725255005323292) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832803997) (lf 127550328922148) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084797) (lf 828753596270444582) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698111115) (lf 927847087293972544) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 9298239972726016966702) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 122608834707526) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 1044938474622844988) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 9298239990318203011150) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 76971183210508) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 954863186761662488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 1004418175020449804) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 891816085010481188) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 8265069172313467502620) (lf 4362543129) (lf 4362543129)) (node (lf 106390194929471084095537184) (lf 122606687289382) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 91265371340838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 116562058305614) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 9150666024534118629430) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032807) (lf 1062964968028889170) (lf 8121032807) (lf 8121032807)) (node (lf 3457297) (lf 111056580591684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10268778631) (lf 3359063) (lf 10268778631) (lf 10268778631)) (node (lf 319525) (lf 8855256889685120040976) (lf 319525) (lf 319525)) (node (lf 53331750412305) (lf 1135043459767304312) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 8560054943508725055508) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 783715955024183312) (lf 5435957257) (lf 5435957257)) (node (lf 11289920813158002606098) (lf 8855301930079440338968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 134148203773988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 963877534318641198) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 97862441009202) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 123159530987616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 747672307484622856) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 1044956066809086032) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 1826959) (lf 1080987066810892384) (lf 1826959) (lf 1826959)) (node (lf 1900680) (lf 8265105220901695832128) (lf 1900680) (lf 1900680)) (node (lf 16175177963) (lf 828737103596027912) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 1008922874427998224) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 1004384089891045384) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 1062940778772611108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 878297595049787416) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 9150566928849641881624) (lf 16443220117) (lf 16443220117)) (node (lf 123709890977949) (lf 5369225252) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 120952453791780) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635262088) (lf 864793387533336634) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548475) (lf 1008922876441264174) (lf 1548475) (lf 1548475)) (node (lf 7047258149) (lf 122609640030276) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 1044936275599687736) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 954846693550129168) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768011) (lf 8043744299713359953998) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 76971182948364) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187981) (lf 3228021) (lf 1187981) (lf 1187981)) (node (lf 15839232170) (lf 7895909108658213191704) (lf 15839232170) (lf 15839232170)) (node (lf 1761367) (lf 1044909887320743944) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 846777889042399268) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657349) (lf 1080971123154092056) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 954865386053386268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 129757338239012) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 7305757421183091310630) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 116561320345664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1062958370959122502) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 7748524327043827548220) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 6862972500923845558288) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 1080981572541087830) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 801722100888141844) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 1004393986301149204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 103359999082532) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 1116999920441557020) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 1008922875233304604) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095008) (lf 1004403883382341674) (lf 123709958095008) (lf 123709958095008)) (node (lf 9335178535360133824700) (lf 8707908129171172032550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521223348365) (lf 1008919577168183374) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 8043645209526441345082) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1099000918718709842) (lf 16175145191) (lf 16175145191)) (node (lf 3195157) (lf 129749620490308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 684626317392527492) (lf 3277145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 466983) (lf 9297996761853464100880) (lf 466983) (lf 466983)) (node (lf 1513262256791076880) (lf 8855446079352376918102) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986913395) (lf 7305757411287486660628) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520417976457) (lf 878304191582781456) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308953267) (lf 7896134288639582126104) (lf 16308953267) (lf 16308953267)) (node (lf 121510733373595) (lf 122606955348004) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 108857557303332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 1080959579020197934) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 7084387489496965791790) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 122607895183416) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 846777889579302968) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 131955624009840) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 9298239979323086733370) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 74771354386440) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 1044956066809086040) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 2214830097) (lf 1117015865977405536) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 8855419045659984740416) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 8117414143935113560072) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094371930122) (lf 3211625) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11745452171) (lf 8043744265628499492880) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 1004393985495842824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 93463857414180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 14161436819) (lf 14161436819)) (node (lf 134152768077972) (lf 9150666008041444212760) (lf 134152768077972) (lf 134152768077972)) (node (lf 14832853149) (lf 122609640030244) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 1044956066809085988) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 6107389979) (lf 6107389979)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 122610311200836) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 8560280143281303289912) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 12953329809) (lf 8855121781696298680336) (lf 12953329809) (lf 12953329809)) (node (lf 15906463885) (lf 9298122896727891165262) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 6789203536828359393292) (lf 7449927727) (lf 7449927727))) (node (node (lf 1286285) (lf 3277175) (lf 1286285) (lf 1286285)) (node (lf 15839232140) (lf 9297861658262689251352) (lf 15839232140) (lf 15839232140)) (node (lf 65426915254343) (lf 76972189581324) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 101160438923300) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108257235077) (lf 1135014318682636312) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 8707709970787567370278) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 1008913531800387648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 963886880704348214) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 122609103208522) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 103359999246396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (node (lf 56628540137479) (lf 7895990169053459496976) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813078204559) (lf 1080983771564343386) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194665) (lf 81369229459476) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 4362461201) (lf 8264979098121896673304) (lf 4362461201) (lf 4362461201)) (node (lf 66526426882073) (lf 122605479165972) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1098981670956531748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 8265105201110486532124) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 1004403883919212594) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 6936804531906789441586) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 1117005970372755534) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 134155384815704) (lf 16712081641) (lf 16712081641)) (node (lf 3326229) (lf 120952453791812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 7046897703) (lf 8043645186436697161744) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1044916484390289428) (lf 7986896979) (lf 7986896979))) (node (node (lf 87970662170764) (lf 927848735286345744) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 963886878691082264) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 105015708942372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 945866977925742628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 1135002774548742190) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 9297996778346138517550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 990893079265796152) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 8117414170323392626744) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 8043708263219759530048) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 1044909887320260616) (lf 16846250187) (lf 16846250187)) (lf 3227941))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 963886881375436864) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 747672310840082440) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 3825508361) (lf 954876380364521488) (lf 3825508361) (lf 3825508361)) (node (lf 133605092925651) (lf 9298240000213807661152) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 846767993437601828) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 1008913528579162128) (lf 5570207763) (lf 5570207763)) (node (lf 16443187379) (lf 8043744270026546003992) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 6375899172) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 5906235428) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094446217) (lf 116561320263734) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 8855301942174068244526) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1004418178241675324) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 1044936275599589432) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1135043458626453624) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 9298239982621621616704) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 74772696924168) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3260781) (lf 9731940491) (lf 9731940491)) (node (lf 129205167055019) (lf 8855446040869469945872) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 122604673859592) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 891810587452260388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891726479364) (lf 963859940656201752) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 954858788983521308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 122610311200804) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 765703201487142950) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1135009371618508858) (lf 12550627475) (lf 12550627475)) (node (lf 1548445) (lf 9150593962542034059310) (lf 1548445) (lf 1548445)) (node (lf 16443613413) (lf 134148203995204) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 945859281344299068) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 129757137682572) (lf 9150593980134220103758) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 8117396131735627300876) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3506553) (lf 5301723147) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 8855220865286147522584) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 76972189843468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 1062950674377408548) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 878307490923020316) (lf 14295408773) (lf 14295408773)) (node (lf 3825655833) (lf 9150449837458353291292) (lf 3825655833) (lf 3825655833)) (node (lf 53332555800657) (lf 1004413778718703654) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664527069) (lf 91265371242534) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 1116999922857476160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197695649) (lf 8855401025763917086774) (lf 141300197695649) (lf 141300197695649)) (node (lf 15503777959) (lf 129757338239056) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 1098987168514752580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1677860873) (lf 3162451) (lf 1677860873) (lf 1677860873)) (node (lf 1035923583015338118) (lf 7084369458605781860368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 1135030265627770976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 1098959680723779604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140957193) (lf 123158389325859) (lf 1140957193) (lf 1140957193)) (node (lf 925713) (lf 7896071238244798824472) (lf 925713) (lf 925713)) (node (lf 1549304248956297240) (lf 122605479329812) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 70926621122649) (lf 5906137124) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13745439023113) (lf 927848737299611694) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184537) (lf 9298167905236374257692) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 1004418177570586674) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 846774591044419634) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 123159530176547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 1135023666813173818) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 666607514057605128) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 990900775847395398) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1564823) (lf 1080983770423492698) (lf 1564823) (lf 1564823)) (node (lf 1622152) (lf 1117009268706312256) (lf 1622152) (lf 1622152)) (node (lf 1639378441399517284) (lf 8560090965708674318344) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 860169) (lf 8855364976076177129488) (lf 860169) (lf 860169)) (node (lf 133604958691475) (lf 14965833791) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 91265370996772) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 10134659219) (lf 10134659219)) (node (lf 12685090965) (lf 9298122867041077215256) (lf 12685090965) (lf 12685090965)) (node (lf 123709890978005) (lf 111063492804644) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 134148203872292) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278484) (lf 1135014320695902262) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559227) (lf 8855364992568851546158) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 6375997508) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 8117477220718175928376) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 6862873421732043227152) (lf 10805813401) (lf 10805813401)) (node (lf 14698504331) (lf 1008922878588747854) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 747674506507878412) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 3482023) (lf 9731940485) (lf 9731940485)) (node (lf 15906201741) (lf 6862891440528599253016) (lf 15906201741) (lf 15906201741)) (node (lf 134154714497172) (lf 1004418174752014344) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443662549) (lf 1044932977064558628) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 1008895936929988632) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 954863187030097948) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 127558314950692) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 828753596807315494) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 927847081589628992) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 7084387493895012302902) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1004418178912763974) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1062952873400762428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 8855139796094808195088) (lf 1400995) (lf 1400995)) (node (lf 61028331806795) (lf 9298276019115222040654) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 945832893065232396) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 7896026202248525037592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 1099000914021089292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 909830483788398628) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 8855364982673246896156) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095471648) (lf 1044957720237375526) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345131196) (lf 1044926379995037734) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 116562058567758) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 7600923351756606799930) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121032805) (lf 1062972121699680338) (lf 8121032805) (lf 8121032805)) (node (lf 3490065) (lf 5906235460) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 3825524773) (lf 9150404794865009737744) (lf 3825524773) (lf 3825524773)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 6789203541226405904404) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5436088337) (lf 783705504496336912) (lf 5436088337) (lf 5436088337)) (node (lf 11289920815357025861650) (lf 9150449835259330035736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 909835981346619428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846101) (lf 981880387217866798) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665770) (lf 7084369475098456277038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 122607895085112) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1098976173398458418) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 131955623329827) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 9150566947541339553850) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 765686706262540296) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 1098999263142838352) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 8855401031261475225664) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 828737104132898824) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 1080980468466057232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 105012487553032) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 1098969576328445988) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 878301993096364056) (lf 14161207443) (lf 14161207443)) (node (lf 103366442500244) (lf 8855446045267516456984) (lf 103366442500244) (lf 103366442500244)) (node (lf 14832853205) (lf 6375997476) (lf 14832853205) (lf 14832853205)) (node (lf 16980599019) (lf 127550328864804) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1080980470479323182) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 6376063044) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 1062950674377605176) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 7895891089861657165840) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 945832893064970252) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3277173) (lf 10537246853) (lf 10537246853)) (node (lf 15839084684) (lf 8264843990133075312664) (lf 15839084684) (lf 15839084684)) (node (lf 48934106587207) (lf 1062924286098661384) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 101159633616932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537345173) (lf 1116976278524944408) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 134153237332004) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 7453331373773036159014) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025421) (lf 963877535526600768) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 9150449851752004452406) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 1099000917913403462) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 9002902924058358759484) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 3691372583) (lf 7084333429808762830864) (lf 3691372583) (lf 3691372583)) (node (lf 43435743043599) (lf 1117010369560117334) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 828743699055018004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 532527) (lf 7084387477402337886232) (lf 532527) (lf 532527)) (node (lf 9076798001593970114710) (lf 1004400583371014164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 990895278289027108) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 1134996726765027356) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1080980469271363612) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564941984) (lf 122606955561002) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 9003056034351061729318) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638221) (lf 1008919579315667022) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 8265006138411358617658) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 127550328864831) (lf 16712016103) (lf 16712016103)) (node (lf 3227925) (lf 134148203872324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3293529) (lf 1138699) (lf 1138699)) (node (lf 319497) (lf 7600923328666862616592) (lf 319497) (lf 319497)) (node (lf 1513271052884099088) (lf 9150593984532266614870) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255348851) (lf 891794094777991188) (lf 8255348851) (lf 8255348851))) (node (node (lf 720655664502898824) (lf 864780748316999696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824083) (lf 8265069170114444247064) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 105015306240036) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 1062958370958917668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252196339615170568) (lf 1080971124630487086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 954865387261345838) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 7453331383668640809016) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 136353670520952) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 9298276008120105762874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 74772159692808) (lf 15906726059) (lf 15906726059)) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 4362346525) (lf 1135030264486920288) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 8855446067257749012544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 8707709954294892953608) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15772016811) (lf 8265105194513416765456) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 1004400582565707784) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1675407239156768882) (lf 93464394285092) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7748434236364146507923) (lf 116558433378328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036513428) (lf 9298239960631389061144) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101305045) (lf 12818513956) (lf 15101305045) (lf 15101305045)) (node (lf 16846315707) (lf 1062977062656868388) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 10537361555) (lf 10537361555)) (node (lf 16980123837) (lf 8855401021365870575662) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 127550328922180) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 9003002001051137835064) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 9150269686876188377104) (lf 15100813457) (lf 15100813457)) (node (lf 15906611341) (lf 8265123242996786741326) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 801717704049704972) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 122604942032908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549845) (lf 945857082320945188) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295441557) (lf 783715955829489692) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 954868684588318748) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1004403883113906214) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 9002857875967457067046) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 1080969471201902627) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575929) (lf 1008922876978135094) (lf 4362575929) (lf 4362575929)) (node (lf 16040911047) (lf 1062960569982378058) (lf 16040911047) (lf 16040911047)) (node (lf 3522827) (lf 1044938474623008828) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 8264925050528321617936) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 1117012568583372890) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 945837291111481364) (lf 7584194641) (lf 7584194641))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834159) (lf 9150422813661565763608) (lf 7583834159) (lf 7583834159)) (node (lf 66526963769369) (lf 1004411578487455764) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 108856349327396) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 864786790262095907) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 8855401011470265925660) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 122607492431922) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 828760192534904882) (lf 1007679) (lf 1007679))) (node (node (lf 121508719730837) (lf 1135020368882270286) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 8265069188806141919290) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1062977062656868447) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 127550328864836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885804043) (lf 3440987) (lf 2885804043) (lf 2885804043)) (node (lf 7046750217) (lf 8265006115321614434320) (lf 7046750217) (lf 7046750217)) (node (lf 12470512453668972421186) (lf 9298276023513268551766) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 1098959680724041748) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170760) (lf 116561319952400) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 1008922874964869144) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 122607894986788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 111056580591652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 878304194132918326) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 7600923345159537033262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 1062972119954849848) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 101160439021624) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1319063) (lf 1319063)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155)) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 90119) (lf 90119)) (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 981901279884951616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 8117315064743311228936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 7046733833) (lf 7896134284241535614992) (lf 7046733833) (lf 7046733833)) (node (lf 118211795902611) (lf 9298276037806919712880) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 91264028819492) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 1080953530431176720) (lf 5570256915) (lf 5570256915)) (node (lf 12685041813) (lf 8265105198911463276568) (lf 12685041813) (lf 12685041813)) (node (lf 68725718605853) (lf 14965833764) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 120952453726244) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349897) (lf 1008913531129298998) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311931) (lf 9150449847353957941294) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 122608834625604) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 1062950674377506872) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 5756068777307456864272) (lf 4362346513) (lf 4362346513)) (node (lf 15772278987) (lf 9298276011418640646208) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 1044909887320621064) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246859) (lf 3309933) (lf 10537246859) (lf 10537246859)) (node (lf 8633913991695749628042) (lf 9150593946049359642640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 1004411577682149384) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320661) (lf 97861903990820) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1243008891927830532) (lf 963877532842246168) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 93696104730989123407757334) (lf 8264925057125391384604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 127550328660004) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 9002812839971183280166) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 14698111123) (lf 14698111123)) (node (lf 2072765) (lf 9298167915131978907694) (lf 2072765) (lf 2072765)) (node (lf 134156258181349) (lf 134155384815684) (lf 134156258181349) (lf 134156258181349)) (node (lf 17248952513) (lf 103359999148092) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 352291) (lf 7600761199080276983824) (lf 352291) (lf 352291)) (node (lf 15839494284) (lf 9298167932724164952142) (lf 15839494284) (lf 15839494284)) (node (lf 16040943823) (lf 846753701665669132) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3539321) (lf 5301723143) (lf 5301723143)) (node (lf 96218744414351) (lf 9150368770466037219352) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 122604942295052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 1098979471933243428) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 927848736091652124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639543) (lf 954876381169827868) (lf 8120639543) (lf 8120639543)) (node (lf 70925010280529) (lf 122606687223846) (lf 70925010280529) (lf 70925010280529)) (node (lf 139104664527037) (lf 1044926379994939430) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 869299194305118368) (lf 9150548930943806783542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 134155384815696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 111056043720772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9739988966106397196292) (lf 3227987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 7600878292670588829712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 1117024663211278448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 8560036929110215540756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834129) (lf 8043645190834743672856) (lf 7583834129) (lf 7583834129)) (node (lf 51133398278219) (lf 1044916484390510612) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 127550328700964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945346069) (lf 116559910821934) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116998273120780440) (lf 9150666010240467468316) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876611) (lf 122607492595762) (lf 876611) (lf 876611)) (node (lf 2105583) (lf 891810587452407858) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 123159530725472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 8265105217603160948794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 6124985639985762959368) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 1044946171204403274) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 1117012567442522202) (lf 1826967) (lf 1826967)) (node (lf 15570878600) (lf 1135023667215827008) (lf 15570878600) (lf 15570878600)) (node (lf 1639378441600868452) (lf 6936804508817045258248) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 10920940896786177097736) (lf 9150512881256066826256) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 133605361377491) (lf 129755190755423) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 990883183660941348) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 10403094675) (lf 10403094675)) (node (lf 16443220153) (lf 8265123213309972791320) (lf 16443220153) (lf 16443220153)) (node (lf 15101305051) (lf 111057050353700) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 1044950569250865188) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 864793387331960867) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 963886880167477294) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 14965932100) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 101160975990840) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 7084234350616960499728) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1080980472626806862) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 828739301008506892) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537279629) (lf 3178869) (lf 10537279629) (lf 10537279629)) (node (lf 15906349197) (lf 7084252369413516525592) (lf 15906349197) (lf 15906349197)) (node (lf 1098999269653364884) (lf 122604674023432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 1062947375842476068) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 1008889885857701912) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 8855256896282189807644) (lf 135802102669479) (lf 135802102669479)) (node (lf 9298167940976811344028) (lf 129755190755364) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 8560118003799113007142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 927848738507571264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 7600923349557583544374) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 122608834773062) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 1098981670956597308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 9297861653864642740240) (lf 1466531) (lf 1466531)) (node (lf 44535523139599) (lf 981902380738756694) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040714415) (lf 8560280119092047478796) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 8264961083723387158552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 105013292859412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 103359462211620) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 9150512887853136592924) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471083827036192) (lf 1099000915765919782) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513900345000124) (lf 990883183661350950) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 963883580894396494) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 954868686601584698) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 1098993765584617535) (lf 8121098345) (lf 8121098345)) (node (lf 3391763) (lf 120952453726276) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10268778629) (lf 3211609) (lf 10268778629) (lf 10268778629)) (node (lf 2617548809) (lf 7084387473004291375120) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663525096) (lf 828743699860488212) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907356971112272592904) (lf 878297594512916496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 9298023787849274884120) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 122606686879780) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 108857020432420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 954863188238057518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 9002902918560800620594) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 131955623747696) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 8855446063959214129210) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 828737101985251336) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 1099008059235991632) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1117015863829921888) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 9150548936441364922432) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941739) (lf 8560117987306438590472) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 1117009265485086736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 74773166325768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 846770192460890148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 12013756563) (lf 12013756563)) (node (lf 134153036562610) (lf 9150593950447406153752) (lf 134153036562610) (lf 134153036562610)) (node (lf 139103053766869) (lf 14965932068) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 129749620555812) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1117009267498352686) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 14965997636) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 8117513249515194957880) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 12953329817) (lf 8043465042451602014224) (lf 12953329817) (lf 12953329817)) (node (lf 15906611403) (lf 8855401038958056620110) (lf 15906611403) (lf 15906611403)) (node (lf 7449960527) (lf 76971719819276) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246853) (lf 3309941) (lf 10537246853) (lf 10537246853)) (node (lf 129754989936780) (lf 8855139800492854706200) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426915254355) (lf 1099000913752653832) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712114405) (lf 891813885987192868) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525703317) (lf 1116982327987077144) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 134148203995172) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 846767994779959334) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477269) (lf 981891934036115520) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 8265069186607118663734) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 122609103142986) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 7748542341442337062972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 3691307015) (lf 7600842263873569800208) (lf 3691307015) (lf 3691307015)) (node (lf 100949364644900102929432590) (lf 1135024768069632086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 846758097832935444) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 385041) (lf 954865385784950808) (lf 385041) (lf 385041)) (node (lf 66526963769431) (lf 1004403881905946644) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 1044938474622779428) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 1117009266290393116) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 1004418177033715754) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 93464394498090) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 1080977171206242382) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 8855301948771138011194) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 127550328922200) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 115454627168324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006739467) (lf 3342681) (lf 1006739467) (lf 1006739467)) (node (lf 860199) (lf 954868683783012368) (lf 860199) (lf 860199)) (node (lf 12396716473473078771728) (lf 9298167937122211463254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 81369229721620) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308986035) (lf 8855364980474223640600) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 122607492284452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 1098987168514752548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210760) (lf 1116988376039227438) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 8264979110216524578862) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 105015709204536) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 846777890384609336) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 138552693776508) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 954876383585747008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 74772696563720) (lf 16040943819) (lf 16040943819)) (lf 3522847)))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 1117024657037197347) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 9150593972437638709312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 9002857859474782650376) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930116) (lf 3178861) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12550758539) (lf 8855401004873196158992) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 860288693024784392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675405039932162148) (lf 1044928579017981988) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1220629) (lf 116559172534296) (lf 1220629) (lf 1220629)) (node (lf 134153036562580) (lf 9298275989428408090648) (lf 134153036562580) (lf 134153036562580)) (node (lf 139103322218709) (lf 6376063012) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250203) (lf 1099005860212703268) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 9150548926545760272430) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 127558314950724) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 8707908139066776682552) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 15101075617) (lf 9297843639466133225488) (lf 15101075617) (lf 15101075617)) (node (lf 15839494346) (lf 8855419053356566134862) (lf 15839494346) (lf 15839494346)) (node (lf 16175194347) (lf 828739301813977100) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3408249) (lf 1140973575) (lf 1140973575)) (node (lf 3154468903) (lf 954858788715085848) (lf 3154468903) (lf 3154468903)) (node (lf 65426915254295) (lf 1004400582834143244) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547861) (lf 101160975794212) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 10537312389) (lf 10537312389)) (node (lf 4362543159) (lf 7896071240443822080028) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 105014501081126) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 891803990382641190) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 1080969474624847936) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1080980471016194102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1099000918181838922) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 909835981346619460) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 8855220860888101011472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1135026967092887642) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584161873) (lf 81369766330388) (lf 7584161873) (lf 7584161873))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 7583686673) (lf 9297996766251510611992) (lf 7583686673) (lf 7583686673)) (node (lf 1549304248956297302) (lf 1004413777510744084) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 111055641018404) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 864786796906020910) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 9150548916650155622428) (lf 12953526425) (lf 12953526425)) (node (lf 827459) (lf 1004411580500721714) (lf 827459) (lf 827459)) (node (lf 974911) (lf 7305739413381651562546) (lf 974911) (lf 974911))) (node (node (lf 121508719730829) (lf 117661972848726) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9298086856935755857978) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1099008066416705644) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 1044956066809086020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033517067) (lf 3490139) (lf 5033517067) (lf 5033517067)) (node (lf 466981) (lf 8855301925681393827856) (lf 466981) (lf 466981)) (node (lf 12470512451469747699730) (lf 9150593986731289870426) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 765703198936973348) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662154376) (lf 963877532305375248) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 1080980469002928152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 105015977410596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 1044946171204288548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462601) (lf 864791194952532022) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150619963546) (lf 954868685796278318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 1099000916973879352) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 945857082321043512) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p29249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c13044d58a7e1352269c53f09a5134629f84d086670edc1994337876e0cda17fc24f05fd0a9e12682a6880f0f6c203449d87be1272266c53f0999133e29f84ce87930ecc1e443cb87660f2a1e3c3b3078d400e321900289ff14f427f44fb8a7a13ea27cc53d09f113f629e84fc8aa714ec2a945518a7615422abc53b0aad441e1ed910e86bb0d7488350d587be435284cc231213140d629f9034a08b0edc822460f8496183a89ac53b0a3a1552899c6450cd944c644587df91861f7a897d00504ce16ec208512d8596035c06780728fe31fc40fc512b8226405c8599078a2530494893d0a707d1200e46188029037230c40d5015a02a0baa892d11b0d3d448e3228666a24308d407e511f8d3e44761f4911b908222da88cc10307cd445e11883cca22b08dc1e651138fb222da888c6110c321622887c05f0b8a101a886c24f0e321c4c17f510b81ae034c01251098af600741325107876e1b540aa8336a20b14cc3ca854a89370f7c24d510382ae43a2880c21d070a43fe0cb81c4a1fb087c44990fb838a1fb641b87ec8a9f14cc2a750f98c8218fc2c450f7876e055419950f58dda43ce44588c191862302564c351068e0d3456450f18b761772877c05321c300f403943e787a600dc09190a707cd126e348849a976b2ed487050ed87be12b2872d0e512a543ae3cc86210e9943a629f86db0802134a873c2390319126e08d849aa1cb27141c289a2a1c70f742ff858886fb0ed41be418983f608140c4455584721552405c82b10152ed61a5834517694386569833f15d9437e089849ca1bb005400e8072a1b700f40a390d9803201ca86bc05304cd435629e853f092d434e2e185bf0efd434614c837a85d7092417550cf845a0622866c71906f9416e3cc905aa1971e741e550c987be126a863c24b0b76098a862c3b3046e0e741e5437f876a0dfa861c22f015e03ea168c3b905a143061d98231078d42fe16690bd8c9a19242c450bb848e01e414b45598f4a15621e7c7a9079d42e642887be9bc303a40758de0a16f1db43b18706a16b1e1439c50b382ae13421f2c03307c942c60fd8205031542be123807f052d21064428840a15b07ec1028190a157041401a9037206340c409147d9910a1f62854c3510d3d429e42187db90561f6a852c5770af21c92802c5c52009428e1d987a9047e0f2a850c7a90aad427e3ce8750a13b1ea411f83cca137033c07d50998746425e3ce83cca12b1e241df50938a661e44237854ca12308ec1e6508f87a60f962cb83e4804f01e4013489b8b2a226a846c5990bca091c03c9041052a21443fc508b8cf2040c09182eb01fe1f42844d06b0f2e1dfa843c3db0a8214fc20350818f524202842c6f70dfa1dfa407c07f052903fe464880e81f303fc0ff80f8a1070b641718a54a10314ec11f85589fc742042ce85991fc5420677485951dd541fe14082751d0d064e0c98fd30b363fba0c9c5950b2e3f520c7c18f03fa064a83ec11b093d0c961d78324a0f700b41f2507987b6016406d8406a0c70f6c2a090631a8d41de1949004a0eb009480482fb066d203646d880ca0e714cc2a681c320e322243f3c8d10fcd41be0ab8190a0db1374810506b8e2a1c4c2c4426584960992802c24b200941a61d987a306b60f3a833c3b3079d41960cc84ec90cf150406d886688c70f6c168846320c7017c20350619066223e448888ea0bf0e843a6505d876a1c8482dc63f0efd416629d85210aa907ae2ea86fe83d307a40fd81eaa0ab040c09247bb8b6601341fc47b791961eea384c6450cd509462c58ebf1f02090c01c82510ffe1edc4208f8107a63afc01c90548e0b1c243b287048ff7228c3fd505790d6236c3ee50558b160f92013c02701ce0262829c7af10710f861e983e0a0a31cbc350504184864102827c24304a10fa61e983e8a09b1794304504b8e62182a824c3e50c1a411e41e88a39172228a821c7310d41201682188048f671ecc45a86a0a08b1b7c0b08336909f213c821c8c9107141060188250a07f196c304503d830205ec10a503b8b3600dc1f45039820a049281bc59d04a140d636f816109a140ce10f81f90a961fbc46d8886a0631ff43ebc8a90fad40be0fc887b11a21fc2816c84f11921efa815c6f50df21dfa0ddc1bb013d40a60a686c502ee1bcc813c7e111222312812c6430cd5408e32282d0a0430ebc0a586c7064e407e379881911b622f280ec71709f519be29d85588c1f16ec196805b04cd182e307855b0c1519a633487670cdd406e2f1860ca0331c841bd5017821e043410a5015901e232445748678c9e118a167c3b9059d1d562a0864f08cd1d4e3a987630ea90016002800110cd404e2a08462909b2214426500fa01e2012422c8c9109d1ebe3d788449d3317942f18e9890a323244024847908e214244dc7310c1921a63d988688f631ec444d48138f66204a423c7b1108d219e2f1841e90a7214c45c8866a02300ac0138e32a01f232444f42cb87720b2a806c811100f22e4403500b911a1f2e45687ca82bf056c0af8024a01305740ac8024a00f054c0a88024879b0ecc1e6500580be099a801c53d084a118a800c82111b623327ffca971526135c5484ffd8cbe19747cf4ffb83fe081c0f34ff79fee270c47b8ff985be258a7fbcff712ea0b6c4844ff785ba0b9c47743e387a60f8a7fac22b077d) (ReplayFast.packedGroup 6 0x47b60d38214a3d71d8c3b384fd23d3081c8094bed8e1e1c345f651e78fda071a8f2c7eb104d45ee0cb870f22f6071a8f1c59107d1478614d82cea3bb0dc48ee84eca3bf0eb441087b906de05241748336a3bb20ac41351db840e13f28cfc38f233d47661c783cca283036c8a051d78f92210a8eac84307d1474e21b866aa3a3188c45c50bf807a42fc01251cf830a00f48e6d0bf00e544de89b854aa397188433551c99056066438681f9097213aa70ece1d1e7609bc76c51c7835a0df28e2c3ff08c9470e1fd840a9c4f389c6fa82711c05470643d8888a37f1fac41951bda31a0fa28ddc7a520c546863cc86210e11467e8d08299079a07ec0ff919ea3731dbc8c051b78f4e42428cdc1972335067e0ce819f0049466e1c4919aa36b08ec84b51b38dae1dfa345c68b0efd46c611891af8f4e0f328d6c76705a146ae447854ea353120c27d876d09a1469e10d91a50c770e2431d51a58a12468e3c3854ca3430a643b1876706fe081c8c0519fa3021dbc1bf519d832e466e3878370a2571e9489551998f4e19b28cbc73b232b22a44174133826604a401245278f36149a8c9c5250466233a8c8c54f231f44c40bb4141816e05040f151398f2244e484951638a461e6c8b1518d9002210a8a4c3bf229205da8c5d0090671462639184fea30f18742c440ad815a028c01246c98c4619a231dc70f032e0eb42848787043e14cc443888910421f9c454837106de07140e3873b0e72412403c85e50cf2040c304889f10a203fc3f9829505d61b2431d87f4a30b055419b5183819e460614c82cea2ff21e43f2517d886a110a8bdc73b0fdb1fb446b5179854e0ad28bbc291056945d606790c2a2e707fc105818aa2e3055419c512180e244828b7c05304c945b689c854ca2d716ec1325169829a05da293c2330a4e155a8b3c1990a0e459638684eca2c708fc2ab5161845a04dc0f1515f884a219a895c233225545761fd84650ee6134a8adc21f0a991f363e68832a2b3033c1675157a0e2071a8aac0cf2285454e830854ca28f1e548a35151a2360f828a7d11b0d4545360598446a29708f42ab51498fc220ca8a3c34b10fd451606782992287191416751418c9e0b3a89fc869107d44f638684eaa277082c0c851398e7644de4548888879f0ecc1e7512f847219ba895c5250aad447e3dc8886a1a308c483350bf809e014410a47b58f6a1fba855c5a10bb942860fc8894a12b190c232508b802e01ca841c59b223d41ee2d090f0815302a401246658c86199283ac3fb09a541ce38688b4a0db1e1c832c5090a95418e3118708a0b7191416650559052224a828c64505520b32824c7390b2a1cea81bc3b92255118e1dc8462a0670edc83a50298a6640ca810c3d320913fd6125912e976b0ee485f42498492422a564c21f20e5238e26d9028837700bc0dd48e18692408246fc59520a123761a4906c8e2b1c5482d48db8772434246ccac9176923461729082919f14ec85048cb87564252464c2432155230e29f906291770f4c83d480f8bda203a45cc7a70cd522d629a9064915b00d481b48918b3a413a442c03720a907ae36881ea8527091c1494297848e0a5a14ac2470529108e1eb84228a9b14cc2a643f387aa0fca1fcc3d507f10c9e1d78326883f0f5c20f436d875a0db2162c3b105890bb612482ec90ff0eac7fa43bf87560efa41bc03707c511fe1ec847e87eb0f541fa43f787aa0fda23ec3d908f913b629a84ec8f9f20dc3e74081906e020241ac837106920a641b8828903f20dc40f47e3906e1f8a0fcc89103f11fae44887ea90b3224442c482b912221fa3e6c8910f991f8644887e0801720ac0054801905620023e4c82b0f91205e41588168f6b22143da4875910a21d2430c88510c11f1e44287c6915722b44554857915a215a436c8c310d9042e468810a91532344467487b91a221ea411c8d110451fd646d87f48f73236c3dc487991b621e2435c8db10d5215646d88549043236c410481991b62062366c8a90d99226645488b4910722a44414873915221ca42fc8b910bd1f0e45c87c290df232c437485d919621723f9c8c90fe51eb646487ac90cb2324432476191c61d8244bc8dd0ec1225647087608fef237c3b047f591b21d82366c8bb0d9915ae44b856a8fe722542b547ef913215aa0fcc7f503f11f3e3fb81f88f7b1fcc0fc47b98fde07e2085c7cf021502063de808080171ee400547b58f6a002a3d6c7ad00150dbe1d6836e86e30eb41b844eb8a6a13aa263c537098d130e29b84c2898b14dc26244598a72116222bc53908ad10761eb841c88430f5c210441b87ae106a240c3d90901152e299854a8a9314cc2a451058456441280ec53d2039156629d8558a1970ecc86543cf847e0f3a2aac53b0aa9435e12590d6a16714fc85950e3849a438a866c3b52199437e1ef90dea18b0d7c86250778b8a41da849c229212542be2f690aea13708ec84d507d8d2241f281dc3d32075443e2cc9040a0b308cc82c47bb87aa1eea811c3b9204540661da9018859b0ee416642d387720b4a233c54108cd13de29e84f6886b0f7421a44618a82118222fc54108bd11962a08464866b0edc19a4339876e0ce219dc3b70675125e1ef849687030ed41c0437b876a0dea1bcc3b506f1099e125826684c7092c1314269849609a224fc3df093d12661ef849884c3)) (q (ReplayFast.packedGroup 6 0x20fc44c92590d3d34762bf929519e2179492a8d190cee3474667830719fe226e39886a11166228c44d4d1da4aa346433b9299116e1a84676873119fe0c041398cfa9a13410c64ad299116d157e94b855f0b36340a2afd297076a0edc6818d350d0e0bfc1858101199e00dc2c885970abe33b412283051a5232e46978cfb252233c468e87d10876343403f87ad008a013464a84091a113476091816d1a394a6e1f48dd1a08e18225d6c1011ba119d634a925505d20ed41db83b306920d3c5d68bb1032e12bc28081c70fca20841b792410cea1a8294cc8412075410e33b9042a52f09ac676525999da0ee41d983bd057e496409e8b7ea52b0ed41dc9276a5230ed41dc85f524ed1fee3fd8608913b227487ac84107c12a3633680fb0cbe03a45464847908e107a676cced21ea4a42949c2df05ce2af2948cced25224994207529199da0edc1dc90c6a51f05b4091528d820a048a945c3b507724a12944c57f054d374608283b5076e495417f86871ba14a1e081810519ea495468c528585760ac42fa82a6a507058c1f35281909a1fba3dec81b0f7949fe1da83b724fb044417f527b85ce0b7c5bf4bc1867e2f0293cc5a50e8a1b0293bc087054d49d603c8098a4e717fc04982a6a4e317b420f51aba3562072937c4dd18d9499e2c79266a4db21a4425526b89b6137454e4aa1954228f426c8aa6a4d314e406481f8a4cf19e492d5265876e0ee42e2805f04d134fe2ed86fe99db33b469f526381d20262676cced24c3167c8de525f8b2646f601c91bca4bb18ac3a8525b8dce1a7a8ded1bd209d49661db83b907662db41a48abca4af1a143605255876a0edc8bbc11b0d220bfa806c09722ed0a5e0008003052e403417651138cf2040c88982eb102a03fc3ec88af215342a40915113868a0d1c09191130d3d42ee2f290baa4a721041f4524d8cfe042423f524ba09e1a7c3fec8990ff9478633c869ea2970d8c09e818ca1eb0edc1dc8bdb80a609825e8c3ad0e1e1fd2598c24d04960b32347c49309a91a2e347868a93271c3c39d498f8d0a0c6a45ac0252216478242ac7a52295011e023851d17a91f2e3b3866e8ebf08f42ac416583fe404a023c52b16621ae45ec85010d2a264c4c7821f0f1a14a428a8bdb17a60664386925314de1d7c5eb909308de222c4438889111a230442a887911521f2c45a84eb0e6a10543018bd1179a18cc061841908ae110c04b8ac901de04140148165008e1eb43e8812297a30b7c4338b728ebf14ac598852917b6188c356899513221afc87c86950a02128435c851524a629bc5e9819917b21d7c5b983b101821e3410f86690cd617243b2924d15aa492c8598bd109ae43d42a5524d8f1a13748148149029a13445e8475f8a562cc42948bdb0c461a5428086b90a2a1ab435f925314de2f643c6821f0706495404b843910ce2f34235854d249a222c4468ad510361f2c3af52558c4626444ca82b7053a0a6c2c48669088616e49028434a4a72f4c0598bd90f1a087c929854b09ba03e40388ad4a4a702cc3868bd90f1a221c4448879115222d439a841524a3180c221524f82ae062a926c52b1662087c25384a10a021a544c889950f1a1534445888d11821f2c926833d031e018c07780bd018603045e68b730c86408c167829d0d5a1afc2c4825f068e2eb2926d24b0f1a1bc437784d70b922f4485987650ee6199a925c6c30d8a42cc5e8475f843e492c03280ee82cb1374564816902ca1bc43af9028a49726544c890f9017a03045b99023059e0a741298589243a097c5d65249811a020c2215247816208bc0f35245846e0f1a921c7a10e05033606580cd004949060cb870f06dd0e5e2918396919f08fc46743978f3618ac1cb8750a47f1b7419d523d8f0e140c2a6523b847a19ba91cc39f079948de3659235829e0c9a919c509038d48c61748695063945ee58f917b15b948be1b087a320cd47960cb838923c945ee1c4917aa3cb47948ce522d851609fc78e4e179c2e0a341408ec29c2f385c1418deea457487440fc81f112548a61cc83c6a44f402401282f1066d48961cc83cc85eb0bd41be52238166426a910c6c706921bba90fc50718c9455e10f81990a0a455c2a54371843e0dc2905c349241548761a4814b0d8e0c9a90dc4db18a1486613f828b1e29485e0b084d4a32308948c852158e1a45b2909c22502ed484636286f0a417052c90541158232045410a520f89061332906d18502aa0c1c0c6520b8f1a089426e919097d71c3c3868beaa41306841ca81e08a4308cc2908552a38b036432191c4a40f068c624c42b09f930c6618846b152d02a611680a9026e062a547ca8f19062aa42358c48951f2a3c237846d18892a3e5538469151d481632780db08c947d60a791f4a407208c4174371832e1c44282837123cb47940e35201829e1b2c0fc881d0649035e06b825d05a104b6096813b0049447e24184d0838314cc26c814d223e153a071c197075a086c07181c101c203943de87df02e1038e3f487e50fbe1ee40718170a3ff122c25541418c9e05028fec70d0e7547ee8f281c490af215c44651f982c2134a8fbc15709a541663d49058a2db1e1c8b65161a2160b4227cc3df07ba13e20a0c0db05a102a6295820502a605448b08141015147d63658324a3e7221c2a651f1885a06ac27e51ef8a3a154a8f5c42523d5) (ReplayFast.packedGroup 6 0x317629f854118b94a1e29f8541256140fe81f85410a7e441c1418ceea4eb14ec2a092ab18c62c040388c30a4c7041494751e3806a048a2d5d2b324be16aa821c53f0a8235bc8838d3ca07f0a0c6854c9b84e20a1c64d45ab8a7e15042d5455f848e157a81dc4a52075338e29e8541011210d266accd10fee497c66d4c8199c640c466a4a8d8f5e1eea2b3cc8116d1027604e9295151a159c6798d170fee341c8f188430f92367e07492749a5b12848214c81990214146424a8d80621fdc2c9809d0a7a15046cf87ff0f8e210454685f3086a0fa403a92631b1d2a3604e9295012e0ad204ec09d143f0a0c3fb409d813a159e0198d06813b027468387f70b1e344403d83e9250e345a1ebc44b254d027694c8a8d07ae34cc3fb8d070ace02746df45679a0e01ec3fb8591013a371c94383e8813b1644820809c87af2a3494c83d70c06025c69c874905750f5e3fb83d70b1a15842b385e31b1636ec32d83e50dce34b441d43d7a5322a343fb858d0b5a0f5c6dc8d8b07b2196c6e883e487af1dd434a876925322a3437f87790c06199c3fb85ad07ae4af42c68d932566365c33b86e7207e196c44f8a1f0fe54af632d8d2ea57706c4393852ea573112c25a8af28e93077429d853d094e1d2295bc3af0d8e1fd204ec53b0a7a1d14253852f0362027403d8d1099bf0c8c6a045ad894640ea2d5c5ad0b56317667791071a152a3666f8c5d19c2112c67080970fee1de41098769040615045464c5d8fee33742a0853f220e09dc6694b5798ba318c2828b56a56b1f740bb52b38a7e15042d685ab256335048838d86a55f14fc2a08d4b220e36ba8eac53f0a82353c8838db4a0fb14fc29e907ca0831f248ea4d9f8b264102399c4e70e6534b63d885d08fef34b46cf46ed8dda23043fb527f90d249fa956c56508414aae955853b0a7e315426c8c62a55714ec29f921b89ba486a954c44b185134b69308d2ca54f01342d983f6a54b137461c52a3844a4a863c6854b233b43cc379467d8cee420a024c6790fb6166c1e9888502061a8434f8219033219f417682eb0a0e13ac1c4814b10fa220440d88290f9e4874024919ca4df14ec29f853d09b649ba94fc35111c54a7602a9086a537165c1f047b38f6620fa94cc09708814a5e29d853d16b2317c2828c64a043165c81052958a7a1504948c0930bfe10d23a4c7490a5d4a1e42187c924c549fe41f83e2a4d70c3c0c6525988aa114c85040c78fae20fc41b40c5818a031c3d65255a32a1cda88ec53f0a7a40c286ac59b07cd322641b8c89108503de29f854121aa447461b80f708d62a7a929c4e1242f21bc41d4a9188d62a4207bc213040603da8ebd1d719f54476109853f04061504234846f01ee2a1a86ac2130a7614fc1018541186a31cc2368a9d01ef01c407b507d8226127a81dc53f0a7a40ea821c68521a940ee0898498997f332c65f903187be41f26f1cb5916a3140c5a84d358e4606b41bf4ad587160e2456a4d2f8bc6348e2cb929a8cfb19f438782ec9a3b08dc1b290669a331e7c3834aa1a4d62a82686c58f24b534262dd8cce8f8b04943eb87c49a071c5c27b4cff8dce174267dc07b013133d60d184fe99e301ec2f1841e999f0ca41334cb98e321d3264ac78924060efa644c7db02452eb6818910e96eb1aec3a648df8dbe485a44dc0310056378a40bd13f07d120461c486a09017091412b82590f691cce0848732900f167c01c904e8e6719fc240455f857e203a149d2691129011e94b804680fb167c01c83e8808f157c6818cb90cea0a4c67f8cfb19ea011c66783111a6a166c33c807d19e24a4494a8d2f0bbe226a1d4c899114901f667d83111a6a19e42cd8cff06d60ea400181091a3201f41da83b30e66348c0ed84a316660e2c5e743a986d619e4176881101fe201c45786a10e6234bc857843b1a19011e67f8cf5023e0c741d481b1006e040c09287d10fae03fc41f804719e20dac176855d07d10ea60818cff19da0ed41dc804719e20dac1d4867f1a320afc5ba8b21094206f469147d98c060aca1d4ccff0206011c678836b006e0bb440a88110fb2201c09290af037a343421c8d22808f4a4494a8d2f0bbe165c02342938abe340c33a8cfb19ea0c341878ccf1a6a19e42cd803707060f4c65c8c8919da0abc1548d2f19e2179415f8c9511be47540818ced07521f6c405881700920494091829305d6065c10c814b1759325601b911c975b1ee43f281c680fb44743504049848a01f4024800a90a715bc2bf86c08ceb09cc676460d85d6494c40a455fa52e157c6818cb90cea34d418583050612333c67d8cff175a214c678860d19da0ed41dc83b3057e0ef45b98b7f16460e2435e8b888c1b333c01b81b12251011e01b83b507660fa4421883d0fb6228c092860d037a0e2c0234853806e0ed41d99291252a34bc2ef83bd07d2210c41e87db1146049430681bd008f0e246918047179d19d694b855f1972495468c8d031a3a49fc667867519e20aa49488cff1a1234ba33ad2971a06157c65c8d1d24fe333c01b83b5076e0bfc08092551a3219dc64a869f10a640ec697884320861f6c67f812502460c0410c867519f5347692a8d190cee15fc94a8cf11a3a34bc92c8853887a10ec6918d0d00fe17b4273848110a6108292cc57f252a33c492a8d190cee000c9438ccf06060c1c67d8cff07d2))) (q (q (ReplayFast.packedGroup 6 0xb7456153f1874e1aac875538fa72e4e3a9f7c0391a5d4fb6574821916814f6634393d8a7d7093415a4b9f973e0b7460b53e5a7ca2e6a9f4c0b301f14f9e6418c1f05ba2e929f2cc7305ba304a9f1c77b0ef24f86042808304294f7e26b8afaa7bb081419b53db87be12a29ecd39509594f5e0b0939506754f5600f8146a7a7137460453b583fa4ed2800d00113254f462828199205141c6284907124654f3e2348b7ca79b07f40fd876f0ee61a4c9e5c31102394f2628a84faa78f135c56653c592320d244c053c385e64eda7a5cf0504d63d2a9e0c7670ee634fa701ce0305023a2a9dfc13d03154e461aa93908a9f08a4235854e9c0b0a0470253bd8af215fc32853bb8a1e13ea9dcc1fd09a1471e17b91c6a76f0cdc19a815d04c94ed610580fa890b121426853b383f60f329d8c6b90e054ebe09e818ea26344c42a553ad8912109427b53ab8a5607a29d4c24b049e0cd29d3c5b50bb94e969208389032e47ea9d1c3fb2715191e3258646a7430bdc1be539fa72e16229cec77b0ef2405c0a3539b89121a4a9ccc03f028d4e5e1ef83db09994e5612783df0d2216229c9c2f3066d4e461799184a6eb089426e93750136222a98cc24d049622327a8cf5126314e3e0af84d29ea30a0c1358f50a71b1214859538b890a1332970c4852069385e9708e16a71308e42ac538781ba08529c2c21f14894e0e03880f8a6b3134c9ac84cca70313fc10284d4a6ff415c90947ed8e1a066439c87ed03894df60a69148a6f7208c3f85137a26e264a704c28304d638229bcd37926f5186e2eb861aa6f73c241358f4ca6f30a0c13b8e8aa6ef0a3413a82811d214dd626e878d0a9d4dce11f85588c37186c334537182c20cea9b7c39b23614db60c284128137052c3ef88c102ee0a3404d536b80ca482a87ed0fd0a9941c6838854aa6d30bfc18d536780aa11829b2d1f906cd4d8e177831ca6c3143c2a8535f83f613ea9aed05702ed4186284838b20c14d6e28e8550a6b3056c24e5153840a0cea7f8c14b1fe121fe3ca915310fd46ae3c691aa898b1b1426251ab844a46aa9abc14b02e54cfe99f87dca6ab047c174831ca357487426e91aaa6a7136462953518d8e0d24379534f8d7e169a9a6d009066e045c10a534ba04e05da9a4c46924154d1e39487f4a68b13743c68177204e1bc291bc1610671402e80580eea03f407c91b534383fa134a9a0c1fd0cdd4cfe40c8326a67b087499dc38b119507be43d882e82f308bc07d417582f207bc0ba41c98a12469483881c8a673441c83c82caa66f320c58d933589b231e25d9c34717654cce1458ffd84e63a4232dcffd1f2a196c7c9533186a22baa997c05b04cd37ae14482731bd545261119148a65b14643a55321a642319a3dac1030f694cae02f82649bf737ac13b8dfaa60f016c98353299bee09d4746532789ba28ea992cbff08d63072991c14d02962f12990caff09ba318298fc515090612a298ec65b1fa5455e26e9156a63703a471b50a18d8e052c85053199e2a09dc74653178c1e085298ac05300a20cea989c78d044a13742a75311a00a1032987d047211d4c1e1968266a04300b4810516989b645a2882c0291be5183633c81030c1922ae88288ab1e39441632d9306a0c34414830887ea61b08ec833530b822a127a984c13d063d027e8ce854e81371b1c3794001813e000404d48ab8cba3c22446c0cf0595198644688ab0cc14c1e32f8f0aa60b08bc0f053038cf2040c176530182064b125bac76f0ece2dd297fc5710ada0ca4667801905fd4bf60ce811c88c741e42314bad80622eb245acb311169480629b9200838308940e050338b0a40ca978c6d725e148562819214a467087c919520d86aa4832971c5b525c5249e10f8926a597141496552fb80660fa280dc597203549a61d89268a43f141490f48dd8f1a237297cc7a720cd226e01c889a8d1f1b5c3475241871249021cbc719072d481e28d9206a34b087c8d2506f847241ba1f2c3d307c9203e123880e915b090c456487f8f2a21fa862c0d1212935363ce90c4934b4a646a6495583f6081c07d4941a5f225044d2838512a925061c3838b12814be64c889c70712250a97bc013002a43e270bce1704fe0a2c6fd52f580f2179414a52f38b360fa2978c5870b0a057c012840309a54bbe21480d508c147e636f91f8a47316d42db877ea273142489c4ff3846248e27f8c6c706493f9e14c8d3490af021c04182ce88af153442b845689cf3f9c7f984e71fe14bb60d184fa846708cc2a952eb8ee61dbc34990f8a5d310d421f52e7840a07f40f152e58bee10d2971c5ef0b42162202cc05904294b861448e16a5bf032431e8458a5bb0d5c13152db8a82034410a52d984960f6c2e2906a924f14142a54925924a249c2c44a17843a089c1118a269407280c26c8a16a5af08ac1118b168c8f191c2c452d58a1e10948f5855703f607fc27e876f20254b4e34386c0a3db14f48f64d1d8f463472968c23d01f54b3e11883caa59b2d242348b5ca597066496352c9843e0712963c21f038d35666df92951ab14b1633c82eaa587219423f52c1896a493295fc105020635923aec4eb0eba1ee295ec685093d378e6f18b5290d721ac45e51578f1a455a959cd25037a3402958cc2f18c211ac54a5299a07e499e1f585c9081540560818679202a499a947c1e10a5d) (ReplayFast.packedGroup 6 0x529c695513f81be162ca52447d87d244fc29a85370cee11f2a53c5a11a61529629c853308e6528ea4283e0a5b703cc96d408981120092a50c0870049369629a85370cee3694847450b8e5e142a6d2d13f08f9020e0418089202534de69b8da4883714e429a85e30835527e32f8470a93b044c012549b8f4a1542a4cc5390a6601f4a4284729a6f34dc29c853300fa522c41d885d05ca11caa45c5390a66522aa4bc67f05d552563ce83c8a9271e442a6487f845621fa8c3c615230d4a7e1108065253d05960b28552a92308e42a9548f8ece1192a46c6db09a5492e2ce924aa3f7065c8fd919aa62f088403288e28d1b4c5c81146898d1a1a243bf548b80fa521423854898b76099aa43c479290b217c41e54838d061a043bf53ad8e364eb2a40c12f027e442a6bcc38b278935de6bc8d7704291b4636886cf0b1151fe3d1836121a151f636284db0de5147e28f8550a8f70fec83a94798416119268cc5db1a3140b667d902d19e113160a684db098951de36984d2a82f1e842a8527ba4f6505aa3ac5f3086917062e0877ea8e72cc4012910b00a60b42797c26b04fe3cba95ec24b05a51f3625892bd095503be11380ef0f9a0efa9f9c52504654c160ff8207015e4c149f9813f01994b3e1cd835f259d51c61b083c8a8df1dbc3b18666a8db174c2eb906aa8d71af43a9c5290ea551a61b19170a8cf1dbc3b1866aa8cb4a643fb54638472049e3d0866e8243049c0018120980716842bb85f1210a17725e6cb3b179a0e246014bd5870e2da259acb3517a9513e1649452a8871e443c38c24a79f0b649e7429f853e513aa0dc59f28852dae3018b6aa7fb0884a0d44858dae12129f8c78b27f91c4e38993f0a7271b649c94ff186923fc28e3c723238d4e2e36b938aa8c300b4979545f8f4248ea9c8c6d9272148de36f9236a6571714995468f82b61a3a903c71f240d472629a91c8a8bb14a435e945b827a12c2a2cc3dd285950ce3c6854a8c0f181c82383e0940750cc631492d925a280c49b492da8b224b426d89fca8b3137426b8924a8af13c40d753d7a7ae40d2a2ac3fb23f149c626d8c44980f49c463047fd98122cf42828c068d471ff4351545380a65102a28c20509f52cb6596825516492a365468838a89f06a4a0a543b806e00e472d4e098b3600dc704537785aa0b8c5ca50eb874e43aa450c85d1142182a3e0c85d0f814d4e1a68b1681eb033c07a45bf8b7e098a938d35315fd42e6a1d82d505c62e8a330c7910cc21532013c02721724bd28c6c07f24e1453e8c688069c13453c1f44dfba6ee38246fd5447a88e0d9aa26c2d905c6257aa25c10507cd50d618f9435062d512618f944786520c72a22c01904cd510e2cb85911e39164e2c985990b3e3f82a20c5bf04c950fe0169082a87b19dc350543b983a0b645c15439a872270c16c8962a8730b8c16a8974a86f0cec1b34f4d8d763d325bac76f0ece1d345ba8f4d8d5643e2713ce271e9a09f41438e8a9e9b3c241378f4ca7f3397c0b48ebea7db00dc841449d8d2212726f4c0351bd12dae2cb8fe296cb2d945b553d3981a4f4c5714b6ba7f24fb21a1c34316d54f160cc850525910d0e1a1834f278950d60888146a867315426c8b00a8631acc38153df884a118290dd21b27be2bf2208c3db082150be1ed840c97e30a6c05182b496cb4fe4111821d15692cd65b2838707162cd25b2cbf1070a2d92a16c0b3088550ae08d84aca853025c15854278e1a066428384eaa83302cc96853e785320e4c159539f82261a4a82ad1a520aa466a5fac0b305752dae9f3893896732dac1c3838b16712dae5b5838517e94da69b4831ea71b4e349cf534594862a0a3bdc77b0ef217e4153934501160852a07d41905ce503aa12c2bb28470e4ca10d273088539061d382ba81cb39040728e12a83f188c9f5541d849a0ac28efd1df110d4d2e0a6934b24214eae0a193aaa0cb1e0c26e90649487290c522838914dd4006800919a94870e1c1c58a42a837088c10c8a44a833503c16d8baaa4f749ec60582db1729505e53b8a9505ba2962a0ac39306fd427e1d0862b0a52427a805d00b0a9950363b793f10c42503487c409f8f1a1b1426b809ea8270754120449d823612729b4c39326d150465a182df16454f7617793dd06f94d0e9a1866ea81f309416f8b88a81b0e9c5ba540b8f0e115aa04c51d087d417e3b7876720bd2e765ce940914b52e765ce82df05b630525cecb8105ce2e72a04ca7905ba2a7a949d409252628bc16e8a28a8132bac51d82db1589501e28a849f09594e8e3b993a30c8d4fee15983cd010e07ec9fd4b9b89ba136c5cd4aa182c62a82a02c3ff00c1500e32f88dca7e70e9409781e0a7031dbc3b99380858b03241624343a78a0d0c48a53e7938a0d044c551378a1244da9f2c3a505754d1604793f6a66f08949a253358f1e0efa5eacb4117aa0e246104bdf870a2f7a639c113028d2e7e99b8ac7173e2c52563c4dd09b631ca560cac1158e4f949f98b9f89ae2c22563cac127ce4cd45634ac1973e4f949f984d715ca0b7456053e589ba136c9f24b9fa7ce2b1c26c8b9ea80316f420353ff81a211829fec78d0f1e30729fdc76f05520df49fb53cd85f24f325e2c6c50d8e2f129fcc22b043e089455753f78bf20a9a563cac716354fd66128b4307122f5a563caed05ba2b1a9f9cb1515d2)) (q (ReplayFast.packedGroup 6 0x36544fe8165080a14dc29991eb0a2a31424fed2d502c927e632e925526691c7e1c58caa8c971474a48442f84760f1a0b2c4050a6a14dc29981651b2a31b20b2c537080a1e9429a871f18de197420d81650b4a168c89f41658a6e14d44fc89fb080a1e6c4fe86e1085e1d9c20d86c123de14743258cc502c927f6202871f0a6a14dc2998c6d0f4231c238fcd95080910be38f842f13f932ae39c9195266927f629b853508361ab4627442f880a106c34287670eca0fec217471f88361a1420287670ec6109422f89e1202510be65a8464880b106c4fe84050d0a10bc1fd8cba885f106c20291890a6a14cc21286ad18b110164fe841b080a168c8e1440593fa339c2178cb3231214c42998cab080910be1ef83dd07b61c7a202c647080a34dc38d8589085e404c1088d2b0efd339e65989fd2312106c29a8533229e3162659c9fd07f614d42999189196631644fe938b231227f465985350a66437c8cb8a091416191c232820b084e339a86fd0df0835465e8c485330a6a32cc5048a0b13fa106c8cb91db1976117c3428646a3b70fec4fe5197a32e106a659c9fd084a0fec65951978b4a10fa4fed197231214cc29b8c5113fa27fc29a8c6d08364bb49d68425087e169432391e923b54bb629a85330a6e31b421285350a6614dc63683fd1965476e38d8589085e13f28cbd1890a6e14cc62885350a2a31b28c4c5510a3a462429a853725aa313a8c4c66f03fa07fc8ae514f894217ca89fc65f1bb94446212843ea21f1a0c34292ec86cb0d9411b83caa1bf168c2054dbd83fe19ba695c76d099227824f3c5750b0e1b0242dc5a30d8117ce1fd8d2a89eb0f74662443187ba16942f9441b90b610c49b089e70862216c20d85390eca1d8c9cb84f51b32437c2a981fb03fa13f427d90e9091e272c6de50df90b6143c2184d998a1a447c0fe85529b2b1d9c3b2947a880b15e42be84051a6d279e218908110b614e429b84f518522fe428685510aa61e9411e8c3705ce2a1a27ac43125aa216a218cd9910b614dc299843109ea0fec6ca8c5089eb10c46cc85370a6634ac6288d9510b510c66cc885b083614c429b853307be437c20689e713fa314424584890c8e117c232843109ea13bc0ff8211217e12c286fc3df1b32216c20d85370a660fec1fe89fd18a21c6c24486470b1210bc80982070a2a13f24f3c48f0906279c69b4dd78ece117a6e5c1a7004936f621585889b3314cc29c885b1b3230b26d9c2e317f936c61b1818e9b4b1e5c6cec3630e05366629985390a6e4c7c61a4d958a2a12a26c4c5390a6630b2219c4832716483c267876d0db608140af8589086613fa69bc64708be1194217820b19cf52342c449e1840e116c27f485b8a7214d429b853319ce27846368c3d10b634ae26784cd04161dcc23249e18a6e14d44f08ce7189e14742544ce9824e1b4c9dc49e193c233a2687d197077d33a667384d103fa154c266851d07f633a24f0c5390a6a1d943b985510cde07fc4f090131857147461549e199ce1d9433781fd099e0f6c2a886db0dae106c28e853519d227846624d05a22219aa673c5371a0a14d46738d0f189e1e946379081182214742a9823d05ce2a6a687c5350a6e4d6c6274d0599ce14e429a8d0507f6343c6154d1f8f36148c2a8451f8f36147a687c53919ce34141fd853523de08f4544908117f64d6c3d28c3f85ce30fa682cd0523de07f4269876526b5341629c85351a0a07f40ff84d30ee611946154d058cde1d943b384d328f233a2325c5390a6a14dc0fe81ff21d230cc1fe864b08c933a629c85351855339e2998535141214e461e853718da0f7c20d885b18b24e8c232820b291a41d43b986d708be331621385889977117c2308773196b082c26a4cb388be11843b791da996306b48c44cab8a2a279a38fd38108bd1c6e38d871f0b1132a63219012992f03442324c9191061dfa647c0130042051a450c00f27a9220e2db86d70b1121c6397860a90bf14e429b85331872505c61a45f38be61622424c85f1091218e43788b090b714e429a85370a6631b41fd8c3c82f302840bc447d8032051a20dc47d083634142d082831b39106e438847d0a7214cc6d088630836216c647441b908a106c21c8d8890c711f46d08cc51a0a03a429c853308e6218c400910e90e311f469b88711b3a16846d08d990e5e14e4299865d114211c2438c47d1a6e14e429b85331b2a1b9c26f887110be527a23ec47d1a6e162c4418d1f0a6e14cc37383e1242e137a441c47d0a17197ca45447d9a6e15c423e8cb30b42220c41c88430a1621144008cb1196a325c20d80391b4a32a465584ef19d222b46484cb19076217441c88450a7214cc695841b08e6039c8a78cbb0872343a441c58b117632d464b8039211d142e41f888319ce32d42858cb099cf162c6734d2b9a5603aca4c4cb38b1632cc673c0eb294911f669b858b08fa14e42998ce707c133a625190de99cf20ec42e8c8f8cba11c2285c5350a66142a23ed13f0b1634ac01c847d00fa20e4421884510021ebc67385a11b9636c464788ad19d1323e64785750ae614e429a8531007a044c0128075083a36f4048808d207a01ca6d8c5390a6e010c02a83f51b65339e695807d10721ebc42188010a7214dc4568ce71bae010c02a83f51b61375e01e8dd700fa20fc43985370a6613840b180729a57) (ReplayFast.packedGroup 6 0x311c58b8787233e2b7465d8887111220843f388a9196a2ae42848389032e466c4c992c70522180c04b8399056d32ee8cf8c47162e30f465d8cb5157132ee1148b1f0f0e14248d2909301d22c6c45c860322f532d69b782e5163532ce34582fe988f30fc51e8c3d188e2c6c648c7a51917188c3354c4785ce311a624c0cf25a21e9442a843d0cd5311e8408aec987f033ca0c4c3d8c8a2c6c580864518572c6c171922315d92fee1c982b097bb0a4414c905515b92c061728a3c95fb0e4c7f34acb984611bc60f4ab18b3e4bea4fec03d29391a661d7814b0f9d181634c86050e69248636c82f3067513b62a691c109d9247e1b08bb6923b0e641e4413f873204fc58088bf8f4651c209fc8bf14660e6448e8b030f3a2f7457f8621213a2bf409f846b204a2bc209fc13f15620e6448e8b030f3a2f7457f909d15fa2edc19e91af040607fc31088bf1466086c1d9891f124627f455f91230b92027c57d86210c8a448c167829d28da175c648491d8732247484e8afc923b0e6445f8a3317ba2bfc8d78bb703fe0d4c48e82d7157d247657f88bf146604fc5588921123a467c8118ad7200a18ec84a8aca97bb22fc1728a32976f1e9c1e44acb95e22a2623591a493fb22fc16b8a3293f31c749d049cf8742525245fc8bf113a2bfa45fd223117d272e1a983c6913b0e648db413f827e51fc580413f873e4274118839f027e28cc057891f12464c1407d413f95fa08c41cf91af15fe42645818ff3078e1d943b389cb113a0cf423782290b9e027c57d8321123e248c09f80bd040e082ca4080db09a6079457883eb0a0218cca05413f859e0b4414d9005271e134c05a813f040a07824e5c231073e46bc57f88bf85b22afa44ec3531595217e08494968fc31104a3a84468f37279c18b44cb80aa067c26582148eb741040004757869a4cc238fcb1b0696308a353c5770ade1772341c57b0ae61772340c57d0aea1772303c24d2579144e81a90048a2347e499592368a170ee43d286450efd13f636a833688671acc6d2441b8aca158c44e85d10d2e181a0fbc1f71a490ea634f83a90c1107de9308d9a83e300e401b8e52834f069c08e41e383fa419a0d5c6b50d4e16220b2c31324d5049e98290c2811306ac0b285390a6a0224615853902ca14d40d5908117f6154c2a8823d0f4a30fc54440898356106c09385730aea16942d181e3086607ec0fe82390a1615440fb87650ec613f40f8849109a6111c20984030111142e28781aa886710cc0d541e38356078c219c50f0aa5078e0b28539035614440fd81e303ee14345a341e38a6e06ac28881650a722d24248850f0836049c2d181ab0816104c02a85a50aea15cc2a8876309fa02242234127835614440b2841b0a7214dc0f18579024e07f411c843321d22d22219d0e903e306ac285908102ca106c34a875b0a7207c43ab853717f230ec579838b185214342a8885f0f4a0d3c4fc8c3683c706ac0b2841b0a7214dc0f186830d0a10cc614850d26be154a288c513046510ce20d86810d0a1a0c0d584d1040a4eea0f1c1ab02ca106c29c853703c610cc4e78483139510ce29b8539083605940d581e307be049c0fd850b0e361624219850d1891142e3cd85110aa110ce20d81ab0d821e849b041e3824e07ec0f181f70a1a1b046748c2883ef13ec3b1855083c7144480e41278cde154c09387430a1a1b020d5c5370a6614e40b28c350836142c0f181f7080210cc5a584030812362429c85350a6630f44ea89d30e3614dc61a875b03e21d5c0d58af50d5a1f820d5c48313aa274c34a815721661b4c62281ab09f6140425385170316063c6238237067a1c7c5fe41ab835604b485847e18a6614e44e989d50b1214dc61a8535187a120c81a8bb70b921c6c34a875b0eae0d143f08c45244222f445f881911523fc417489fd035a1d1c5ee86bd028a311c25583890a021ce24fec9d513a61c6c27f84fb21c6140428b8381188e2f741c487388fc3120c29886d30df6447c6458205205617dc27f44338a7214cc0b2843318591d1e0d58dca886714dc299853902ca30d429a8c3d090607dc20189d513a6104c21981ab034e009401e8cb2886714dc299853902ca30d429a8c3d0906142c4ea89d303ee100438d93c8811300ec04441f78a66059429c8537186a106c0fb86850d0213320fbc53302ca14e428589d513a614dc61a8535187a106c205840d13fa07dc0ab91f700de51dc3b287730866177468286c083ef059429c85350a6630f4205840d00c614dc61a91f9176e172420d869503e207dc3ab8af5068a1d1c3698c45244223143f08c2d02e2120c08f8cb38a2a12aa3a3c5390a6614dc61a85350e8e30f24fec5390a6614dc61a8535187a1b6c3a3d20f1859078e0b285390a6a14cc61e851b03c50e56116818a83c702ec20d81650a7214d42998c3d088e078c5ee8747072a07a23a3c72303460c4c0f9c30b06f9078e29b85330a72059461a89d3083614d461e910f0a16275490385890db6068c3ad81f303e21d5c0f1831303ce491c1188a8b17fa1d1c3158c468e8f0e1c0748cc283c7180c34a81e303d24b9c116823107061d1c57a8bfd188e1cdc46688d7104220d41b783bf05d20cf41a08337176d142e20d85a50b4627f46ee8da10a1634c24fec65d02ca106c2d285a30a7214cc3348c42880b479c39c4165880a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac7a34c2f985e0a0c1358f48985f3bfc13b8e889857166c88c4b858afe34aa5aec437095120261ed840125c2162214bc8d118562e12119c9bf05ca23d20dec40900aa0a5c8a781bd046601c40378b5d0d9220225cec1ff05a120265d08c2b170a20241708b9d0ee619242de864f2802241c9308a95271a1afc28f4b9d87b622d4095815121ce063455281ff09ae0b445ce8a9e90132e841ed8a7f101222d4095815121ce063460e81ff09ae0b445ce8c1490131d9c3278bff101244bc60e480988d62022615c2d705aa29fa5c2ca5f05c22e125d0c39924892e7680282f120892d762048b5c890b0e6c8604473a64e2a92119c05508e62c4411981bd229e0a5c2048073007638bc5ae4473816611cc5888233037a453c14b84090dc24ed45ae82b526424d3c9908b9f090a1004871942c88e701b40de84090c5202cc30b8473156d2d767cc925f1d7d2c761ed840102b61344249858888e7015403993b507b6092c2e2847320092c4620486c8956f190474182771d85263ea0384b08c830a0c79742338812015411986690ebe15643d281fd0cda1dcc2f7864121be18742688073272a00f44c792f68467150c0de914f052e102402a82331f1e3e642c88ab71622390a55bc03b0a862adc58e8ebe956f037c0394233852e453c0de823300aa02cc55b4b1d80fa0a0c41d8f9310ba11e255bc03b00e5147e76186e71d8d08ce20480630466150c8f7851d26b607fc11e8441088e1d943b3851f156e3e6c7228f910b222c46074948707c1147e28f908115562c74a0784db059e31ec1fd809317392ade9ad876723de08f40ff82170a4242041f58b5d0966448c55b92930a0e0b44588915f220d2d762a190810a4247bc11e935b0ece2e843b281ff173a0fec2128b5d0a0e31ba5ced08128ea366488382d117392e860ff8093085a0b3c65a850718562e82119d08118162bfc26d82231a3e314c634840107f630bc7fe8f9d0a02110422382330aa2154c5aa87650ece07f40ff823d0a0e134493d8c5b0c520b3c24790e29f3b41cc7cd86e71f3941ce29c878f075614942878b5518b60e2c99e870d106620d4655882b0dc61b9c8398761089a3e4a7fecd1f18d24204605878f13de1a547fe85010a4a143c5aa8c5b07161c346554ffd8882111c2a885531e2a1d949dc41bd84fe06f278ac68508611d6e1cc8bb688c70aec04382b2837b0a2c0de43bd8b2203a43ad41bd88123c5423184090dd206f41858f1e837b102473084630dd2453c14b86e102da10247fe831f1dae06f434383bd1e3646245719279248a19a46054ffd86123c7a231c40908c63ab20dec1bd214e20da231d14f0812118c7fe8f151cc200dc081816d19113ff678a86e91e3e0c4c76b4463a30610242318ffc95c704fc57144638b8a092c2048f15007a1fdc02a83db265645e480282c9208a118c0498025244e04c40958765243648ec03951958eca1dcc336518387060c528a7c409229e3b9c204914f04fe3e128a7c28b21eb0a0c75a4473a726162214bc409229e0a5c2398fd10dd63df2239c297229e11cc3758809a4c23aea239c29708123e4c13f8f08852f102432f82971d8649847c242978cbe102414b827f1dcd0a5e8a786e90cbe1024370918304fe3c7c315827f0812197c8ca805508e600cc01b8e391cc210ec189830b1dfe3b5c75680331c720ab474f85ed06d642bc14b88090aba43d28cbc85728e511ce32f8f1b0a8a16941f184730d5a0f6c30b82731d22092c2e2858888e720ec42e883910ca169496986c11d5a15e43428f0f0e66493477f84b30876101c71c844901d211ca8cac27f086e3bfc21e8e3901d200cc8eb83e2a31312842538f0f1cc200dc063c0c724c5460e32e922c852b00cc03c80990f7e1f244288843052a45ee2ad83e8a2f34cac8029141208a441a853d0a70241453e204914f04fe38fa8a7cf8f0cbe3e6271fcf050cbe3c52717c6e1173e0fec8a78e2f09ba28ec57bc46b15ed38be5528b1506a203a471792611c7d453e893828305163aea89fc353046e483492251279fa24984784512389b605349ae84c4a21f135c1a8814d26fe131286fc6432801430e06782d0a0830344654501d8da613427f3c19919893776883840c9b97087c282854c9b4b09442ee8f989b4308f48f74d9b8f3e176c8994d8982aa4cba69bd127024134c636f93709a570a745da45138a26441a692c2bd25e9341613390c700ae0b3a085c10b0fe133a633b924a8f7b052c3de8ff099cf065c1c481c686cb1e8c1b24cc5843e1414a4991c109d5330e007803b22f132ee17182e5150532d65b18a4d165208fc16d941098572a8c16d8c1a963702ec0f34b0190a21fe4403425b81fe091433c81030fe61eb412d92c4926f24dc58d8b01126e30aa623d465290530f629f91b2926f468449b4aed86a6099a4c9c3a1235d24de4c98aed126e0b8451e4bdd8c462ae605d93e4926f24dc8ba8ab8926f2f7449b8b1a97bb2c7c4c98aed0716311c58b8509187a033c16782910f0e460c5ee8add0cba400249bccb503fa2c7c4c98aed0716311c58b8c3d019e0b3c14882d125ae1e1c49c893723060a7456e919b104220b41df833d11b2097c9c9861b0b1132d658f899315da0e2c6238b17187a033c1678291196a0a6456e4cb5a336065c41387eb01f6025c91949939326488c51e4993963e) (ReplayFast.packedGroup 6 0x2c2e2807521ae0cf402a8073180e003c01d8a9f0886111c15a83fb206a17fe2ff84ef086905de02a840900ea11c400585c521ae19a4461880f185e0cf442e83eb07b6018c1708c1d08d62ffc1fd8867084e30541aa89ef224605dc565847b181606ac2564c2f8cd20d54039803b088e14741de480f901e03b451d835914fe08ac10e8aa527e62932603c79500c601cc4f7803b029a136460382ba9187002c03a8055118600446178072918731ec238807510ba102402a83db0016094c2e29077118632d4039800f19720aec1e083a5048233ec33484470a3a0b8c1de4cfb8cd2111c28e8a7705ca302a65cd0d7065e4c1c1dc82b5053a0a64163944f042a0d4c15d866906ae0e941d3830f035e169c38d85890efe1a4c3d584f10aa532d6238885d00aa0f6c037802505360ad263dc07500aa00ec039800b185f17141aa90d6980f0e0c8a448ab874a0c72407c223044a0884552908114fd196e698811b2069164e2a9855103fe1d9c167428ba09a403c407407585160fec2c9807510ba1024334805507b6002c9958513200a411408d81bd08f201b42c6cbf1004911c6995800a8517002c2e2859308120a2c90c86691d7e0a0c6d2428ba20e11242c984090b1a19a4145865b11562e7c2a184711d6a301c75d44718cb60a0c7c28f931f3e00e42389485211d22ae204859300ea19a4617428b8b2601d42048669051609fc4558c2f80e206f423c48ab881222ac7848ee70b1a19a45cf8543180f528c23846af853a0aca1e1c8ab24c20f0a2c9c00b10ba4cac357803b056a0b1c2c949ef94760b8457546af80164cac02a86af00e6033c42e85928d5f102400586af200a4cac2e2885d00aa0f6c0378d8906ba22d4088818d03fe164a42ec24b0015164e42e800b0b8a1024357870507b64cac16785ff0b25217620490b70d5e27bc42e860100160a7499549ef8b8a002a42ec4090d5e404c0058055080e102438290050a26411435b93948d5f1dcc3b387068d4b37441f045938d521adc2c4458d8b26506c774858d1dcd132e35286af0b11130e1cc82ba87870f0c32f931c87873f4432e8fe080eb002c03a8765123901d648e8055200a01d41e1800f227e01ca1e1c075098600ec91483c30575130e02a85c5210e4014995824b07b601cc0129009046e40dc0c6407587660f6c036823b261a1d943b387690016092c9959005019e426c8ac8857269a01d2217c399085d11e623c82e505c62a0223ccaa905c2308a20dc1ff03190ef654a82e11815095e7238fbb1f4e3ef423a8591290a4bea0bbc14d09b205dc82b84c283771e7465c4075849a01541ed803b2941002e204805507b60ef49bc8c7b283638bc32e841b196a09ac1f08843107620f43e4885d1146132c01b800b00ea095c007803b1c7203a467d81bb0c1211d46178f1b0bbe112428a843484af38bca0d8d2f209a30bc74f824d0126009203ac65d081219a402a83db13de11e412b80df00da009403a80a5013238e212bc07304ae122e01d82ba88f31024334865d13de01541ed807100de095c23180248017102463d84cb077a506c08092830015095e32e8a95209a03a474f82a91c71002e00f81010022102463d84cb006e4de41de8e2f28363d4420d8cb504d609cc55b83e11076217442182450cba0f4c044866900aa01cc06f847908ea150c2a284491e36122c603932102b6407408d84911a62316c5df825504ae2e5400580cf08320b449728c2e8917040463d8037023e506c1f0883f113220e443280ff1086349c7a883e709b234a423d811b0942121c2458ead1e3e01246374d299e1e12b492683051d59132e2048c7b26f20ef4717941b1ea2106c65a826b04e62adc1f0883d114620ec42e883910ca34a43fb865d0cd201541ed8e61007a061403980df08f2150c2a28f1b09963c3c6cc81111d5a49342598131180d36667308d99094e3c7c825830d1dad36664f78147004a03340bc44cb807a0f6c08984a318e627bc603822f019a132a65ac41b081232d4748441b88124de41de8e2f0cba31eca0d8f51051609dc1418ab708363a546cc8305061e00dc41b8e811d0a20e4421883d020603fc3ed88a31c59106e32e86e7083538be717827705063a4a717cf1d04d63d4a716c1250c12182c1c4856505d9106e1f0841b224936666cc8e2d05160a0c55b8e5106223a52716cd991d22399c7aa83110c813666139827704d62adc73083111e3d2e861af8ba09a574ddc5bf82d91815201640282d705aa29da402cb7f05c22962336c79f278219b22afc76506750ef61de8d2b04ee10241398ab71b320ab474f803b18f638b48968185087639846178837100a157a716c0550076188c059829706be01ca6ccc3bd04ee34ac2048c7b26f238e401983e310861f246cc8ed71b3e0aac74f4d9981d200cc04c800100f606fc61784371e350ef6695840918f63a442c883e11072210c41d88510f9221746cc8e8508123a449bc8c7b1c5e39fc1568e2d006603a41de8099037e01ec7478437185d38be2048c7b26f23d446cf8e2d1c5e0b5c407843b185d38be748865f1c5e11e26ccc4091a563664748828b061e2ada717c545087a3a3a6cccd2b1b31367e0198d9e9b33102463d8e910b223a541f0883f11323d44373883b0f624de432f85d10ac61a7a695c409196b498463dcc7b1d0e09dc7734c7b8506)) (q (ReplayFast.packedGroup 6 0x173c48588fd12121e2c58888fb0c6614e41ed83df119e241425484110d2a018c27388ff11be301c478934911cd139e1ee83df09ae1b142738dd50dda38b448048c397e62bb44614e699cd2286c3c88a209cd31e2c3c68a149ccf286c50a893113fe173c98b4e4587be38e60a184aa9c5308c41d190ca93970e6c4e54aed81763fcc3b38231073e0f1c00e857b1ff62bb416848c397e6230c71488cf1c72391472782e51ccd28465088a1c9ccf28542828a0c9c8b2fcc4678b111c8a3f3c9308f069cc30f7c715c6b9095138a671482a91c55393e3d3906293430b944d04e4785ca2852722c3dd087e188c7218a1508da2752721c46b08de276271fcba1121d38e61ee843f0c4638be17289509c5b1c2c27b4e2b87ba0f7c27c84f7040e1dbc1674e2987ba0f7c27c84f703f637463b183cc821b0e240864a118a0a28426ccc4d9121d340e1ee83df1a05362631d91a49a531e741c893b32199349e505899f07121fb24a6c94d0a0e1424505494d929e140c4a64c2f985e251265cd25123f91b4e3699396988f0f6c1ef86c70d8a260446f89b497e72fcc1ee8c47197112be0a184ae988f2fcc3118c4707ba02ec2214c478a022c444d788f717e646ec4dd846b0452251438491a10f0227242a688890fce311a67dc3dd1973188c21f4cb58a3a26ca623c50907ba311c2214c7b87ba18ac21f85291365311e04b8ce727ce2652617c52b1365301e1ed83df17f7055c2674bf393860b9447b4bd5a7e625125aec6b127b52c463278b10966f26543868cb1136d2c461ed83dd01b6119a207c5db081d2b2e321845e8347068c27c4ab7929202ec461475587b60f7406080c30ea925a626e84d912d227d436989de911b0f6c1ef814b029a22324b4c4d9272e277a461c3dd088122364c288df13bd1d564e6875512d121761ad83c8903f0894832881f1fe120261cc8353176d1ff680281408dbf08dc3d3835920cd197e8cd92032679190632e90548c4f0b9452245f18a12087c8b645a78c824ccc55b458d8f460e64a3840758bde17c43bf400b80ea002a238c4dd02960d249094449a7c24e1a218cb9d079910060fe820b235a0f3214ac401037b1b7c9eb417985ca0b8c51740a18c52185c2c44075852a4014125805507b601d40378355037a0cc49134075a00a4cac05085c500ea0f6c877817907320d4c1259449078e0c542d281ff05e608ba216c4a10fc105e65888178877b4c6c7824179814243bc802932b0b8a4994129824b00ea102403183db02f20b1ca2782ab289216941178c470d0a1aa417986ad0d561e043d58513206a11e418a8867067a10dc2a98217077a0b9417185cf145e238c53c4179814201d49959141220e4014125817904af095c1de432f95560b84612425785ca095a17dc29917f506f614a90050142092c204805507b601bc1aa82fb06ba06f4913919508f10a5602a85c5200a4cac050824b00ea10241ed800f01a601cc9c88355045e06f42d28705052a0bee1aa913f046e1d94833429584964e448c3847884af0b8c53b423d85c23072117d0bd0b1217d416741798c52185c404412f874a07a2050c0550b8a421c932824b00ea10241ed80df00e201b49959005019e04bc05080b3213625549da80fb047a08bc01288b505361dcc3b3876f0c8a193c04a8513220e3c5437f825702f218ac14a932124322d546058c6120c231a214ac5130786092c2e28f15200a0a5419e833723e2127214ac513200a0c8499582bd07860bec19782951f223fa47f68feb20ee40547b842958cbe3d6472782951fbd0cbe171842d0ff90bee17d8e291cee0a5473442fb8cbe38ac73582951cf5095e3148808845f4cac05993b512aa092c2e2900500ea08bc289886705f62d7412b42fb88621b6434393cb066d095e11785130892401403a932b08e2456415580cf016603ec11e909b07b6092c2e2807101be102419782fb04ae169c2c6900484af40d412b8b9f0b1b0d5c38242fba266461c3b2876305f61a4a197d005045e01d4995847122b20aac03680cf230202cc07d823d276a255484d83db00aa092c93285c5210e02840978071081216340888317065e0d5c2d38627101e44cc8c3865b8ec61a4a313c5c504960f6c313858925b21a4a2d3c2e327a638fc14192611fb91636178811c845f01d4995847122b20aac00f83db00aa092c2e289fd023608bc4338f15063908be12580752656401409791070dbe08ba238d32b049601d409787730c9e441c117c629163902860cf822f042a03ec0509008878713bc2974177886e12c2097c5ef0bea4562086c7870a12400203ac05507b62174238817700da16342388177019e01c403a885d08120154911810d028222341689401053a1dcc32d8b1d06ce1adc2d3410d80ea171486b835700aa421c0bb930720ee11c4911810d019e0ee442e84090cd20f6c059895501f6043c15a82bb023a08f414e830f074e169c3d586890b11044e4338512821f0b2415a410d82ee01b4238885d00aa0f6c2c6813108e205dc067806d00e20ee403a885d00aa0f6c0bc8113021a043c097830d057603cc96d939d0a260b420bcc02502f2051a0bbc17708120f0a407d3f5101e2cdc1c58bf2901f0e145ea417780ea05dc0c2805521c105de03a800b0b8a435c1a984090cd201d400585c521ae01546178177154a0d54204866914fe) (ReplayFast.packedGroup 6 0x12fc15b89bb0dda0e2441487f5119a130410d88f7016650b422086030a021cea260c6ed038227143c184e7097e03844b183b1188e0adc4dd8829112e208c92082e90ec2065c26a83dd07be1f3c0a48519136a053c4c084c1136e143c27b876d22120cea260c0e112c60ec40e089c5188e1e0c27384bf056e26ec41487610dda065c26a87cf0a3226d444a882b07b6141c27591c91366130428e8fe4905314d429c89b725aa26ba376c6ed042e0adc4dd91ef13651bb627383df07ba265465889b7033207044e28783188e03844b183b1097e14d43b082b7137613543e78519136a053448c864b136514660a4885c89cf0f741ef870f166d0ade25f81c1138a1e0c62380e112c60ec41ee83df0a66087c28482b70a96221c447889517a22cda25fc0e112c60f6c1ee862d0c7a117c4d742b789ae13744da8c071231070626a80e112c60ec40e089bb0a661e1c10f85090da626d415b89b703321c3427391c90a3226bc31e8895096e12fc81784ea8a3303841ed83dd27fe102c2ed8ff689cf1b4c4da80e112c60ec49e8814d029e24644c086d5221251a226ac0e112c60f6c1ee80c1019223dc9ff89ae856f26cc1ef85151c5507060e089c3056e517c47b44018a3a398215bc0e11ff1070665a8cfa832b0f6c1ee8aca81c3070407081952446272415b89950e1e251426a840113862c444d78c3f016626ec23490550be20a4430182b4856f03840ca81c1244613544e484011386251458889af07be0f7465889b705320e4c61f80b313760adc10f84690c06485226ac0e1032a070491189c9128a0e0c1c489950532103e05982b0880307040708195244627244a28401071245144ca4401832a03840e09223128a10044dd821f22aa0a444e480cf07ba0f7c6cd89c52242246483288871042103c8cd89b719622652207c21f20ca222445485090f0e0f748ab8097197110063228c4886b725345088956838318aca2c80e0832b45d4070cbf306b603840ca832109ce2c4400e857b038242049b78947129e11ac1339023080207fc376890e8803058c1ed936b21ba103c4a941c189ce070471784e7073651fc0b18321162200742bd83db07be427486091171cd20cf43b28267080213547338e4305ca4dac51041c189ce38fc0e082e5126506560708bf306b6139c0ca8b1107b60f7c28c88df06a620241728951140251fc1cd90d100ca053451090a30f02136c1a88a151c86464228cc93f04620e6c17291af131106565f980e1032a24fc48a81c187360d7c860419597e60d4c070835b09ce0654487823725f238ba0cac41117e503865f9835b09ce140428c882901c2467c58883db07be42040ca89dd134e263450e80c3075a065c46f880908d6281c51187910381065658881951306202417289d8832b065484083991186261c4048e4691870e24387821b08d617c48d290550c06222414887e7056e223604b8ce6832b467c4be880913410386414919f09ce086c2808b11003a15ec1ee83df06420ebc0a58399210222340708997133e14e4061846b234a221c3dc81950332267427f87630ede0f341338b9c81c3052c1d7821b0a022c440cb8389118627543c388f32052038483848f389ba13644ed86d313a1230e0cb814b075e086c29c80c30f7207e43f2882719ce466c04b8291056122361cc821b13ba269c50e85390186065c23586991126424c9898a23123e2892414c4e7162220a40618ba1123520a6588888d233e139c10d850110522e8449d8915122e1c3c1c48197073242044048353079224c4499876523be424a414cb11111a467c41481971742245a446c3db07be14dc29c891b17f62742414cb111052224c5d0891b12764204544893090530ebc190919f0436161400e85730b0215ec1ed83df10521f3c0a4814f04ce22345d08917124a466c26a82910ee60b32446c93b180e281a42ec3db07be133a385c2370ddb0d7c97c46df87ba110a28ccbf31c9e2fcc6a6919f06b6148c27385011622146429489eb139a030c09f89e313e62664446896903321e441d6902889cf139c840890489cf139c727890889cf139c474821f162223ec28086330f2211a42a6888f0dda242c3d18b1111f614e41ed83df233e23cc1d686df112a1b0c1cc885d079a23c40fe86cb09aa23fa376c7910a02139c474821f162223ec234854d111e18cc29c83db07be467c47983ad0dbe225436386c511e2237c47f46df87ba0f7c385870f0e222434480879d07424ecc27f452d83f60f2a273cb1111f614e428083dd07be104447883af28fe242c3c686c726de2424319846909ce221c3fa870b19ea2404386852d1219139e3c693130a92239c26b8c0711fd104611889ca86b72fcc46184110f4e3fcc27388e906a60d6c485841109ce1b7c473835107b60f7c46f88ff029a420448284d70f1a2c4447d83dd25f207ec27c89010a0a06647c58f8d1af6115481444e791e2139c1ad890b0822426468188e912020e7484089050f1a1e9c8d7911503fe239c81184dd04a648ac49344e791e20d6c4858411210224143d3890d073246c48d7911511d2085c0ff88e720ca408c4458253103648721adc36108220d6c00e857b25f207fc133902286b71e9c32283b90b0a16041ad86d520d221740fd81fd03fe080c27c84fd22861dfc1ce83730e4910462088e6111f91046341890b1212))) (q (q (ReplayFast.packedGroup 6 0x25ac1b2870d0f0e48f41d8863d01922494443889308ae21e43dc87f50d3213ac02585b10cf61b3442583f888cf136423387a709da445449c44ed87b61352233c4d909d2087c0cc867d0a66030c37683651276244c38687870c7a13b423384568ddb087c0cc8979144239a451283b10c7a1c3422784b9198919f61ed847712721536038840c89d311a423584e909b214cc8db8a2106ca24ca299c90b06ca239a274ca01236e23fa0fac3db03ea2814503801d089b11a426a8a00803b0e2c3ca821f033243f42a6811f111243b44548695003907d63ca83ab043e066429a83db07be13641a1832503ea119c7d984b909d21ee422691f288cf1d7422591f283eb0c941ed83df03ea11542748fb286870e2c512893b0d7204f41b1831e83eb07d43ca83ab043e066429a83db064a113422a887f04fe3b2a0e3c19907a20f6c50d89ff11ca28743868343075608741c5832508ce1fac41591c9038a071c2758455005e04147658fa1018a20e4558446787161e2446a873b0c060aea227c53503f21fc444a887b0dd9113619283db07be112c226844f1f6607e425b889486871c340cc853507b60384058897106ca0ec431e80c91262053410c92690fe221ec27584b7112a1e1420585db14290c961ed83dd07be3ec425a8fb6829300541ed83dd07be237c9cb84cf0da6301c36187650eda1dcc0a4820503fa082c27f84670a4e14cc192881d103220b433e8939141e276c3de895304320664934897901c24cf4512852906851ef63698c0712721ef42928a1a8f7b14ac4b4467d802a0f6c1ef88df0da6301c9cb8765099e07f429387bd09ba248c33e852b121d19f660384dd12460f6c1ef84cf04160f749cb877308ce246c102876d09fe24a436181490a660c9440c882d103a087c0cc92690a5219f448947bd802a1ef49cb86c307b60f7c46f86d3180e1d9426781fd0a4e05242998325103220b440e820b07ba1dcc23382050eda13fc4988a0b13aa27ac295894f0a5208640cc867d24d225c23ded3970eca0f6c1ef9341099d1d5684e80b08cfb038499e9335070a46044d3453387b60f7c60386d311be24544c584dd130a14744c34527867a14ca1a1c3db07be133c10283dd272e1db427f820b0eca301c36988df130a27d449189e3075e25a429a89eb0a4e48ec4a488fd043206643aa87bc83bb14a4503402387ba0f7c8808023018f266c65889fa804708740cc81c4803b1c343c48738802b16142b985810af6031c42e81dd002a008c183830d027a00744928269068619f413f8eb08cfb031c42e81dd00460c3400e80150b0215ec09e85730b0a2494134830707be19f47518e3d1ed2205e0188ce88cfb166c40b86770d3e420c457800325850d0e1ef8f631eba38ec7b080330cf909a626e851d13fd007642e80c703ba0054280813d061a0c1c08f86d3003a254c48784dd0a3a253a00ec6d307b60f7c46f88c3003a4984750401d803a15ec1a183bb071a0e74070826911761ba4758826d1e4d230e36983db07be237c7ae8f6d06861ba41c6839d117724e451289a304324e92011c30700451d7643c8537096a12f43ae4023861a22ec1ed8817096a3a947af8f6f00721ba433e4015804600541ed83df028e0c1c60389df1176230c25a92611d51230e9308ea491770f6c1ef8f69096a3d9a42ec0c7070643b442e831b067a0e941d38393073225244fb89990162087446592032481218684080b090bb43b44308923074e0c042c2802310ba0f6c1ee83df11be05544ef818d03f608d411c8237045a23f44f580b10a5e0b9c26b84ff13e627d42ed90b690c325a44f583db07be21844fa84db13be4e5c2678765268121864b489eb0602161401192430daa21761c982fe818f0c4c06341f182da0f9a063c30f0612031c751827f1eb9031e40b81f1018e39b413f8e52818f49840638ea0902f0f7c754827f1ec11cce01c859f102e1cca427c27f04e63a32414c6d506691f3e31186828f7f112c97d884f19e11d8609e84ac8dbf0b8c4f94549a2a21a7a299c3cb068511de3d19090800b11dc93083db1de60f7477e8f05089611dc00280df016638dc019807b01321efc3e48845108645ec20f400587b63bcc1ee8efd1e0a112c23b853311f6152432986231e2e165c2f18609113e229c4228841000a0fa22a4c3db1de60f7477e8f050896276472189d521020b9c058453387b60f74588819508be11843b381ff244a3fda23bcee508ee0eec070910909cf09ac7a2447784fe02c41ef8fd707ba3f2c1ed8fc3285e00742b9857b1f020a0c13582e305c23f747a290d72212333c190835506ae2c447b590dd21e2217c40a8fcd234245d4430844b08ee251c83089dc89831e8c1e444bfa65209ac70244af8b2e182482388ba856f1db43b1870283db1e5ca1840b1816231ec4e441c180e250ba0d1c3db07ba4ffa058c1c1128a02ec05886030dbd02c615b89bb0f0e07044a284e701c2258c1d884bf016213040d189b70a0626cc2998c47138a1b4c4da84af0e6a2354447882b0a9a15240f686ed896e13aa257c9b3098207044a283df0d2a12ba299c7870a660f7c3fa88cd0e6a1a5425444c1838230ba058c4c113860adc4dd81c1128a0f740ca89af08d623dc05885198c46110a26ac5db0815130632980e128710ade5ea81c189ce03844b183b107ba07044e28c470f06) (ReplayFast.packedGroup 6 0x3d4a31814881eb0e5c063804b09b6420428e80b113e60b9c0e240c78da60f6c9cb87730eca005421e840b0cd61a0a025c04b0a52277a025c0150166012c05880f513fe042c4ef8a070f0e031c4a5821f01c225ac00a80970a0216142b985810af623fc06082df0a2a28040ca89fb0f4e27440cc911508d62494564816b2015042e0258399016103d60258860818f031c00a81d703b6077c02580e112d602c42c285730b0215ec4ff89df21da03d450284dd124a4b3c1af87a7031e280403882df11fd03d61ed87a30796034637d840a818f00540ef87550097012c06380d1064a0b7416d40d181a2281c07a852313fd03d60688a07009614a416e40d19296031c2c0857b0ae6161402589250446005404b83db07be0e2c08589ff05ba03d435c89d1095a047c22681c8818f012c06889de8097031c11c85590382280402588fe818f277c4ff8795045614041ee83df027a08dc8768a050d2a1af4503834d0a56252c1c58cab0e1e1c3406343d192d2248a16ec5430686277a134d21707c503462c285730b0215ec49282691409005600a83dd0a3100561ed801505ba102a011c38307160d94058401d87560ec40708970802b0344011801505d214041ed83dd142a135c26c89f3144224cc294852b0a2a0d745118951141a26243c3821f03321c341d7814f088610343018071121200742008e42803b1c3410f84d909ae12cc00e916d01c202c41c1846709d50b7606882dd07a20b644b843d185c6038216ec023002a0ba426b84d905ba0f4420ec2e705be038405889131a3a25e21e8c79109b2135c29b850107b60f74473890b11fa0d74294852b0a2a23c448688e912020ebc0a786cb043e1c340cc83d111f61006230845f017a18b422743d18f2211a431983d085bb172401184d901a214041ed83dd0346103422180710c060d0c48d82dd043e0d62068c02301a210040a483968803136c28e8922838f0f6c0e343978a3a27d20e3c75f038d008e1cb802287a322544478dca872f301c1ed83df099e10349da90dc86b311a43198660836b25a44f54149a8be07d2068d3890af60f6c1ee844328c642ac205404b85ce0b7c068402393be06d40a4804b070614042c285730b0215ec1ef839901621ae419284ad1296047c09e8023124a1f9c417914683bb04f41af83148097012c0dac1b51409012e295894b002a140402580b103ba0ba41c583df0d7212b418b811f067a008c8df933c829310044ff404b88ee0d940fa40158292012c00a894b0a56277a16dc52513fd0056025801505b6041c16e8359129e08dc26b895286b3005402582db0a56041a16ec52b1b32253a083c2dd020d0d0e4f584d912450c960a186b921d90b7626b89ea85b714742928948846f0f7c35c8760846b1a0c20541c587b6248c2a688fc8097012c0dac6e107b60f7420587cf08850346070896a8097052402580d1021714744ef40d1809606c400a80d1021606d40588385071602c40e28a25072e43920e2c99913ee1c6435990eb0dbd06d6851836113e9042e28e804a81a3005406883df021612d49308ed082170f6c9308eca80970054025810787b627d44f5896912460d94058840b081a176c03889f305ce23f2025c1490a020f741ef804b020e27fc4fd821f1962145c4cd8a070e1e49043c38389274a208408f88cd21da1a5439c41078096005411a810707be042c25a8e3524c23932085c3db1c924984718410787b60f741ef8107021606d49308fc9096a3efa0dac3db07ba0f7c77684b51df5042e0dc83db021612d40da84a71cb2498473a41b5896a0f6c0da8edd102e3f120dac07b07b600cc1f18839108a10842ad8565210646f477b410b87b60f7c0e284a702163bc49308fc0821701ec0dc81b5043e14dc1ef84bb097a042c3c38237006649841f18f111072420c42292ac846f01ec1ef8ee31b223f64018872b1122492c3fc8565108a4964211410b87be042c7718fd9006216743518890821701ec29b83d107be00cc1f18839107e211444c8421083a156c2b2856907de115434d87ad1b9e042a0e2c1b907be39e49308e5c820f0f6c1ef832500f6034401983e3107220fc42288651132108420e855b0aca179c2f581071f66112c7dc4107843e14dc28084b5096e12046c18105020e071473987e5094e1fd47da87870d3503461ed83df01a108d628a8a0a81a33e9425a8fa08097005402580d114362754588897108ae0d94058819505ba2852068c04b0332052400a823701a2274407ac3db07ba03d49ff88fe81eb0b9c0ca8a0081a300540a48199009608dc26c835901a20b6c48d8965068623ec11a807101e90d0e1738d9b13b10b6e58881a311de0b9c0ca897481a313641ef82db09720d0c35884ad09d214cc068813d11cd14ce1ed83dd08c113a609e891a897313641ed83dd097202f4230891b0a9a23ea25cc4b9064a1e541d5821f033214d416e87f10f721f9c44392cb278a372c03d802f01321f0423a44b987b60f7c25c84bd1f650d664ed81a31622242c16d8978846f087c1ed83dd01c202c427484d909d624e44bc89db034608dc1d8853301820d646eb83ca86b30cf41ac9201131513ae1b28457123513a60588a0513a20d9422bc1a303eb0f6c0e3d0dd0819012e0cc85350292005428085850ae616042bd8529038e087c0fa80e1016213a42338a05140e)) (q (ReplayFast.packedGroup 6 0x5260b9814885cf093c125824d06f60de43b6915283bb07f41e5414983ba052412582e70d0237ea1adc603012e0ae20eec01b002601cc1b281dc829309340a442e7a8fe0b9a0eec24f06be35340ee879a85cf093c1b08365062a0c5c35c8c8e8467161c12785750b06092c2be8d3104660d541ab892c8467093c1258d310b0e15d42c1857d21ee20a449640e381c6092c126905b01c60c9498c82e704660d6c483846b13ad08ce071824d04960b2c0ff93790d0248bc07193190466241c17089be8467038c98c82e304650b9e071931905ce284c172890286b70b9c071832507020d6c481438185ce038c192846f08da274a1adc46911f10d0e2878434864b036c327860685cf038c598824b049a0b2c0ff87ca83c714ac0a184b081c7078c31193eb016623ac07182e112bd0b7e2ed866485bb02eca0e41e381c6257c171897281c7038c4bd83a102e3093431582b281c705c416f893d073e08c48d789730f0a038c16e895b0e1e0c9439b88d3174224440b988eb04420b9c0f1895928fe25dc0ed84dd12ce41644b74325849a180c05d82b885bf0e6416f42e783c625645d0834512210b7e16e895b0e1e05c4126817305664274475860312de44e4311897283c70d4c127824b066a0ccc3b281e282e30b7c19e8383049e0d841af835312b20b9c4bd8171023e0c7435e896685cf0b7c1af891106c225dc1c182dd12b6093c00d824d00260e2449e823102e646bc475807312e61a0403285cf1c160dac70642df87060b744ad824f062e0c5416f897b071224f4a3f814313cd0b7e35e8e291a9a323a071c24f0d2a038c1c18317067a038c1c18695049e0c741b0835f06a6047c4ac81719222052c4bb838305ba256c00d824d002605cc475807300ca05c43ee88191fe248741b5826b1bd905ce126840e82e30884032817081c7038c49e8695049e0e6c18e814312cd038e34a824f02e625ec16f8911073a0c5c18e833d06a6047c4ac814b236a244416e895b0036004c475807300ca328c07142df82e635344bd41738d2a093c0b9836105bd05ce34a824f12ce05cc488813d06be0c6a0b9c1730a1242044b742df87320c5a0b9c97707320d4410c82dd12b6093c18b831d06a6047c0b98959018225bc0a587e90f521f7c0b88065247623aa16ec24f049a0e3416dc37903f637441bd41b59e7a3b6c1378e1e835b06b40da41738a12087c08f824d061a05cc44982db12be4cec41987eb018235e44ad8d3512d90b6e10f836106be25dc832891082e7087c41a87e3267a257c1a9836106be25644bb8911029613740b942938c920b4a11bc21f0a1250ca11ac2192482142441393a5111e05b409742238eda1d941c6852d06f907d61d2831e824f001409341db8d8e052c3ef881b118205cc7f886f1023e48c20e4c5bb21ad071e01b859b22250716a3e886b0989070610f821d043629f20dac24f049a1c8c1c041a38a121cea0bcc17913dd06563cf8d3e8293188c15941378f462472097c7870a95008e29c8022821718ac72041078f32472a07ac865249903861a7933c818f1e9433540c1871243fa025d2611bf1008e31e8292803b050c00ac0bb025d001600283db07ba0f7c00a801d11be4e5c26786d3180e1d943b681fd0aae13dc01183d1095212ac02586bd06260c441ad852701633e0c9308ec080970f7c00a8023003a301c71c83d080470f6c1ef801d099e07f400a93970eca155c6038931036a12a401186bd1439008e00a83df003a301c1ed84cf03fa4e5c3b2855712621b4c50d81b5095212ac185811f0d2a0f743b684f7040a1c9c3c18e4506b6253c189821906fa349a00ec01d002a524400e804b004627aa025c01507be0302011c0c7003a00541ef84d7004603044fa40238096007401182371291008e00e801501c20e0c011836501620e14083879701ea266435987190e9d041e00e823713ed0386070801507be041c25486950956047c09b850503324b243f388890216087c1ed814909aa288a0a4d493212611a448681a313b904de282821f0f0e1fb2083c0c70a86005408383dd087e0abc220410b818e007400a83db07be03d41b181ed1a9a1b540588985067e3e5c25a8f8a81eb00545ae40e181c2007400a83dd07be12a44f184f706c60ada070c0c70a86007400a823713c613e40fd820502ca041a063c01d002a0f7c4ef80c1827a12aa025c01d009600540d88ab6809700541ef81370955007600a801d0096030472289de8183005400e804b13fe233c05885810af615cc2c2892507ba0f7c4a580c1095212ac7308a050d7a0c44189830b069e281c1c58f731eea3d6c7bd8eb30e663de2060c01d13be012e00a804b1cc2505c1a1404b81c20524085401d802a0b7400e8e610181007600a82dd0b0a15cc2c0857b124a13747308a04802b03d400e80150096285408581630dc2070420e89048097005400e80c70096135c0ca89f3046e28820cac015003a0f6c20586831a3a0b8c058401583ea02cc00a401d81ea031c025801d09da0304070c93109b6286a060c4d709b224e200ec3db09aa0704063804b038a0b84070801d09ae0b5c4bc401d81ea031c02585370a02007450d89710d8a03040ca89eb13aa14a429585150c7a28744a78a0b0f061c3410d91c91129071607a80c70096241426b890a81eb03d40a4d389038d042e1ed823481eb) (ReplayFast.packedGroup 6 0x40c46d640a58f8214fc052825304961bb4280877d0ee21da429e840f09621f342bd94650d7e1ab400c90f109f21c24132440f8dda02942808311026204f436985790a7e150488387790426080c20690ef081e45ba3e0c53f0a82029488386ed0ed21dd435c86ff06ae1efe0e4840c8f2b16ac67f4761a4c23292092c0371a6d029637680a50a0214fc29e87610f9a04043ca8cd11a0e00dc41b88430fb60c3c95981248f2b49841358d408ec30c44052473b896a1eea07eccef1a66342c6838cbd1a3634841f284b51519029637685010426080c3b0873b01f603f4052806909521b4c2c385328e771cec3b087950a021de4109853d0a820b443df803d030a01cc00b87e10ed2080c14b82af07991efe3df83eb08191cee39d85db0ec21efc1f586ed0a02083c10187750952103488e818506760d9c18691ae8f7f1efc685826b1a851efe39d84090f7e341c943826f19491efe39d840924c233bc13a8c988f7b04c401247a99b164a546aa47958f2a140437684470da615fc671479b8cee19e43a5c74b1a351e56280843e8ec31bb428084b08ebb14fc29e8d61206236e23aac53f0a7a35a48188dcc8e97447467b473b934a09dc3fb4737820635aa376c75d28ca1fdc3a586ed0e6e1cec375827119f91cee3ae873728ca083c3fb82130406082413d8d7682d335dc657816919c91bb6376853b0a7a2d5a39bc73b0e6e14043b887690ea91d7e1a68bc08ebb1d7439b862b0e761cdc2808447087e338c35986a68ebb1cdc3b4861f0ef219aa3aac30f24b91d3e0b5816d19411a8e3518c2c84fb094c64d827d19311d2e39d86b30e6d1d1e6b08d630896357a39dc7690ee2140439b862b0e951cde37692970dda14ec29e873716a22d4a39bc53b0a7a14242838c588e6711ac5fb472b80d60092391c4d718d51bb61d286ec8e37359425a8d5e8ddb1404101820916351b7e10782030df60632369c4b120fa12a2368c6770cf21b366c9911d1ab91ade56a8aad070e2aba111c4b90a7107761a9822327ba0cdc3b181dc8d4711ac2368c608d3700ec8e64683827a36c2310c6b70d52108a275c79909d5049e1d2812689d71884275866a8cfb4cac8fc46478c8e176c33dc66515f2135c579466589b24a92330c52900b9191e61a8af50bb649c231ec0d501b204b2303c10508fd17ae2cd872f0f66423a2f3c7a52269162605783990b12038a2e0c717265916f628e84b08b5f136c9be45898b120b5447a458985ae038a2c2c44d0315017690d8a0280b3017402c45838bb2175421145818f22456a2bec48909510626116818903c115ee12990d30b7651922bac30b066d15ce06c802487f306641c5913d03de22040b690fa83df066489e81ef26790fd638683f907ea16bc225889710f645922b4d28107ed0dde2968377035d0b1631e82c4825f1c3428187f5110e04ba2adc50d0aae07f488f454d8b76092c2d186f92056520c2fe8422845f16f42e04005800a08ba265c0050995028600280a08a7300148b04537800a2e12299c00513f906ae00281aa8a5b001438d4527800a220a292c0050e8d148e0029472833f00140cf451b800a1b4228bc0052315142e002946c89f300148c344f7800a3d32276c00516e913ae002940c89d3001432344d5800a4baa262c00525c512f600288b4819b001406644bb800a489a054c005015104ce0028132825b001409644b9800a42f225bc005217d02b600280ac8903001487c4477800a2ed2233c0052111115e002906a889f0014804444d800a401a0afc00502bd00960028024884700142c444218cba34ba20ecdd91b86365c6dd865d27dd02564aa8094881f0014036919701f5100644c87d721510f7e33c924a87bb00bc81642df8f3e0b7a1edc0af0b0e0084186830f131d06860d0844285cf087c17342dd8ae20b72161c78d05850f462cb87be8467161c11943a18f424d6a1cfc7a70e110e6e29d850a872f1e54a214089811236321c0c0891a290da600282bd01c6442a024c53500910d161d790a081370d1404d435b8452402a173c787226d0b762bc93d885870d249ba42338db240ca0edc21920c906c606c9404835b450499c41a1888e146c21a41738692076c44541718b924a7a057c171015d0526363814b076214d40cd81f9214220741618326815f05240718173035a0684a0e81b1128202bc16b88f48363052420a80e304960b6416b89bf11ea41044d581b11d0a0a046ff800b1e66112c79b41b181c6093415f826b1d2d06b60d6814903420b744a141ad82e605240d68197034226420d6c14902e606c44a081ad05ce09341b488d5034226444dc835b0e1e1e1c10f85090fce068c44486030a960ae4071824b046625fc12a8f3508723ce21adc24d132226e4387878724660d6c0d143698fd605240b981b1128206b4173824d034226e4a14923285cf05241738365834226fc07182bd28990b9e3d2814903424d6c4d841ad8292271c0d0c2d501c505ce0a480e302e60b544e34173849e09341bc81a10292038c0d68149049a05cc1c582b101c60b5c05988f482e7052407182e704aa05ca173c2e701c60b544bf41738292093c12683790342038c0b981ad85aa250a0b9c24b1d0a0934791836902e63cec0d68f39086e3cd47988b01215d06b6127824d06f207ec1bd8763035a140428485070aae28220b9c24d0fb1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341a014cc991a42000c0fb811f005234b488e87e51a7100a664c80451a4205bc6838029023e346c1368105289609e43e8855d05064b0a0a1c745251d03d600181f728963704696911d1b8e30ac6b140c5800610e40fb4045808a32bc690840d07d609bc9574045808a02063b08c9880cf19fc17640458f9e09f40a18045000607dc3b8820f0ed214ec29f82030a7a01740c58135061a0c442978d39050e09bc3a6861f0c4a1fdc8788d4e808b1f3c0a180f50fd209f43f1853f008a2c2c0b587ec808b09f43f1800303ee1dc429d82090a7a150419182811a7233446838d2d0d7a0c3c182816b257e0f4c141826d163e34041be8cf715f22c4c58b893507ce01143e887d30f0e2fb456e836b0b2e1eb406287b703361cd420c80670102235a07ac7cf028603d426d857b0a761f8c26b892b0a7a2c3c2a08af5125e1b1400181f70ee2082419187371a7233446838d2d0d7a0c3c18292bf050609b458c8d0106fa33dc1f380450fa21f4c3c18adb06d616443d680c50f6e066c377841900ce02044634737800607dc39b8d2d04de49843be457b800607dc2d683111ba634e425a857a81eb1f8c29d853f01ea2c1c0b587e90fdb33449308cda81eb13743f1800303ee1fa419187ed1a7234b41828d1b04da33dc07a87d08fdb000c0fb87710ed214fc10182090e6e34b435e830f060a2c341be8ad90fda0e1c1e68ae48fdb36046c28cd90b3e512a39bcda719d612b42cf83e7223a1cda3f4c3111a7249846d347e3841e080c9df477d9b2612d494341438d2a1f3c13e800303ee1dc43b4853b0a7a1df41868143026a04f4297874d0c3e18949b682a5881a16e42ee41438f9e1df4181830d023e0a9413e853b0a7e01740a182810fb233dc6838d01021200b4a3090830b3620e441f86e70dca03fc432889905da4b049268811038a135c55a477d8fc61a5413e820f0a7614fc101818b0ef91f963f28cf68fc7000c0fb85ad0fc60a043f2ccd11a0e05ac61547e3a23a0a0467b47d78ae21772152c27d041e14fc101853d0aba19c43cd86790cee1f8c0c587e502d609bc152849f02020f9c36842a59aca352418083290ed2080c1e6836684fb1dc43b482090eea0d5c13e86950fae1bfc338879b0cf219dc2ea826f0fd235946a4824f0602333c96e858300320a9417f47e98a7e14f488e849f288a34ea3f2c53f0a7a32023f1c00303ee16b41818d6484fb09f437d82811a7109f63fb827d25311f5e37087d68fb3000c0fb8d1b0b5a33423ebd43f0502341a3e7ccfd24c235b23e5c0bb0a5d184e309866a8f8344746a847bf87a60f546c3477d895a0172376cd5d1a1235022bdccb704de4752073c0531a11019e022806701ce345a2a4d11d1ad511fe51c8a3509ae28f2152c2a506fd0a0e68d84b518b90296a32827b0fed000e00187f70506029467e80030fee09ec0019464881f35b41078775066e35740e48cdf10bd0c8e1918037005a324a191ccdb00523292136cd1b251a3342001c26d0812000c2bd832318ba09e464c432384da10242bd92610f7d09b619186ed0a0214fc29e877d000615ec052820f0eea0cdc685826d050a350c0e48ca68647000c2bd86ed0a0214fc29e87cd020200640b48d8719ba1d3c6d741698a7e150436940038af61bb40528501041e14fc10187750a7a000c88e833708fe06343e6801902d2152466d8d5d02da103c19194891a8115260b4853f0dda140429e847f0f9a04042bd85490e9e3342207c53b0a7e2b3c20793c715a51d3e0b68575806e32222a4c1690a7e1bb4280853d08fe1f34080820f014a1dd4001911d066e15ec2cf826d050a07c466981c9192505a629f86ed0a0214f423f87cd0202029410787750006447419b857b1b2e339401b83e310861f6c09181690392213a23fc57b08fe09fc690447f800641f4338903b0af6152423f827f1a7115260018775014a1da481d8703041e447419b83eb0af635746d386e9081a15ec29d8d8f039215146a08323179111fe374859b0a91000e0018d2124c2365a001c6ed0a0212ac25480a5041e1dd42ba86ed0a0212ac254857b000611fc18581c90e9e346c6838cf719324b04016927e8e9f1d3c1428cac8e9f1d3c3dfc28519491d3e03e883910ca4b041428c9c88ff35246778d41061601f469d883910ca4b02001c00308fe1cec3a7471b80fa346a23fc26d1a41000e3768501095212ac3d788390006365c03e8d2080071ebc41c884b10d20c2c1f587bf0e3635746b283e107c61574001847e8f7f212c43492c10e9f09b468d457b814a084c1078203041235dc3a787c11ab61efc69e857b09f235d22bdc0a50f7e34f43a7857b1ada40ec83e8d7f0afe166c1f0883910861ebc3e48d7307ae35c494a8ce31aa6367c66047bf814a1f041078775066e1d3c1f587be8f8315ec37685010a7e14f43bed031061612a23a7c0a5208635bc2048275194115ee37680a50a0214fc29e85410f9a00642bd8d6f0da716e4203457b814a1bb46b682090426083c1018d7719ae20dc42187db10721ebc28084ab223a1dd419b853f0a7a1f3400f8101006e1de43b4853b0a8215ec0e48d730fc234f42a283d705a235c494a843b1aa635f433582bf0cba2e8a2bdc0a50412084c10782031aee1d3c09144f9896a1cec936924c881f029437687690eea4ec20b4c213041e080c104816884cb) (ReplayFast.packedGroup 6 0x14ec628800303ee1dc410182090a7a1a54359852f18ae51fc91e87870e1a301444488a90e720e0c1c38be1017607cc90440f780521da43ba86b9014b1c0c37f8357039200c46e38d470b361eec82983e0809b00c401487690a7e1dd429e8081160a013494d8c4f10721ae43d787030dfe1eec1ab81c91a8d020600181f7041e14ec10187750a7a452c21983630a5e04d40c6404d8a7e14f429d8c6d00061da43ba8225189e1ae437f81950b920d6463740458a7614fc2a080f7186900c60188d96808705348c794328063010c6d386d100520294018816300d601146c381690fee163c373869f10c61392022c04d0062058c05280431b4e1b443b487750102139443b886f0fb622c434e8d9d02c60114001820f0a7614fc101853d18ea31fc09e84b519b6063419e835f024207bc60f408182c601140218da70052000c0fb86e91ada06142568cdb1b1e11ec22586cd1b16040c21b80c51b460204663404d805200c403880a5008a083c29d82030a822a2c09e818d06be0b845fe4031814a010c3b4853b0a7e1dd42a08031186a2bd426d8c450e0606541b08db3188500c66c780a50086369c3688029000607dc3b4853b0a7a00c49438d87048a4a7402a81690b5207ac3fb858f0dce286434f8c7f115e22c43f987b1082e1e546c58659086e368a018c0a50086369c368800303ee112c2288d8b252a10dc0628d551b46331c12385950bca048c372800303ee011429f853b0086369c36882470b2a1794091852b0dd235b4371807907d6323429881430d421cc43948d810fea0c341cc882d1a0e336c5b288cb0062013460941438bca22bc459885111464bd416c860882470f5434f88af116e1fcc43a83ed09bd02960218da70da200a400181f70ed21dd405286e10dfe10246c38d8f024611a42258d8b252a10dc6aa8da30b2a17941d4412380521da402187750dfe10246c387030dc2369c368835703923504953884b11321a7c2ce8d06814b0114014800303ee083c101853d0a82029420487bf1b0e363c2a3812300e2050c0b284d7096a310409e818d0a5614a419e835f169e31340f78c0082cb01140218da7000607dc29f853d0a8230e461986e90a5614a409e8d6d169230ec256835f08f607bc5fc41438086369c3688c8d000607dc29f85310a7a11a4235844b1b164a5421b80c51aaa368c66382470b2a1794304889f114e229442887af0fe61f1c44c90bb0b620fc41f680010d42065c1fa8a9a8247363c00181f70ef21da429d853f01ee11a42258b9f23a6362a07bc53f0a8219ea052c0431b4e1b4429f85410fee163c373869f11621ec43ca80a501ee199457c40f788d2363a052c0431b4e163c37386d10d3e22c43d887950ca600a429d854100e22a3c6c740458086369c36880290ed214ec29f8775008a1fdc37f858f0dce017434f88b100e21ec47ff82e50f2901166c780290812361c3df80431b4e1b4400181f70a7614fc022844b1b164a5421b8d551b46091c2f2859501ee029402e921b06ae1a7c0e488af1a8216cc3f940f78086369c01487690eea35b438186e924e902960218da7000607dc6c380450896362c21b8da30b2a031466392951aaa01e42f28247005214ec29f818519b601c4017804d15223142026cd870f7e010c6d386d1096a0fb41f787b50d99011601487690a7614fc3ba8541185230b426c84d715e2367493a40438052000c0fb820f0a7e080c2a08d2d1b26010c66380c51b16011402680a50812361c6cb84b5031a129c9548d8e814b01340528d6c809b341c50f80291b2e01140c28cdb1a0e058c00181f71a5a364c08291e30fa221942048d8725820c146ae40458086331c0628d8b000607dc6968d93005214ec29f85411b2e01140f68409009a361c6c784b50896199461a4045808a1bec0f640459b2e35b400181f70a7614fc022805d094e336c0b681ed009b010c66380c51b16000c0fb8d2d1b2600a429f85410812361c95c8d8e808b010c663800303ee14ec29e86b90d661f2a021c0f70d72010c07b8d97000607dc2538d2d1b2600a40f684091b0e12d4022830f19b6025c29d853f040608240f08d8103722acc5af84dd16b5011607b8d97000607dc6968d930a8200a40f684091b0e12d429f853b0086363c2538cdb005e01146b6816d24c62c1c57987d508d61f0c04c4043800607dc6968d9301ee129c66d8105005e01141ec820f0406058c0c681230fa2341c43282430f5a287c0218d97000607dc6968d93005210246c392c1009a1bb207bc097000607dc6968d930052083c29d853f0eea365c0a18cdb013a10246c380f700ba0c2c0c2840f066e20540e4884d0e76350207bcd97000607dc6968d93005210246c384b50df635b40b287751a3203dc6c741658df61da4101800303ee1d241e5820f0a7e1dd46028afb06160d0419b8bba8287365c00181f71a5a364c014853f023e07b42048d87096a050c37d86df1ada05b457d41439b2e14fc00181f7023e025c107853b0406082429e805d032205940a18da283db1fdca3282711a0d06466cb800303ee34b46c98105255602065d68d06808b01ec03c87a8805302040228285008a0cf400181f70ee2083c29d853f040608243ba8c99032234840b7802919a209b4253874900ba34040f6830b06fa2b8c581838715ad09b664c8d21008a34e43cd86e9287e)) (q (ReplayFast.packedGroup 6 0x1ee0019084809b000c2334049800640aa022c00320b900ce00190168063000c3bf402980060852004c2d505ae29e2003c0030d124c2a002c51b0e05000e00181f7005200c402280050012025c019809d0812001c024860319a2342c2d683d1211e344407e8839252a02044288d2519e501260038d33000e00a40028009013a102401880450066000c0fb84371a1634843ec8d1107c612d403d844b10721ebc42283f30ac2107a004c009000e00c40248597000607dc21e8d328093031400280450062000c0fb80490fee33542d585ad1a220f8441c87af009a40fc22583f305063482026c03100921fdc00283e1107e22643ec8cd51a4209ec67e83111a7219dc92d404980521024062803b000a011401887790092072404083211a16344466887d907c2112c41c80ff108a217c8c68cf719e604440438522809300a42048cef1a16031402280311a220f8482983d6801332f4003d2610061001601892610062002401b800507c620e442880c5000607dc21b929508f600a407a840919e603f46998cbd25ea0af40404005809200a407a8409000a36fc6da80071bb500160188009005203d4204803707c620e442187af10ca1f6c0028dbb1b52498c39d92c11ae235140738d60800b00c401b83e31086200401480f50812001400388071a15001e0188009006e0f8c41c8865108a1ebc02284b50896001c30340058062002401b83e3107203fc3d780f50b4600a42048045042636bc1eb8d4b049607242dd80810642217c6b38687000a10746904009809200a407a8409006200dc022800303ee01342cb908f10721ebc42280e1013234b46d68db908960f5c2f18007083e352409080090392359419480a503e235d204cc0e1006200dc026908f107201246df8dd301321522070c031006e0114026908f10861f240248415018a03846ac8d9f199903860629295006200dc022804d211e210c3e4800303ee34b46ab8d9f19950136024800303ee03dc070804d1a5a10dc6e640f7809200c407b8dd3223a35ac04c8839106d02660818045009200a407a84091b6a112c3d780ff108a0f5c0038d4f01320baa07bc02901ea1024022800303ee34b46d6844b024620e43d78845000e03dc0908d64800f15942b180068247000c0fb8d2d0e3600c2090c103005203d42048dad008a1ebc07f83d705d6352404cc3210391013600181f701c234b46dc4049809200c42cd803707d220fc44c88430fb61a540264049813200c42cd803707d2210c400883901ee01244038cf6809300c42cd803707d220fc44c88430fb620e407f80f50b9200a4031853b0a7e14f433c8c2b0206071c962888505da4fb435083af102208643c1804911c649bc1738c6c81ef21143d7802901ea1024022800303ee14fc29e824f05d240c43aa8dad086e16843ae816507ae03dc6a485f5039216ec1798422813300c42cd803707d220e4422802901ea102429f853d0132048409182470bca050c0b280c5197d0596022853f0a7a1d748c68747089609920a1c0310b3600dc1f4883f113220e407f884301ea17241e986791856040c96293ed0d421fcc1d7878304b2012493788e082470264018859b006e0fa441f889910861f6c41c80ff0006048c33c8c2b0206221417686a104324792003c41f000e0fda091c1210062166c01b83e91086200401888070e950486018859b006e0fa441f889910861f6c41c886501ea17240148063020a19dc81c943d2896100430393ed04321cb447140998062166c01b83e9108620044568099012e180c6799295088503de3e08d56813300c42cd803707d220f445188430f9201e482682e5013103d63fb827728c9038600181f71bbe10dc6df40a5800607dc6ed8d2d1b9101160228dc2809b00c401b811f000607dc29d853d08f640e4a1e84ad257501160268045096a370402680450062000c0fb8d2d0b5a44746e38d6319c219e461584db27d9013602687f7207e09c468b404d805210246d5404587d6102c022804d00521de41098db7014a4a541678080814b00c4022804d000607dc6db8d47086e03143dd8dc519921ebc41c83e48103014c8b540458ed214fc3ba8541008a30a435c8703032a0d8461b82e317f1011629f85410052083c101804500e230a4543813d031a0d7c1708bf8809b105400181f70a7614fc298853d08aa114c026808100ba198429580a501ee1e1c09080e1234a221c449882102462c2c582870d01ea083c29f8775066e0ba4177924115b1048e10f820f0a7e14c43ba853d09ba31c40cc8699178e0cdc17482ef24822fa2090cb5f09ba2aca07bcc7d09ba2c32070c33d0a7e14c429e8787234a221c4498835267a03845858b0515ca1c341a980f5a56e2b32070c21f0a7e14c429e84dd18e2305c0cc83530d322f1a052c003041e14ec29f85310eea14f463a8b0718da31dc5ad870d0f06066410c83451786029419b833d06a6304c1d580e1071632ac41686e30fe9029610c853f0a7a14ec6368199000614c417482ef17ce0eb49d2924102ce4dea040c029041e14ec29f8203010201c454e80a5031a04f462840a58a7614fc1af82e11825020601480710a7614fc0408fff05ca314c0148063000614fc62a878d06b6025c28c40818062058c09e8ce101ea167c68b404d809a020401487690a7614fc3ba80f715f6314411280a50a7e) (ReplayFast.packedGroup 6 0x2af40f88b86841b19a42048285018e134c266820503fa082c10681eb212a003c22185ff088d0cd6404833488ff139c77243358cd20cb404084090bae0a140638589066a11fc3d285590cd607f4490848088ff47e42c4847f284a00ec0438073089e006498a8921060a0c0c4c7880488ff0edc15982b5282611fc01d820503d50cd633483b70102175c2e98285018e0cd419c820503fa071c0f582b50e6e0824661432d8cd210242eb85d30bb60a14a3380c70b120e6c32283cb073e07cc039800f00760ad415d829d08460cb4811820b09a611fc1b388d904e21a1e309805c865b0f2c039803b056a0a7401e800f07720724163832d23f20bcc18d86ad00ba186413f83bd14660d4454b432da7ca0cb4279c4f30885184e22184350a2a111a0b7c6870d35031e31180b302de21543d29025018e4b44065942d0a1e4b920b7c0b302dd1016202824b0665025601280cd012905be36493e90c4605bc9da8735050a0cec19b85bb12aa45bc8aa829b0da24fac15d830d0c2608bc20485d7240a108c24a84352859184e39a93b502de0a1419d85bb0c2645bc8aa829b00da148a39ac0b30e691ce670982811d751cde15a837305751cd639a8623049e05bc9da80f9050a19a419c808100a6455414d806d09751cd631182448b670d341a58af88a2f16cc1a58351183d132e3c18caa87b34ea428b437f874e0f62026c04d099606aa17ec0af05fa0dfa0b7c0b302dd1c6e6768275193d1c5e17b837a82df05bc9f446d1853a45520b7c6230d92072436893830bb6102414293b509a643140b78443056a19fc948851500b91c063cf87008e2b002c20546ff8dfe1c0e16a838b070a2dea37fc2d516420e1c59546ed8f12343a372c8a125091b469f480710da10bf615082fd06f91b8e93989f921c51b7e0af84d08b2312042c846dd811e0a9a010c02116391b6e059941e8da3114444e836688a3176c364403188a200c225ac3b70f3212d433542e787120b9a366c68f1bde09d4741469d8f321d4234dc68502391a6632285be8d1f09ac140827f1bf909b675a826b1e510996132826c8d1b175c211468ba76a03ec19d80cb049e0bc4012457b8af6381c1358df88d133b4c9308fa68cff213c138467d9c2a0a0475f467b850a134a336c5db0cd919de38b80308ccf37c49308e1889bf1db426f4139827204ac01246658b2e1a92330cf870c4b498476246199d7e49847c0458f8cfa34c223ac2ef08e9056e0ad858e8c271914a2940c58066031425646119d260dac780460f889e11341b3456d8ada15e436044f3886a13cc22346098122149421a46079d1a3bcc03f8efc8bdb100c01243d789ba4a8a1b5c3d708960daa03fc5ed00fe112c42383d68c0319e478645b3a6a62ba22d8c6b71575038608a80e1063912d6308861908ae12d2202c405066d106e105841a8b5b082c30782d08317183c0c545ab86aa52222d4c00b23f207222cfc50f22f9167651f8a27147228c45168a3b08d241522c8c6010845163e24384ce8af70a0413a8e8e8acf1e643844561a5e22c74347455d95862e6c5d2454d8f161bca2a4c78d0f0632122a3c59b0b3e2dac7904541895a04fa29fc115024212b2003c007006114f6180830d023914ee2b385090a062d82298c7730ece1c0a28cc0470189114e2dc948c808b011422944df8c02149a26cc443088e10ac29744b78852404a25ac4050061129e02b82668797005c1e5447f86720c0419d447586aa4612233d39304cd0cb61208367065a00a222ac229242a304426c8ae6886710cc61044538e3a108a1e5c00d0795114661e86db084511265418a7b242a29f2219caef09b2306220fca4914ee2a4c8308a9882d30ee40b49078883b2a142348a92841315fc104441989de4a4220bd0e3087d0f0e1e18442881f2a5c26e8a92880b1b7436c842288032a8423f43f7823a0da21fad40323550fce04580dc87e30f1c1e483ef83fe46b21f6ca4d14e22a941738aaa87c702bc3cc84ed0ccd01d61298ced01c20cc403a842287b31acc3cb874c87a31cbc76d43cb8032148a1d5c1d7039e00a21d4c4910a5d0dae424847485fb0bf4211404d8a3601321a2cba309ba2b121a0c18702fe048a191c18702fe00a218cd3bd09890bb6088802485d7066438684048423013c9b342018402084407d42858eca1dcc33542838a6e108a000c103000109f652e82d514f909ee0af84ce83571ddc3b58702800b06ac002408d8122023407b42158d8e085213cc63f0c2509c675f826b1e5909b675d826b1e550996139827f1d15000601787c50001096609e8318848f0b5c1708b80800f14b4003424586020aea121cf4f04d63c4a0d4c1a9034a0092117c1590239085612a8347203d05561db81550051084e095813906d1083e293938e83bb0bbc1c681dc8413438c2fa844284070d345d9405b80b6015c01441f788d228e20f9c0db212907c626e878d26a2409c23841ef811e00a20f6c2c927ed05be311914c80b301640f6816f02d639520f6cdef02da379202cd3f91bed000e001805883d7000c8e641c780061a6a0c8c0030a9905a6001822e82cf000c2244075800601d20b2c0031965050e001868c8247000c9f0412180061a2208ac003290503f60018c0281ef000c81e40f5800648e2070c0030d1503160018114814b000c25b409d8006473a04cc0030e29))) (q (q (ReplayFast.packedGroup 6 0x32c21740fb96c64b345b38b29042a2cba065c295000208ec911819f06721a04036895501f60e6484880cd01961d8c17a928486730a541a9800b06710ef67ed92611e250ce614a800124462f6c1cc90910eca1d9c2e380af0476255407d80cb0a824a12000c295033e018c00083cf07320f241e387650ece07f40ff800b0e2a172485585bb08ca0fc419c8761077a09c413f8f048a8327e405043ed949a0fb41c48a708a7700442ce85490a7509de13b82d905ca298a29dc59d0816172485585792192150429d86f385b2152e1728a588a77314c94f8a9484874bc487480a0837f06fc16c82e50b9e294451481f114b906fe2a481bf0a76090a229c5490862079c0df82770a12090a13bcaab05ae2eaa0dfc1bf04872e8c16b8aa4837f2f142a5888b0fbe206c46081bf0de62b4458482772469079e5a68a4d08d62d8a0dfd3232425000614a874d0c5618a40058399213a0a441a980110766067c38a90ab274e16ec000920508ca117c10381ff041610dc21281e7013a114c3e6805d0d12090c23f92611d1a38dc0df8b2c800315e42dd819f274e172484e835300220f9c03180010d821dac8cf852305fe00f418e40018b76067c9d385c9213a0d4c03193ab00021dae1de87699e961d861a2859d8b3a0b641728a608b3b2ea416b8aa8868b0d1416c82e514ae2974528934914510ef65478431068a11fc93083bd154a29ac0f88a3a88630b641728a5708d229721a2c47305ae0d12000c5790b7642741a9801107ce067c031919f0a4616b417f803d08a60c7434a8001037108de7e692611e0906e638d8f4a800316b422985bb213a0cf42188a8f0d1208dc2ce82e504d6397c71b8eab037200022ceca8f046e15242e782e50b3a2384534846914cd08de2a48bc50de2231445e888f10421d843b48237190a466c5f7423788d608dc6254769955608dc5524761969a29342a78b628863172484e833d028216b42188a8f08a61e042008b9f08de11b457a8c350442238a3afc49f09511d7627484648ea312e4168474d852a0e6415846ed81ae12f22dbcb6916c62d0c5f5853b0dd90d3e57f8c67069e302a14ac19f052a1c542db88d90e9a16849d390ab0b76430c9da845304e22b046d08d2a8e9b16dc46c819f0e2a42ac2dd829504e2067c38a90ab0b7616849d3874d052e0b440ff91ef04ad1d360cf8715215616ec2d093a7052e05e423c82d10ea2082c22945b7833e1c5485585bb0b6e16849d382950672082c9da874c8eab4014205425f84be108a3a8cac705ca2a82345c34d151d0a560cf8367076e1c5485585a101fa4e9c2bc85b70b760a543a8806900da4ed4345923f03fe0c1418182f105a2263c6954751833e1c541b385a1215616ec1db80fd052a16dc2bc93a7002216bc14b85ad247e0c144c78256893b40d424e858e8e9b0b4414b434f869e314a008c01121b11c7625884ad0a1a127a2e2d32b0b8a06b238dcb9f05ca10022d7d0ef0b5d198e1cc83668b5f0f9c01e807307b20c0c98a453b8a8614ea1a7c34f0b5d0c6633183188a732cc429c45378ade14da16ec57f05b911de3a484768ceb19d438d47178e3a1c5a2a4c78b0a911d2e10f906c8db71b6c2c44749a63216220a4c7110291008e1d8802282870ee40a1460785c64f3a0d1c78703450a2e2cb828a852b0a548fc46058f1618122f7c38923f503f62f780fc89774ea425d44ed815e13b203fc07f24c2181a0cfc623033d1a960eb81cf038d1a6e1a88a8087cf003c84542fd83fa46ba0cfc0c70b1213ac0cf41a5810e0aa493b8025034a0bf2196cf830a8a3df203fcf571f963d147e1807f1f9908368bb82a12729067e33484090bae174c106938900de01ac19680810d360f9c0c2818702fe067a308c5971d321a92303ce9d0c0e3c120cfc0c70b12025c0238123004a519c0cf861117421d1e0638804833f16240918025074a067c159816705fa1b8c9fb845e8c232e84a3380c70b12194c3a3830f0d5a0acc240842321c60a8422f85df0bfe498421086ff166a2f343328f0b1dea11ac30844219cae3b3476c8ecf006e10822ffc74904d63b2476f8edd0bfe3b823a4cf311e823d0c79f85ff8dfe17fa3a3d45b095a10e408d848d063a0aa42c843e78d3619a41968081041a01ac03780c70b120f9c0c0817b025600949f181230ed619aa1f3c0ab07cd1d1635687448b23031c2c485908e8b0c6c39bd17709590f9e0b180c70b12009408083e70cfe09cc13f8e870e9e394239ad45b10091b463af8bb1068e30321f3c66104da49842cb83e71ca91a6e15a82bb065a508a323c08b011e03da21ac35522e10cb63348409050a0834035806f0bae174c06385890c8a07cc25e801f02a20cb40c286470a6e416c8118423040e0be408e84950d0a10d418e82a90885191e1068669050a0cb41aa81c88bff112c5e6432d8c8a01ac03784bd018e1624196855d8392139e81183438426106a196c01f0975083633485d7018e1624196820d066b22e431f8481073246bc15d82b303f627e493b420d865a031c10687a526b62012106c66908120cb404083350bb60d9c46c8271018e1624106803b050a01cc00b938f238a1004323826505c20b5c2358b82841b0cd419682b5041a1e94a4d90250cd618fc22180930685083633480810bb60d9c46c82710b92018c063820d08020b8416b8b6d0aba) (ReplayFast.packedGroup 6 0xec03983f900a6085c05180630e3609041cc8689027e06fc11883cb0ea213142c58f4b08fe49841f08f171e3220f432e88a3209508c638d859d0372213c22941bf8c5651aa09fc353079103ee00080a501e600440ff821700aa067c026840900c603ec13882570462095c840805d073204fc18f8461240a4f7c232833d06a610ec2ce905f037d04fe12b813f07320c7c18e835305fe467c2ce824304a109c6000803b01e601cc029801103fe07f402a819f0146102403191f9271e45743b980cd0a4642043b4824388624ac207dc00100760294079807300a600440ff81fd00aa067c02680a30812018c25881d7087211844c785bd048614a48fc938f04821dcc291859d04ee0d1433f847f078249842108f170e623c62052c0550002067c02686a70146102401d81c7053e00cc03480a50396081486d833907f203b6000806921b600ec05191ef00aa067c38d90ef0b92018c1388399079a0f1c3c087670f3a0cf41a985230b3a06e4218845301f603b410f8aa484e343bc0cf832d11b20d9c138429f8002067c01d829f210219bc3b380b301990a7e00080b3000200ec008840500aa067c0268409053e067c12b8001007601cc0088055033e028c2048399063a0c7c1e683530ece1e741e285230a760aca202c001038e01540cf804d0146102401d80c5096212b403486a503d613c44c781af271e1d943b991d90199028e05183e687f311849ef84390ebd0fb6236846f151e30d457a878b253d0ce68ae827b0906090c25192e8815b07dc2378af680d301a4056429fa3f24da419c8663079a0c743b2876305fe0a7c9c741c7840e03c40e341d58a5a13ea0e6c1d5039a00a2089c11326550f261ec87650791015600080b300a90b6e01b912882eb14240ba4211800200ec039804f00a6018c301862b055a10ec16582db04221674218827708a6079c10d83ec87b73eb47d7872f1f510f161d9804f00a21d9c1e283cb01fa00a202ac001007601cc02a840a839700ec0e581d303d50e5e2fb85fb00f61a9a1c3c79d0ced0dde21b851506eb4a4415a436b8a2a47fa1b2cebb24c23df20bac175044a44c21acc111285507de51d81f714610d3e230845f240a07fc105877a86730d9c9b4432d807a16bc3b980cc84bf4d6402e42518de62a54630936b177d08263fe920483c740c425640fd86ea4a2417f40e1853a097a067c6d5097502562bb856f041101b63ab871e800303f40678767123a067c00080fd019e1c540058773012a4ed42698767247616d42e4806d00d24fac3b982bb056a078c2fc829b0c9e12ec07086210a61038634388d91b4902560cf83e7052e193c3248094819f033c00084c2819f067c070800b192e4ed4034806d081603f400080630576390415a838303c60a7414d80cf218612f496881c90b520bc427e84050d0e168c128831b0a2e04c41cb827f1e0a3c5c32e834e81c3002c000819f07ce038414b431985ba0c6a04ec2e5013903f6000819f01fa4f9472082b505760d841b2835703c60a7414d87150392050404a806d28be01a44aa93b5004a08bc29e40fd800203f415d42f58d8e052c99b422f888e184c1e140fd81fa00040f1c39302ef508415a413787320a5a07ec00b01fa488c1b3806d00d21d2418683010002255490282b517e2009411781278886106422340fd8732002c1f38001033e038615a829d240a0256309825680ff167c223404d8af21f5a000c19f000201fc09b83650016102c2ea82f50002002c20585d50b42067c03f813706ca0adc298817728be01a403693b5192e078c2bf9393009a07248618d2b217216841b2812716ca255406f85c90c06038404a82ab0dc627e407e8440812b0d9404a84370cfe42e4132827304fe151474740e1a1720d940938b6512aa037c2e486030c320c642808437012a0aac4fc80e0812b4ed49c98955282a0254098874486330cb49308ebb0a8a3b020bbc589019a028401e817706350bd635480a081a314542be80a080ff000400580d100fd08ee14b84b9019b0f9c0088523052d02761718a7c80ff01fc04e80690002517c18682b10bea02bc01e800b06ae067c10089550816049c0e4858313f20334372814718e6033c86193cd006503361b08b650b92037c18680af0c0604c401280cd0536024c23090b9088218ac07ec50101c317fc93080e1101e1bfc1ac8bcc81c33b3c7428ecd1d96181c1b5409d80fe0c3415880af007a00041b0819f07ce004414b90ef2516148c31481410ee612e4326825706c20e8404e407f80fe01b4034800b0002067c10093b5081603f4a3b86fd04760bd405782b1063a160c17c80e1004a0a6c977831885eb00041ab800b081607240cf806d06c20aac8968d2a847717542d084ad272a0c7415583db0476160a03fc00106c2067c30b858900160d5c20581c90b0601fc14ac31d02ef0b7412b407f86c2185c2c4840b0b061bf4314851b0c560a5c19e838306020aac1d2839305960b340ff876f0cde1a4c23d8257052e0b2c105947702f24ff49028603096205dc28a850100fe0a5417a843306720b9453e8a7508d2112219cca7f17fe3074235845485eb05e417182e115560fe455142958b6e0b8c313423b896212b424684370129078e2ea80a0813b0c0c00883e70b12078c120809d06ee1a4c25184890fc1032e5998b59070e2cf2000c2950002)) (q (ReplayFast.packedGroup 6 0x13ac000807106be0aba293c29704ae0d6429c44f997420002275c4eb0815134e2698464896f009426984b689d7002c02040d381a629fa216c14105a214e414d82070416047492b836b085912861dc927a80e301c400043df8942495a0dfc52723ed010602080b3037d0abe2d0836307bd06fe20982af0b1a06fa157c041055e02bc15684130b42185c05580b909f21bdc2ea8583035b06b414b43dfa0f60d3e9d382dd859a0a5a0dac27504d637d2020c04106c213e207cd273069d034e2758a7c808303e42b9841309f21bdc0da82ab061a01042c484130b420a5c29b847701a610320dac4130c5613e42b98617036a4eac12b41b5856206d414c8296836b16242c186710df61b8427f8667036a095c16e83de8ae713e41ab931089f306fc20941ad881a15840d6406180c20092069c2cb09f2034c2b0456f80ca443a2aac3690595150617285408097012c711454185ae2ca229ec78d0de114ee17282d7174514a683c82d08a470b249954461814e02d40124133814e02d411681330b090366230845f01b2510227cc5c509f113fe4078cbb05ca290a27ec065158513e623b857903590fde165820704160fda27ac2cd08ee0b2c3b9876f06d204449cf44f186d20b3a276ced724c23eaa1efd43f1d923d9444d83de89d711a42378a7488db11b45fe41f783ee2bd42368b1489c715243c38791190d134e06a8572899f04f41b342dd86060b72266c469148d13165e28bcb0d9631e2252c0f52155127e227833a892f3b3c9308fa28063055c26887650061122676a92611f5111f6006847c80631db43b9803088ff0d8c00044759e623e847b284f91f49115e0f38a4b08da2d2a22ac76d0ee61ddc018445386aa0002224cc570e46319221dc1c90ea90fe617784750eda0dea199c5b318020d44199418987f20622219c5e306ed10c629684fe885f2a0c2848a4488431e942aa408b800600a4045802488331e64276866a80c311340304405887232a21fed30f0c150fe605a80a7089a433a0f7c08b03dd09ee223827b08850f362f28d228793086c51c43c58452087c51340218c46008433443c18f4a4d6a1c5c0c70b12115c8754021804246ec3d285510a3a0f3c3a343778b321fec82741218242125a1a2c11510b50ce619c834b0d350ce6517834d14790cce2d98ae0865b032c7ff8e0f01d63dda010c5d70041038632286ec804308bc010823b065a4e440e580c70b1203848a1432da62208ba18cc2a128290a26231802483430c5c93e831e8043176c0cf80210eb606849e988d900ba0d341a589370a21085e13f82891be90686010875b11b21034142822f2656017c3228319028a0684117932b00be19140208318834302e405584bb00be0f620afc0b9008100863ad82170cea01742eb80c70b120a14275840d0042111c11793e507860682010c3fb0806162405c80bb01560904012815f0dbe12ec08c8021200a14dc0b34217845e0a1420682172656401402f81450c8a0c6210bc5d30bae085a18cc4bb003e12f210bc0c70b12194c10b85df08461ab418c42ff86ee111a14fc6450a710a56105901c84f710942974271986211ac26b8c2884d32cd412884dd00a1094635b85b115de0e1456f4051967201420ecc01903b1090e0ab91f9291a099a11dc1ff227508c631d874a833f19f40cf82890cf908be366868f1bd503966f080e4842f19843328eb505023842108c5bb1a09083e25684b10a2a40c20f5c0170032515c00141d9802e06bc02d41d384d2138a0e8d3b7218d01262c185f90bfa01220e5d32b081906fe0df90aa838f05143de41bf8b7210320dcc1fd21d106de3dd8e82834340d480284cd099e170c997419f84fe37da09fc4e908bd01460288bd90712309a078c51d088d032e07880cb181e0e245e74137984a140c60d40fb985a4b7c5c940f3834208ba078c0cb07160e145f240ed87264d8a066c3a7037d02965e6846b2689028e53b8733181101a63008ea680ab0e2c5ef405196722d12008c3fd09e9001e0ec81d1005100060038001033e02cc1dc83b3052d001e000800701661622003c001014a001c07980f1006601a2003c007014a01542d180010146067c204803b00c6004403990ef0396014402790db06160c4435c86ad0d7a1294199875d0ea209ec12880ed042e08c2052c0010166001c02a85a30002067c01d80a50b1a1aa411d40a5800200ec039804f00a601542d180a3033e1024353804d041e1d743a8823b00c60154000819f0076028c0398053026e04fc84087610d4e06e423f867f109e10c418280bb03ce1a2493082111cbe0acc0db82a71a5208c2003c001014a001c07980fb03a6033486d40fb8002001c07980a503fe000401d807300a601542ec819f0b1a0a5c11d82cb05520a52066c3a10b1a0902003c0010166000402a80a50bb2028c0cf803b002201cc0f58053000e072c86d922f052e033411d912d05321dcc3b78531035e0c0c9cd4007814a067c003922f04ad001e02a8409014a000401d807300a251dc02981eb0022071c2ea85d90146067c25884ad0d4a13c424f81af087215fc367846101f60a5c32887a3000d03ee000803b053244b2052c001014601540cf840900761a9c05281fd03fe03cc00880fb03a6436c19c824304a300040cf803b21024d6c3b380cc8487000402a8409033e01340ff80f30022) (ReplayFast.packedGroup 6 0x1c403941d783ae4bca260c5950d42446c1f2434180e20d02255c2c316e1115e1a182d0858f15e49c88266845715fc255419b8e22066a00dc01b08ad05463d29024825305440944145843e051208bc057058d023e08b808e81e708ac17684e880ff01fc07942718b36183206fc0df04e112ae2c38534825f1e1c0974457801a115a215c423085616421f6c509234a0fb482a88890c060a443f3888d056912a626b874a894f0a148fb44a58432086c10e8a2e89470374142448d8f4e11b606e902488cf1ad42ec87048883114c18d4337974206720f4ce6524c239f20f2c20b066e129a0cec2ed052d066e0cd91dc82670bb42c48132810b08b4176858903ca07a48588085033a00ec395443d85e6162a21bc09d154910b68dc88da881710c410382d119621b721ffc45321ad0fce75892611ed90f9e17680a086830d041f343f180e2028202dc05b29110fb638783890be10a569c782950bd904a609492fc8793028415d43c78e861cfc35980f50bb90ede28f86eb0dd23c7a1cfc39f076d022e063808a876f0fec6ca8dbd08c90e7e1fd834f8ece1dcc9a1433587da104a16ec50d0906156c2ab876d26bd037606380a0809f013c06e42bf8eca196a0dac1b51c050ab62a38fe28497092c02f8024839f40640e742ab8d621d4a0f5ce9b057e3a2a0ebc59b0f65073e38b8422839719549a3414584320f22076c0810395029e285946e814b0f14950408b8116051409e813106060c34050858908c60a1433680250c360004155840d06ce183c02f833a811712b405086690ba6175c156808b06aa083418e82a901160d541568589014219a42eb85d3095a0aec1c980a700d601bc0528442814f02848b9840d200a408ca10408b855a162405086690bae0aac33684b100020d9c20683b701da0e949f280a703ae073c05a831d0c1e0d6404540ed814219a42c485d7055619b41b380ed076e000420682ad0ba612b425883c102be09040f580a508860aa4043831d06b20092052d0e301260292156c589014219a42eb82ab095a12c415a82b3012e0e941c98047055a0d5416e843b0812061c0bf806b0076416c09180250a32123421c813f01b90b7605085890cd2175c15582b505660e941c98097008e0ab41aa8163060212c4329840d200a10e416e8315a0fe37cc1358e0085bb498430882b19e423abc6158e62855b19a42eb85d328ce12b42588589000210341e080b9015610e4120859103d60296246802480ab029459a8051085a135c2358055169102960528b3485570e7c19a4295803e121c36f40d381a64c94237846c84b311fc209416982d20b420aec7731a620cec0ae90de83fb2d145a084d7167d06b60c2800081a3285c55740a1832a07f42ea804101a20aac2c48617014217542ed8589073206b4310853105b906b631085310359085e10b873883fb06542d080d105560e64311834e835b06b436c8210835b06b410882cf04164e4a0d6d3c3218d065638a841282370b5c5c3411380d61612068c62b01a2169402081130236188c12b858d0d8215b49698315090a49141e383f108fa07f4233411b8b12034431181130c2e046c0ca81ab8d52160a0cac56d2155046e311811b0b1a0a5a08dc113008203442d286c10ada4b4c2c582630b4d044e31180d10b4a1ae41528113027a0002089c041062a034435686b90c4616942c482a500022e84035806f02260ac408d84ab0b3e110208dc2b101a2169431182a50002192c3d586170a2a002c14b840b07720a6439284a4822710f4055811b09550106311804081a3188c06840fd8012296a068c0d10b1216bc30b86290226010412c813d041e440c07e411381a216bc020924504ad03462c480d10c3a185428d819481a30a5402081ab0b120344000806b02260ac418f86470259044e21e80ab096214cc25440d1852a0fcc2ea80410b121304068840d035a0ab41ff8441063e128c08943ff8b1210dc049929109620ffc0e341ad87e616842ea86170082162405084c10a360ac405c80ab03590fce2758704852b188c020858909c6130412b41138a62103408982970a520a5416842c7858e0fca271c61d0c2a176c28d870087db1b4c20643b3951e2e7c20085cf07d9001628d87070baa001207ec4552719023e04780fc819f0d5c06743918a86138a18cc72106310e1e1d9838683770e440dd45378e9214da176c07127d1093e12782ec834b09340d241498692052229ac5710ac104be29a812e87ab0f542b444df8ee6137a175c50705d501d612780748b63136c9a545af8c52166600082a4883b4ac42cc841c8b53193c22b84b6899b02ec9cc445787fe134a1a7d0f1069d079e0f3845708de13322cfc0930237046c01244cd83ce133422b459988de1a8a1e2c2250789162e2bc86d9276d0f6606b825d0ee60f622bec06f0e5511563b284548ae73c349308fd48a4f385c878822e854b0a9420944e984524e12250c34d068e2992216d345148629cc1c28a4e85a741e488382d281b3219c99580d887df13a4809432f99760cba157c55107de154a020c04109d600040c285a108fe0d7c038806f215641ec9d38527060a128415782ad085a0a5a250c73d0e821af425080f48a4f13ac2d0804108fe4e9c83d800100e20d7c29382ab05b9149e02084eb000211fc2d093a720f601bc038835f030a149c18e42af8082)))) (q (q (q (ReplayFast.packedGroup 6 0xbd2205c643097105963b2816487b300341ec40458ec60112115c6d704550a8639082a083e71e4c0f9402b807200aa00dc0190035029e17680a6849b093420542718db610aa123c03704e1072e32b81ca839f02bc0e7400588ce001207ec24701f9088e3a48222864b0c942d440d9884a03622b4c0bb03f1158617684788abb0c7c007943482ef1a5436186ee802740d419a400f807e05dc0068013001e071c01e81f90732008412b4177807e0c340bb413b807e04ec13d437b8ba61a32150c2a106f5139e0468138894337bc9308e1081234924048802889174014376932a88cb039404044238ece4fea1dcc3b90e950f2e99585bf08c90da60ff948e857307bc15c43438c7a106a103c4b30ae104b6046812c835301ac03781a883ef03cc0e08b4082df081c1b4816f033d02b605681f6859f0224167432d806e00d488241538a1a054a141c157235108ce85280f483e71e3c3c48c86820f12842b740f9a40a03e2072c64500020f2c2b0805b018e16242eb85d301ca039c17c828281cb1024322805b0b5a037408381f30002174c00f80e5030a0ffc168905b0a6e081c154807f0239039632280dd0916174c2eb80c70b12016c159829d08460f2c25e8001030a03940cfc2f90639039632285d30bae031c2c48423000206142d6816f040e0ffc811405b84aa418c3b2864509ce16ec02d80d70466461202dd0630f4e095402d8d9b0aba063c09e86d080b7067c12a90630f321e9c3d287651b36191406383430aba08ec0c790ad2046450c8c0805b200a08b48fb80e5027a0cb2072c2a901ca04f47ff455d8aba09521a1c25520c61d9432280d7230a45c42dd8233868615a420d914305360a74037864501ae031c2c482330d1915a601e85688687191406b80c70b12095411d818f22860a6c09c419f84aa139c12a83430c8a067c1e5825520c61d948a1829b039201bc25d4587849610322c2cd1d000115c64c790c88adf2a0419f8a6c893339bc9308e54872b0e5495a448186a6273a238c4811bca09ac6f34033807e00cc12540758b76168403a427d867a0956000802082970d4436384710296095499f4159874e1062089c11304f9048624c9031024200640ac9441067515b605082b88ad3044425e456180de12f22a7c39305ee0c722a5c25d019d140e34c919906cd12e60638589096d00ae0158de88907400c29741558472055220cc0dd0831046e170811a89030a0413a8e5088bf0a5c14c82b284cf109c09f41658662170c133801902c9112e06385890901022615e80e3097101de0448076839702240e543a381122f421cac0890f710e06044889685bb022444a41e181121fd20c5c1c9031504562d181150845054e16e876502a5022604492610701054e3b1848282270b8416b8b82802f003400b8112826704d41ca8153216208b41d2813303c1029e053858d100908fe23d9426814f0bb452c854b014e08841148abf27122e4a053c56916fe152c053870b157d029e2b48b7f0ac2152c5cb82ed14b2029c5c783a3172608fc032844b22d21f7440c845f13262e6222fc2ed14b22e5c0b18783253e172400082ed14b201942b48b7f0ac22e5c709835316de389c129921c8897152c1d18b93014e2e3c2b08b9705da2964032912322d21f7443c844b171602840a8444b8a9615a45bf88cf0896458c895850f17322c948b38b908747029c5c78b9705da29643c6929f24ce15ba053c2ed14b2029c44587df00ca15b2053cb970a9615a45bf9373172613743c682ed14b2038c2a794331716140432183fb08be10945c889270a062c945cc83a30c3e029c34e456d8a9615a45bf9373172615b42b48b7f0a962e5c905880916dd15b62b48b7f172e0bb452c9081172611c42358b6f28aa2e2a2b4c2ed077620122b0c5690ac22afa2b4c351172d15862a585610e162dfa2b0c34d172d156e04685328a972e54176854a8aaf0e6418f45478b920de21dcc603077114fe6188c628a6b29245a3846b16a50d060cb836e808f011c1a04323808e0c8a046c047011907be02381ee878f011c1e3405b808e016a018c047006104860238120868b011c1a243ab808e0eaa0ecc04703b1031602380c4800f011c0034397808e0e5a0e6c0470399147e023853e8007011c0014167808e059a0b2c04702c9048e0238122822b011c08a451b808e47b207bc04701ed03d602380f48133011c04c407b808e01ea019c047006500a602380288907447c24194508a331aa40244191808e0b240c84049808e093402444c19bc6487c62f850918b110b602381ef054d01163b6804487df08649ab43b991121f9c44388210772339a1e9c6ab0d76108a011c14d00450f261848462877340348cd43b580220fba1bcc7151bf50c9e2c4872a85b739c49308e5684b74e24325908104af0bb412b420185320de4103842c81a312949fe80d083f30bb41e4404180820ad20e8c2ed01420ad20bbc0410575011e0238097040202840238097076a0ee40bb41b38b76074207fc4d7286501de01b83d30cf2040c26083e521aa0b6c3968729107220fc10c81b301fe2264980930323c2052c8cd86c7104a209c411881b03f2225c19380770bc2096a255c4ab0a320b6452e82c314a1146653582c3154912ae29d82d705ca12aa285cb8905ae2a0a275c257053e2012274c1010049138e26d8c2a80e7) (ReplayFast.packedGroup 6 0x5487190b3012e02e43c080ed00a2015411d8035019619940cc81971f461c0c5e94055860a0c3c02282ed0b120dec15085df2712005c0ae83110e16194c37d83e70b4604a42049173076a015470e8665015d04a69c482ed0b12058c206826700d613a409440518d2a1a2407e8b3500a203cc215412980aa0b6c2ba8474806b08ec11b81130cca032c5648ee1006a079a042c0452712005c0ae830f0df60f9c2d188530d8214bc0748463002a471c153401782ba0c44182830f008a0bb42c486fb07ce168c116808507be04a409980170511021602283110109057617685890f3213dc64540cb83fa0b8416a8a40808b0c3c1f382b30002011437d840d01961e94126866b060a148c0ae4045861e011400080cb002a03b425f40cb80021bec2d182a4815f3864764826f1e61011637d80450b461662022c1b901960c1418780af0df60f9c2d185d3008a0df40fd8205050a46bca1b41b981960c1418785a30b7603b414c81ce81970c3c37d85a3019643c407681b9078200520dcc645061e1bec00a8d1f0f4a0d12065c6fb0196086c0659081061e1bec11080af0b46017422a82b907a61aac12f40cb83720c4418781af00020944110829f01960982110c001061e02bc37d822084a306e418781af0df60f9c2d185770afe094435e82c304d2502487182b285870004188830f04c30b6c0b5866684a30c1437d82c283730c1437d81b904c20944161c8531a3e0b0a128c00106220c3c0d783e70d7a094416d8e1d065a177c18782e70ca619941bb8ec885cf0c3c1f38bf50d5e4a4a161c05d1a620d9a130c1b90df6086e353863f23a106e618780af0df6168c1309081000206e410d805c8373000418780af0df6168c22a81b904360ae62d186c124ae013417e84d0837302bc1e981b9212d097e2dc85b5070e097a130c001061e02bc37d83e70b46098414f86c106ce24840fc84630172113a14fc30f015e1bec1e98d1f0b724d9402e4261815e08862d1821b8d5a0dec1524209861e07e20f3cfc708663b820a6c2d7148903a61f382b2817f025415a40b38daa431a038c07101d22bfa038c2ed0166302c84082ed0166302c54a806502c602fc0388c6900a6319c0d78b5518c2079c34a82f4817f01c4634805318ce06bc5aa82ed152a27b45df80e915fe02cc605835303ba2f8c1c481970e1e02fc629904505d20dbc413888f03b60f3c63040bf832e0eb41a880650f06086c362814d09b645a494f91230b620e543ee85cb0b9a1a5c05f80c310420e8c1ea85e9233503a65d0825680e301c46a6825680e3014c1768aff0166302c1ce8071177e03a417680b31816319c161909d18c101c61a980708247048c2ca40a185da02849f241af85da028455c40e980a6319c1768a950dc203a45d08aff18ce0bb40d7916318c210741768a95090208220d7cba115fe319c1768a9518d206bc8c9848518c210741a98209841201945df814b014d06be5aa81af0d2a42040f3caff18ce27b44f88c61264208c40ed8be3111607741c687df177e207c1a4935507dd06be633878305da2a5457f822113da27c40d78c61264208c40ed8be3111607744608bbf0d8e0d2429e41af919e4274287838305d6316a077c3b905cd02ce1708a9480e301c44e78c0a80e30eec12b40538b1a095a01dc39900e200ec0008589016604ac0c0813d02f6048c02984ea816702cc000807107320aa439a80710b12000401d80ef0156014a077c00120b60b2c10980bd8962095a059c0b9015602cc2c4800100a6102403185c907260e941d3839905520e0c04b8501087206bc0f3905b05960b3405e87730ece44bc20d91f7067a11fc23c826101de10dc079887f013e29e2077c2e506b603bc60e41af88120a5c565804f0b12000422681af06360c9c1ac8590835f0a5c0c3832327120a7c0d7851510090a7e28d80c50a5d079e20480012282416c16582cd065e084c3b9862d0ece10d48fb912f0836034c0f3833d08fe0b8c1708789267a131453883a31059014e02981390b76072402983ff09760cc422042618a920e4464182e5154d09368408366845708e4927405784c2015c1e542198a060de2001c00308ba101a0d3c585052d0076295801c82e71e0c10c81db09ba05ca0c5c61f07c504561f8806b030205ec09c81230571037615d8423117100ce06e82bb0176031c2c480dd05660a741bd8463057603942e98e4f002a19142068115001e08ac83c8529006605be0c18240822b19142d68d9b022a45cc811805f058d04561b380e1a88e248200ac623002902d605c84bc802b0acc15d81590c8a16b418880b5002a056432285ad060a031c2c485d3022a1e9c15d82b3062202d414e837b0d5a1a14072820101c2032c70d82811da903863d3876302b20c1432285ad1b36130405c84fb034e07ec070829f03160d9a05ac0c70b120a741bd86ad0d0a03942e985a30c8a02d4297843922be0934289840c816b02d40b783aa822b1abc08a418d80de01ac1768589089a14cc0c645958122110a2c8c80500b6095a2c5c05d0c3115be0d78002876b0ed43ae423b9e1649847e94155a15a08ec0aa427d8a2a44420c4c33d04fa04d40c4456d8536048c2b644b983f6005a233c8d906ce1862042c3a5010904ce037813283c7078c18e442b89ae484487980fe802f0bb42c48016885310a422142f58692)) (q (ReplayFast.packedGroup 6 0x461b3843f016e116c00882b9039a038202ec255002a022c31182df091a0d9ca2a8073011a035402e8001081a175c2e980d9087e109426083bc81b3022c311852f09060b7406c820b13c2409424d855e81ab526c2ac81ff08090236311815104aa188c16f848d06ce01cc00a808b007a02341bd82f3063a0e9413d408d8c4615fc11e40738ba6190c1a2403d80e60234321801b007a0084188808a80e70234000808d08da1e9431182df1b2a017403987a70ec61d94209840d0042119c04a932b001e118c1818394811b188c23687a50f320234321801b0256102a046c135027501ce0398643003604e406a8ca90c86006c0398139061a02340104073861a190c00d8021007b00f4039423d86f6109c22142278c7e191422582bd05ee0c040fc927701d106e611381b8813b0e6c04e823c822b04542be41d5822a0752176c2ed081d0a5608a8294829b0bb40a6405185da01420d3c2ed034d05be176816e87a70bb42b64189822a06221e7c2ed0b210f3608a84e686f704541bd4343822a0d0a0fbc2ed03ed04b608a812c879704542ad43c785da117a1e2c11508c1044e176811287730bb429f43b585da14d21d9c1150769034617680d0875b0bb428543ab85da13aa1d1c2ed09490e7617684aa87370bb421b4139822a04e21cac115093d013e176804e828b0bb40a240a585da0292069c2ed01a5001608a8004822f0bb408b40fd85da03f21c8c2ed076506fe08a81be871b04542694387822a12da056c2ed015900c608a8030838f04540e3437d85da13fa1bbc2ed0789004608a8010820f0bb4083437385da10ba1b5c11508610da608a860886730bb419c40a385da028a04ec2ed013909de176827686b7045426f434985da10721a2c11509690cfe08a86de86630bb42ce432f822a183a196c2ed08010c9e176841e80130bb400442fd822a160a0e0c2ed0381059e176816685eb0bb423942eb85da20120bcc2ed02f10b9e1768cba85bb045429642cf822a1492161c2ed11a10af608a84d48153045405442b9822a113a120c2ed04810a7e1768a32852f0bb451d429385da294a145c2ed11d9009608a802485130bb4538428385da29ba13cc2ed145909be1768a4084d70bb4528426985da298a133c2ed14a9098e1768a5c84c30bb453a425f85da28fa128c2ed14ed093e1768ffe849b0bb454f423385da2a92116c2ed14fd08861768a5a843f0bb4514421b85da298210bc2ed147107f61768a3483d70bb451541e785da28f20f2c2ed14c9073e1768a4483970bb452641c385da289a0dcc2ed149506ce1768a6a83570bb455541a985da297a0d2c2ed145d06661768a7883230bb453e415d85da2a0209fc2ed150504ce1768aa282530bb451b411d85da29ea08ac2ed0b11036e333828d09d902ce0cc916722fe070a042c0b30b760212059c0b30365031e0e588870b0101fe28a8282802f005c1a3834d175d01de3cc85c080734e24000400780fe01dc01c8055000e188c329943b1e1a3c2c767873107f901de03b8039000e1b243119467050a0aec10b81b5012a16ec8b5826300320ca418e83550116133201cc6c9002a085c3648015007102561cd803280ef1b2400081850073119413240078d92188c3298007007201dc08e807f1e163c1c6fa8f0d202221c4453884125e6015201cc07f00aa0aa431186531e163a6c2f28664800f01fc3118039000e508c31182b4807301543118f0b00720aa474d85e50ca612bc6fa40398d92188c32980770552015401c8f0b1d3610e40728ef9010207ac145403980ee1b2415480db0072031c34a803a8073015401c809481b71b2413580e501023c92063c6c90c463fbc00a827f1f29025632983cc80ef01dc03fd26100a901de36480550c4604740c980070ca604547858f0d07ca20f4451904d20963b3c03b808104c901de74d86c90c4604747868f0b1a2601540c98007022a0cf40008185030e05fc72d80771d4e0dcc04a842c800f188c2b386c9023a191431180c70b12519c1428709056a02fc223839b05360aec1bd805b011616b403f80db000e120a03fc0bf00fe091415f411d8c460aec15a801500b6508a08ace3324c2392a084c39307f103be1768589022903b6320810c81c71b1c16e40cb895a095a057c2ed065d019e0848066810b1bd4354819103ca0b3a02ac055001638841408ee080c3003c127405580aa1034770806104d63d0a030c00106aa10ea02acee104fe3df2028c68b01a501262a883690aa5011610f80ee805700ac8274035857a038c35481ab00920a4a00bcbb9067e300200ac04506220054037815e802b01141828311002e168c37d8015078e0f7c1f3830f08c60acc15d804d0d8217742dc835f21e20bb42c4844d0a3a145421c80350f5608cc09f806b030e06a414c8166802f08240288311002e0f9c18782b308c601541f3843e80ab005402282ed0b121bec2d1929101720dac012806b054901462d186fb002a43c40a0804505da0d7c14b4017802a01141af8256802b174c022801708420574188830f0df60f9c2d180e903f2118c00a94670172014442986c1054e069425c89f880a31ab420b4035a16245cc0af82ed0b120184226811c802f0c14187804505da162404286ad06f60a842ef85152712174c0ae85a30df60f7c28080170e16194c1f3833d01d20a140fc827908c6) (ReplayFast.packedGroup 6 0xb840118027008a431c404808100ae017459181890941017601180450102199c1708027218e202402b8419075a10f41c48b7305de0a841bd4057805e000c0118027008a431c404811b0f1a0b84311833d02b2005419483ad063a0d5408f8ab901062c8c03284dd02e901163648026805f009c311866905c2008c017909d004e015c2e482e1004600bc84e80270006046c0ac83ad0f064a7c02280fc80af4e2455e402f804e008c00181130e1605649b791af176e000427e8ba7164e07ec333838916ee20244fc831906f60862013c023033a4274013853b04c5009e011819d213a000c1988337004e0b945628065005e0e745b8846b03e22e3402b8546805f067402e8023066e000401382e5158a0194333819d06a607742428b7907121502013c33700060cc40ce81a9043e00bc135841100060cc40d48337043e00bc135819d004e01762408276805f173c0f8827507e9009e1378337043e0894001833109ba0d440d485cf0f1a06740ed85091116221c052809b10421d64362826b04420d4c0ee904505260ba40cb838906dd008e1cc8003033a0b0c31183a507260e9c011802705c2046c59183ad16e61e0c01781130cd201142e4938901fa4a7c04140458f4a188c001866928ce4e2433580f50c7e0d3c2eb801b265606f41b3402f92c225748d3846b00222df2013c023074e0e4c1d2819d0706000c137826704d20a4c10d828b0f1e0d3499e821d0e1e065c4188833105a20bc401888f0fd62084454919b2482029c1e081130a12076c8d1874b24664b240d184cb20921b9c017802700f2040c84685e50d2e0924405828e80470e9c1c983a500060b5416b83ad029a0a0c0ae87830e1e065c02280090d8a001444382eb00460704089837301fd008e16b82d5033a188c0a882610bce0b541d18023010501161d282d5029a0e4c16b8283074e0eb4001815d0f060674311805d0746020c1758045022605440a98261023a03240a481e50a220c042c74045800605741c98283074e0e9426e8373008901760ce805d00c30bac0ab8623027a063c005867a80bb0674187808b05d5014e26b93890225001638783b110420784160919a8007114402e83e715720014001820900a60964002405388a216340308053017a095c25680050dfa000c02983e708a2110c1cb84ef00e6193c8a0807b0a3e0a64392407387ce049c15a40618216000e0298061000611442c6800506c605e41f393e708fe0d5c16d866700e605ac00a8ed3050e13b2001c00508fe0d5c18082a901721034802853707ee155416582cd0826175417e8493023207fc0014073863a45dc0654061800a0f9c9f3835700a61634228838306fa1acc1bf831d00e64432029c58d08a2095c0028451061a0f9c231831127ce06b42c68131038e0aac057837d00a6147428a816f0ade1032029c3db24c212241e88ed8800b001435c845100a500160028704803f0c5c030831e800b001400f830701d2001400f830702220c2c007829b053201841ec81a10af2035486b82c90916103200fc01f00ea0aa428c831e80eb001404685a30df21aa4184808908ee0acc03a8210811b007c2988857059a084405c854a803f007c228858d1b62002c1f382b5017e481414d861304ad007e228858d003e0c7c1d380af070607d417d800505d200040688179010a0f9c15a810f0522059404680cf05c22f5c5a1858d248602741f682351bc1033e144822d0e1e0db41a58c94811b114417282e3039e0a0c076924301390216000822e803f001418481f8800b1634228800506361ae412b40058b1a114400780050b461aa404280d904450016046800f062e0aa4002812b0a6213c2002c08d062e0aa41d2800f000a007c00c80cf2912176427a4005801e13c40a387670c920012046c3e7011903660988256811b0ad414d808d000204ac08a408d85760c4c007858d08a2023412b813101ab14c429c408d85760c4c15a829b27ca0bec007858d08a2152c046868304ad02de05b819905c6093205bc2e105ca3052046d489056a0a7423e808d04821e84002408da912076415b82fd0d9e4e6a041c1a505ae2af2039c35904ad00d602a8073002a00041f3803506ca498411b8e5b0e9e04041e48114806b01cc00a80010836168c003803521e2099201ac001000e069c1ae81c9006901ce005805500e60f9c0c9943b07d220e43d792611e1a396c777808d010612cc3dd8e8a811b015403983e7032650ec1f4883f113220e43d78f0d1cb63c1477780831d161cec3dd8f03011a083c24d408d9e1a01a475384e30d3d020e02a80e703923a9c190824680e70154930805506ca50ec7868e5b1e0a05b486a86e90202041484181d31e0619c4103405d8b1a067201ec0ab0049006e00d825480430bb414f401b8bae188c00d802100d610240c08bfb23ee06fc0c683cb05460d6a00dc623031e102425340118d920174008803d031e005402e80830bae174c008864300360e2c16380728107175c008803d22e60eca039c6430036017401e815f070e022c008862327120be44559025057e1254260852f0af501763118011271200f4321806f0d92102484a8acb071a106c00a808b084e0dec02e819f074a00ec13d405d8bae174c1c540118d9200f431182df0c86006c2eb8255002a12340008367081a0234041805d0022077c18e82f10789))) (q (q (ReplayFast.packedGroup 6 0x3a841f38ec50b2e512c75e8691016e0404035803707d220e43d784091d6e15c42598243036d014e000806300160f9c3128053062603ba029c05300c6002c2cb83e1107a228c05f806b20360f3475c405380c6002c2cb83e1107e226405f8ec70c321c9c3988eb300a60edc8f083071d41014e03583e71d7600ec12d8135088604b4029808c817f018c930800a817b096c04640b780c612642ba800a815f0d0c1d94007800e02da028c00700a101c60038070815b001c0f940a7800e0f1a052c007015d0276003809c8147001c293409b800e034a04cc0070721025600382a48123001c056408f800e04da036c00700d90136003804c811b001c1a4408b800e095a02ec00700b902260038178810f001c3534083800e4fc2040c007274d01ee003820280ef001c8784073800e0a5a037c0070511019e003823280b7001c1164057800e072a027c0071685012e0038c22808b001c60e403f800e2f5a01cc007183500ce00381aa8063001c4de4029800e2702012c00715d5006e0038c148033001c6124013800e04ca008c2d100090036003800d16860b840e5400d85ca0b8c0e740078d92001c1bd84a30132020c00a808b00324e245ee800d0c461362003c0830032004400686230afe001c035817f00de061c22183690122039401240078106005400d80330afe19c400c870b01160cf49c485db0ba6175c5ee8007002200343118443088e1034022841507d600c415680a3076a0ee40098449267a093c06f8831106620b462889e913ca30b4436881b10b2208436280c301f6116432282d30c7218dc1aa82910ad62ef48cd881323ea053c03384c680370044006862306ea0064041801501164e245ee800d0c461114389852e803300642ed85d7003600541b3808b00521e94a4d91bb0a1e127464884a30242089a014cbdd0482174c2eb801b002a176c1c5808b0002188c1b3800d056a07e4039830d0726057c01482050416050c0024029894600440068623067607bc08b81ed005200e4222929124e6035c167403997ba14bc16780d70009006e008800d0c46110c01c82ff0bb601ec00d40398bb6175c003801111b202048dd843d08963242019c62300ed00960278322804700ec18f400d8d92020c364800d002a00ec00a800d0022114c00081ad01ca03a4035818702fe0c740478166801b003400cce4f0009004e05182e1064d003600993890176016c36480150116174c2eb801102b2103401990b1001a144c00c81d5098215ea00cc43900450036019840d00b61b2400a808b00220034883849b01120c72006c0bb02b2004c9c4805b0d920054045800d0a5e10342e985d70992123c01c808701720092006c013081a058c02d86c9002a022c31182ad0022001c00684b3080616ac18a84bf0af60f842a29252801b0cd4883800d00320eaa019c05b0d92004c9c4830d0065004e05d805b0d92005404585db00220d9c025803f18e611f4009404b80b61b242ed8367002a012c18e832b00ae0254002404b80b61b242ed8301081a0d9c05d8015011600440038159094602ac05c82a9072a092c28985c5265612448dd852f09820ef402580eb004102268288004806700cc00240818672145c23583328037006c2c5405b800a016c364407ba3760012005c4a100f60014001800b0b460394878826c8017000404083e71f12002c002920502c63ad409e9309093200ec46482b5024e3dfa040c0810107016c002408187ce3e1c02a865d00e101ee87a8f8480f31e3421540398c4600e203ac3e7098501ce1f3824480c30054250405d8006158202bc62328cd014e1f3827a808b0f9c1e1403985ba09c2017c3af01c5009e0e080f3037207da011c36b0a5d0026128846f1811001600486c900120014013802300060674198909d066e0b6416b837904660a5c129835303662374146814a8013008c017819d213a000c35383310012001400a83e7004e0d4c5d082b308c60a9c0dd827705b20b5c11981cb052e05cc0d9402588060a5419f83a9004900be00283e70046000c017830308c606b4007828501ba0cbc206932b05d60cec267402f8046001400a83e705760acc01792770a9e0dea017c005002a0f9c31f808b11720baa004c0230ad1001601382d7004e008c16a8045033a001420c813e800b01140ce8bdd004e0b54001804502ba067402b800500a601840044005804e0b54022819d00220984001815d0f06015c0178113029a1d2c443880d0c3209cc08382c50a220a4400481090d8a0014141402f808a067401382d50006057401785c9007241bc0048053042a05540f24057804e0b54022800302ba067401781a50672186426d801b0011011601382d90046000c84e8bb7248a0cc417a829706a21862017c023000601140178331176e0572017c0570f06009c01182d9005e42745db8485248a08cc0e5837700020bd414b81db01b6222c1c4809b051207740d94057808a008c02b819d031604fa02bcbb7292a09da022c3bb005f1b240ce4027804e1b24001802f0436008c0138045176e099c1a6861900ae006c11040578046009c0228bb7000600bc10d84db00a6087a022c0270c4619a401380150116029a017c0270c46008c0228379005e2edc40480150566174c2eb80dd11720834113402f805e0b84013801116fa11ac0034045804e01140758006808b) (ReplayFast.packedGroup 6 0x2f400e8612800b000c0088007060600341f38463001e00141b38d31072a1d943b68773008e1032008c05306ce001c00683e708c600dc0e3808a800b0c0c0ca801507ce05f40c1813d000a04e40d880bd0ae6125c02a8043047600cc398802d03ad00361868007801a15a4003400d874a001e001808b0022065400a8007288e12fc2de80090139001e00880d1032a0054003833d07060e9c05683bf1066223c415808900ba029400682e305c2076c033808b096212b423d94270a1a004a008c195002a0f9c1aa80110116029c01540118116065400a816307ce0ab41808029000e0e9c05683930706013419e804f004e0efc416882100a6001c18a8011014a003417182e108e21ca40378c2b0681014e1aa9310809f45cc11c822b018a1c72025c00706960222008c011056100161e980048093115c002404782d20012022c3250009010e00880688083004402c403fa7ce001201ed205000900ee0088eb480730044763403784ba0012019c0111be900c601685eb0e5e1594810402b8e6e0c72014c01107e607a488c8eea80230f9c0088028802f4ebc04540118056004400b82bb0176001414082010cce00c41a9926126220c52018c007001a0b84171838500dd005e1868383067a0c3c1d2839907260e9c003800d014a0b84171821d119601bc00b8833032e0a443f581d10116025c91985bd013900ae008802907ce0c0c18282ad00561ffc420807d062a41dc206402f8b46000c03b402980220a0413f84a0804b0604095817b07ce048c08a4011802200a414884f9000e009400282e105c60a641f3833d1c82028400b40298082009638a827f00c602340238001022a06b42048015006a001490280bd003b0d6401d831c8037467c00240198032000c04381f907260f9c2219273012605042798085042603dc117401985520214077822e802f015c03780330cbe016a004c05d09ba0222003c003000e09441728018800f001c04480170032017400d800909ba08da00dc2e50321001e02e945d0032002400385cf027a00d48934007802e027400380a90019001e00c82e7002e070404180190b9e002409e93af21620cf404f91a5027a221c43c888b1182001c2e7807f007a509c23d90b302ee12b200cc005035e013c00d8071002e00a4018804500120f9ca2e93e70032362401f401b802e012c022805b0012009426e806500023892004c009035e013c00b804b008a016c114809b07ce0074017802509ba0194046836700e2515413e80cd0036023c021402f802e011402d8229005200c41f3807104fa033409e806b011e0064055801b09ae01e41188695007e0e4c0f1401d8012005c025809b067a01b403d803700e10026024802f08de05742e78017013600e40398009003a03341b983d70d861b14363819903ca058483a4039809200bc237815d0b9e1e4400b809b07ce00e40f286c704a2007406681cf00d604fc055819909ae46742544039805e11bc00b809b06aa00e2024c02f08de005c04d833d0672041c01cc251006f4e44a2a813d275e02bc35f820f088100be04e8017802e01c400b802f0072347c00c805b0a420e8432580d1009e0f9c012806d0a0e03c4a048065012e10540598001023e104c03085bc805f347c00b801900b6143ca0b9491009600943c1800100e2054c20981710035005e00b839f01221e14172819904a20e8428e864b02ba012403983390b9e00da00bc017000a0b94128851d0c960abc0008ddc802f017400b803d02a600ba01ec2e5023900be1728250802f12cc1f393f301221c3405a8b3b0a0e00f400b9167082a50245fb4017975e1b1c3708017135a26a413085cf01221e142a1887d10f220ac46088cd005e02dc37786050c5e18c434a86970ad61fbc5fb88731082147432585bd09c20f841b3805300ca388a01ec0b507ce47e481a840317ee03c424380b9007902d6048870d07ce1e14319800505ca02fc415802f03ca47e481a840301164d6c07884870ece02d205fd3f3039e02441f39167082a502412840919a3e0b9a039c089012201cc14f4091818604a40d781c30a0a141c10b8d1f04bd01ce060838f017e097c039909d042d01ce0d7837700e61e442a180c1233e087c31a83b1071e030c09481c30e1a031c04880c903ce07740f586c7025e0e04196887b047e17ca064c38f117d031e06181290e1a06bc03987910386372c7f3888708f6078406388bf03cd031e36386c503d640d40fe40c1835e070c840814504f20e64066825f035e070c1c483e7018604a4039909d0566085c14880c1021a066c2f7837108d20f72061c0c3000903068d2888911521f9c44388210a121c3c1c49241018242d4174811f0d2a0e6418e40c38186097c066829e8187030c10b81af0386143c4679417034a031c19c933c818f20b441080c3042e143c0d781c315fa09e48cd82910b25030e2a180c322be0242061c1af06ee070c57e83ed04f102fe38c909e816f1b1c1a385cf0a9902ae1fd815b022a1032046c00b094101ae0558428806f0fac0e2401184fe002e031800b24c2000c01b80530002106c38a85a3010201dc00840379d8e00040b180630016014c24c803707ce3b142cb83e910761ec441f8873113233e430c812500d63b0c1db8d0d1c1213942b186730e5e174432c80c680d7014c24c8063001600040b18ec71856)) (q (ReplayFast.packedGroup 3 0x1c00283e705660c7c00c8007000a0f9c231801f00be1032004c5a30145001e006804b000e0c4c00283e7011a198401d80390c3200c40588005032a0f3c004851d013900360028016800f00140c7804101110016003800506be0002003c00506c2001403a908106be0d4c00380bb001a11f47fa801100e1003600283e70732001c007846321020d7c1a98131038e01142069005080612fc04c81b4800f0014840835f032a001c038800d002312fc1728020801b00541cc831d00ee006c97f4007800a0d4c1cc8195002a0f9c01f802a800b001423f8195000a000400a8185006a05fc1f38187024604542048087007a) (q (ReplayFast.packedGroup 2 0x65400285a300060252002c005000e0e645d0800b001e12141f3855d045e118c0988586801700142ab800680132e84003c007032a00242d18005000600bc0008081009100260038009004a0002004c005000e0c7c1c98195006a002c204800307ce0004011825b056a03e40284007832a00140018009032a) (ReplayFast.packedGroup 0 0xc00480008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29249 : (runProg 6 (evenMask 217) (s29249,get4 s29249 0) p29249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h86 h88 h90 h98 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29249 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4684,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1799 100),Z5730,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,(R Z6769 u98 98),Z2750,Z2750⟩⟩,⟨⟨Z218,Z3741,Z218,Z218⟩,⟨(R u24 (R u20 Z982 20) 24),Z4857,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z2108 u42 42),Z5867,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),(R Z7175 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,⟨(R u90 Z1315 90),(R Z5040 u42 42),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,(R Z6192 u82 82),Z2348,Z2348⟩,⟨Z3119,(R Z7270 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z602,Z4428,Z602,Z602⟩,⟨Z1499,Z5458,Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z6496 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R (R Z7647 u98 98) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4724,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z5749,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),(R (R Z6841 u98 98) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z275,Z3811,Z275,Z275⟩,⟨(R u86 Z1058 86),Z4892,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2168,Z5984,Z2168,Z2168⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7215 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4095 u42 42),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨Z2387,(R (R Z6216 u82 82) u108 108),Z2387,Z2387⟩,⟨(R u127 Z3165 127),(R Z7292 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4504,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),Z5500,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2568 113),(R Z6563 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z7688 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3639,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z810,Z4753,Z810,Z810⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5830,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6975 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1133 24),Z4960,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2204,Z6056,Z2204,Z2204⟩,⟨Z3012,(R Z7234 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6256 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R Z7354 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z692,Z4543,Z692,Z692⟩,⟨Z1644,(R Z5636 u42 42),Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R Z6632 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R Z7735 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,⟨(R Z964 u84 84),Z4811,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5847 u42 42),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2880,(R Z7050 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u24 Z356 24),Z3885,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5004,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6144 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3071,(R (R (R Z7250 u82 82) u98 98) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4327,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z5184,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2514 49),Z6420,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z7572,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R Z4654 u42 42),Z718,Z718⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5687 u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6719,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,(R Z7766 u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4694,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1854 100),(R Z5734 u42 42),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6776,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z987 20) 24),Z4878,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z2115,(R Z5887 u82 82),Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z7180 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),Z5044,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2364,(R Z6198 u82 82),Z2364,Z2364⟩,⟨(R Z3123 u108 108),(R (R Z7275 u82 82) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z612,Z4460,Z612,Z612⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6539 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z7651 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4736,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),(R Z5817 u42 42),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6894 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u86 Z1110 86),Z4901,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5999,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u90 Z2995 90),(R Z7221 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,⟨Z1369,Z5099,Z1369,Z1369⟩,⟨(R u102 Z2391 102),(R Z6222 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3182,(R Z7333 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z4521,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R Z7693 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4761 u42 42),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6992 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z4980,Z1168,Z1168⟩,⟨Z2229,(R Z6076 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3036 63),(R (R Z7238 u82 82) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,(R Z4164 u42 42),Z512,Z512⟩,⟨Z1404,Z5166,Z1404,Z1404⟩,⟨Z2475,Z6272,Z2475,Z2475⟩,⟨Z3222,Z7374,Z3222,Z3222⟩⟩,⟨⟨Z697,Z4552,Z697,Z697⟩,⟨(R Z1654 u88 88),Z5648,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R Z6656 u108 108),Z2647,Z2647⟩,⟨Z3380,(R Z7742 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3703,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z969,Z4834,Z969,Z969⟩,⟨Z2038,(R Z5851 u42 42),Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7075 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z369 24),Z3980,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨Z2312,Z6163,Z2312,Z2312⟩,⟨Z3087,(R (R Z7255 u82 82) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z579,(R Z4344 u42 42),Z579,Z579⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u49 Z2520 49),Z6444,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3251 127),(R Z7591 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,(R Z4659 u42 42),Z722,Z722⟩,⟨(R (R Z1737 u38 38) u42 42),Z5696,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2713 49),(R Z6738 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3454,(R (R Z7823 u104 104) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5738,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2781,(R Z6819 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,(R Z4883 u42 42),Z1023,Z1023⟩,⟨Z2122,Z5959,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7185 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),Z5048,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2377,(R Z6204 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3140 63),(R Z7282 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4470,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1530,(R Z5489 u42 42),Z1530,Z1530⟩,⟨(R u49 Z2544 49),(R Z6545 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z7669 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4743,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,(R Z5821 u42 42),Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R Z6908 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3843,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4914 u42 42),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6015,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3003,(R Z7226 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z495 90),Z4108,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2401,(R Z6227 u82 82),Z2401,Z2401⟩,⟨Z3195,(R Z7343 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4526 u42 42),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5601 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),Z6591,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,Z7697,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4800,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1983,(R Z5839 u42 42),Z1983,Z1983⟩,⟨Z2855,(R Z7037 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z4988,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6104 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),(R Z7242 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4180,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u20 Z1414 20),(R Z5173 u42 42),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6300,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3227,(R Z7389 u108 108),Z3227,Z3227⟩⟩,⟨⟨Z707,Z4628,Z707,Z707⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6670,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3412,(R (R Z7751 u98 98) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3727,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z974 20),Z4846,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5855,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R Z7118 u98 98),Z2912,Z2912⟩⟩,⟨⟨Z380,Z4000,Z380,Z380⟩,⟨(R u90 Z1264 90),(R Z5029 u42 42),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,(R Z6174 u82 82),Z2328,Z2328⟩,⟨Z3094,(R Z7259 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z586,Z4356,Z586,Z586⟩,⟨Z1471,Z5440,Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z7614 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4663 u42 42),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1784,Z5704,Z1784,Z1784⟩,⟨(R u113 Z2731 113),(R Z6753 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,(R Z7834 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4715,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1886,Z5742,Z1886,Z1886⟩,⟨Z2790,(R Z6829 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3773,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),(R Z4888 u42 42),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,(R Z5964 u82 82),Z2131,Z2131⟩,⟨Z2976,(R Z7194 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1337 90),Z5053,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u102 Z2382 102),(R Z6210 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4488 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5493 u42 42),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2548 49),(R Z6555 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z7679 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z791 79),Z4747,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1959 102),Z5826,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2823 63),(R Z6914 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3854,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4919,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2193,(R Z6034 u82 82),Z2193,Z2193⟩,⟨(R u90 Z3007 90),(R Z7230 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4116,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z7349,Z3200,Z3200⟩⟩,⟨⟨Z688,Z4538,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5630,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z6608,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z7712 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z926 20),(R Z4806 u42 42),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2003,(R Z5843 u42 42),Z2003,Z2003⟩,⟨Z2871,(R Z7044 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z4996,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2249,Z6128,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z7246 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4318,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1426,(R Z5177 u42 42),Z1426,Z1426⟩,⟨(R (R Z2505 u104 104) u108 108),Z6348,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3237 63),Z7483,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,Z4640,Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6684 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3418,(R Z7758 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z978 20),Z4853,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5860,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7131 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4018,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5034,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2343,(R Z6185 u82 82),Z2343,Z2343⟩,⟨Z3108,(R (R Z7265 u82 82) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z591,Z4364,Z591,Z591⟩,⟨Z1494,Z5451,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z6476 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z7637,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4674,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z5726,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6760 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4686,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),Z5731,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,(R Z6772 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3746,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4858,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2110,Z5869,Z2110,Z2110⟩,⟨(R u113 Z2943 113),(R Z7176 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),(R Z5041 u42 42),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,(R (R Z6194 u82 82) u98 98),Z2351,Z2351⟩,⟨(R Z3120 u108 108),(R (R Z7272 u82 82) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,Z4440,Z603,Z603⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6497,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z7648 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4728,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6844 u98 98),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3813,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1059 86),Z4895,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2169,Z5987,Z2169,Z2169⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7217 u82 82) u98 98),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4096 u42 42),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1343,Z5091,Z1343,Z1343⟩,⟨(R u102 Z2388 102),(R Z6218 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3166 127),Z7296,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4508,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z5503,Z1542,Z1542⟩,⟨(R u113 Z2569 113),(R Z6564 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7690 u98 98) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4756,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5832,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6977 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1136 24),Z4962,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2211,Z6059,Z2211,Z2211⟩,⟨Z3018,(R Z7235 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z504 90),Z4146,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3215,(R (R Z7355 u98 98) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z693,Z4544,Z693,Z693⟩,⟨Z1648,Z5639,Z1648,Z1648⟩,⟨(R u113 Z2635 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R (R Z7736 u98 98) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R Z965 u84 84),Z4812,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),(R Z5848 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,(R Z7051 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u24 Z359 24),Z3886,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z5005 u42 42),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6148,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3074,(R (R Z7251 u82 82) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u90 Z1436 90),Z5187,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),(R Z6424 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7577,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R Z4656 u42 42),Z719,Z719⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5690 u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6721 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z7768 u98 98),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R Z5735 u42 42),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6790,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4879,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z2116,Z5907,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,⟨(R u90 Z1324 90),Z5045,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6200 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3124,(R (R Z7276 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z613 u108 108),Z4464,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1516,(R Z5481 u42 42),Z1516,Z1516⟩,⟨Z2541,(R Z6540 u98 98),Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z7656,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4738,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),(R Z5818 u42 42),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6898,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3829,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1111 86),Z4902,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6007,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z7222 u82 82) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4105,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1371,Z5101,Z1371,Z1371⟩,⟨(R u102 Z2392 102),(R Z6223 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3184,(R Z7336 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z659 79),Z4522,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5507,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6576 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R Z7694 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4764,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z5836,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6994 u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4984 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R Z7239 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1411 20),Z5168,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2477,(R Z6276 u108 108),Z2477,Z2477⟩,⟨Z3224,(R (R Z7378 u104 104) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z702,(R Z4622 u42 42),Z702,Z702⟩,⟨Z1655,Z5650,Z1655,Z1655⟩,⟨(R u20 Z2656 20),Z6667,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3395,(R (R Z7743 u98 98) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3716,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4835,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2039,(R Z5852 u42 42),Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u104 104),Z7079,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z372 24),Z3990,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1259 u26 26),Z5009,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨Z3091,(R (R Z7256 u82 82) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z580,Z4348,Z580,Z580⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R (R Z7592 u98 98) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,(R Z4660 u42 42),Z723,Z723⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z6748 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R Z7827 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4710,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5739,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u102 Z2782 102),(R Z6822 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R Z4885 u42 42),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,Z5960,Z2125,Z2125⟩,⟨Z2961,(R Z7186 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5049,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2378,(R (R Z6205 u82 82) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3151 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4471,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5490 u42 42),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2545 49),(R Z6548 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R Z7670 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z4744 u42 42),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1917,Z5823,Z1917,Z1917⟩,⟨(R u63 Z2814 63),(R (R Z6910 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3845,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4915,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2189,Z6019,Z2189,Z2189⟩,⟨(R u90 Z3004 90),(R Z7227 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,⟨Z1388,(R Z5131 u42 42),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z7344,Z3196,Z3196⟩⟩,⟨⟨Z676,(R Z4528 u42 42),Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5605,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6595,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z7699,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,Z4801,Z917,Z917⟩,⟨Z1989,(R Z5840 u42 42),Z1989,Z1989⟩,⟨Z2859,(R Z7040 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨(R Z2240 u108 108),Z6108,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7243 u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4184,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1421 90),(R Z5174 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6304,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3228,Z7395,Z3228,Z3228⟩⟩,⟨⟨Z708,Z4634,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),Z6672,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3413,(R (R Z7752 u98 98) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3729,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4848,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5857,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2914 49),Z7119,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z390,Z4004,Z390,Z390⟩,⟨(R u90 Z1265 90),Z5030,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2330,(R Z6176 u82 82),Z2330,Z2330⟩,⟨Z3096,(R (R Z7260 u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z588,Z4358,Z588,Z588⟩,⟨Z1478,Z5443,Z1478,Z1478⟩,⟨(R u113 Z2528 113),(R Z6468 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z7633 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4664 u42 42),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z5706,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R Z7843 u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z5744,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6835,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3794,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),Z4889,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨(R Z2986 u42 42),(R (R Z7195 u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5054,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u102 Z2383 102),(R Z6212 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),(R Z7287 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),Z5495,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R Z6556 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),Z7682,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4748,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1960 102),Z5827,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),Z6959,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3855,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4920,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2197,(R Z6035 u82 82),Z2197,Z2197⟩,⟨(R u90 Z3009 90),(R (R Z7231 u82 82) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z7351,Z3201,Z3201⟩⟩,⟨⟨Z689,Z4540,Z689,Z689⟩,⟨Z1606,(R Z5632 u42 42),Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R Z6612 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R Z7713 u104 104) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z937,Z4807,Z937,Z937⟩,⟨Z2016,(R Z5844 u42 42),Z2016,Z2016⟩,⟨(R u24 Z2872 24),(R (R Z7046 u82 82) u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1190 24),Z4998,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2252,(R Z6132 u98 98),Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R Z7247 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,Z5179,Z1427,Z1427⟩,⟨(R u49 Z2510 49),Z6404,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z7567,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z4644,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),(R Z6688 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3420,(R (R Z7759 u98 98) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z979 20),Z4854,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z7134 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4020,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,(R Z5036 u42 42),Z1277,Z1277⟩,⟨Z2344,(R Z6186 u82 82),Z2344,Z2344⟩,⟨Z3112,(R Z7266 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z593,Z4366,Z593,Z593⟩,⟨Z1495,Z5453,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6477,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z7639,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),Z5727,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R Z6761 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5732 u42 42),Z1808,Z1808⟩,⟨Z2764,(R Z6774 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z984 20),(R Z4876 u42 42),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨(R u113 Z2946 113),(R Z7177 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4036,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z5042,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,(R (R Z6195 u82 82) u98 98),Z2352,Z2352⟩,⟨(R Z3121 u108 108),(R (R (R Z7273 u82 82) u104 104) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z605,(R Z4444 u42 42),Z605,Z605⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6512,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z7649 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4732,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),Z5751,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),(R (R Z6864 u104 104) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3814,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1064,Z4898,Z1064,Z1064⟩,⟨Z2172,(R Z5992 u98 98),Z2172,Z2172⟩,⟨Z2992,(R Z7218 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4098,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1364,(R Z5095 u42 42),Z1364,Z1364⟩,⟨(R u102 Z2389 102),(R Z6220 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3175,(R Z7300 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4510,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5504,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2572 113),(R Z6567 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),(R Z7691 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5833,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6978,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3863,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1155,Z4963,Z1155,Z1155⟩,⟨Z2214,(R Z6063 u98 98),Z2214,Z2214⟩,⟨(R u63 Z3024 63),(R Z7236 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4148,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u20 Z1402 20),Z5146,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2465,Z6264,Z2465,Z2465⟩,⟨Z3220,(R (R Z7357 u98 98) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z694,Z4548,Z694,Z694⟩,⟨Z1651,Z5640,Z1651,Z1651⟩,⟨(R u113 Z2636 113),(R Z6648 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z7740 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3697,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z966 u84 84),Z4827,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R Z5849 u42 42),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7052 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u24 Z365 24),Z3958,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5006,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6152 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3083,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z567,Z4340,Z567,Z567⟩,⟨Z1439,Z5189,Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6428,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R Z7578 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,(R Z4657 u42 42),Z720,Z720⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5692 u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6731 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R Z7787 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4700,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z5736 u42 42),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6815,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4880,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2119,(R Z5914 u98 98),Z2119,Z2119⟩,⟨(R u113 Z2955 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1326 90),Z5046,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2375,(R Z6202 u82 82),Z2375,Z2375⟩,⟨(R u63 Z3127 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4468,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1527 90),Z5485,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2542 49),(R (R Z6543 u98 98) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z7663,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4739,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1906 102),(R Z5819 u42 42),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,(R Z6901 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z285 86),Z3830,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1112 86),Z4909,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6008,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u90 Z3001 90),(R Z7224 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,⟨Z1375,(R Z5120 u42 42),Z1375,Z1375⟩,⟨(R u102 Z2394 102),(R Z6224 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3188,(R Z7338 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),Z4523,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5587,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6580,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z7695 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4765,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1980,Z5837,Z1980,Z1980⟩,⟨(R u127 Z2850 127),(R Z6995 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),Z4985,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),Z6100,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,(R Z7240 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z519 15),Z4172,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1412 20),Z5169,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2478,Z6284,Z2478,Z2478⟩,⟨Z3225,(R Z7380 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z705,(R Z4624 u42 42),Z705,Z705⟩,⟨(R Z1656 u88 88),Z5655,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u20 Z2662 20),Z6668,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3397,(R (R (R Z7749 u98 98) u104 104) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3719,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z972 20),Z4836,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),Z7095,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z373 24),Z3991,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R Z1260 u26 26),Z5010,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨Z3092,(R Z7257 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z581,Z4350,Z581,Z581⟩,⟨Z1469,Z5432,Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R Z6456 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7596 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4661 u42 42),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z5700,Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R Z6749 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R Z7829 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4712,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R u86 Z2783 86),(R Z6824 u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨(R Z1046 u22 22),(R Z4886 u42 42),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,(R Z5962 u82 82),Z2128,Z2128⟩,⟨Z2965,(R Z7187 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5051,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u102 Z2379 102),(R (R Z6207 u82 82) u104 104),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3152 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R u90 Z1532 90),(R Z5491 u42 42),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),(R (R Z6551 u98 98) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z7671 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4745,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6911 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4917,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2191,Z6023,Z2191,Z2191⟩,⟨Z3005,(R (R Z7228 u82 82) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u90 Z497 90),Z4113,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,Z7345,Z3198,Z3198⟩⟩,⟨⟨Z679,Z4532,Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5606,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6600,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,Z7704,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z922 20),Z4802,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1990,(R Z5841 u42 42),Z1990,Z1990⟩,⟨Z2860,(R Z7041 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4991,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R Z7244 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4186,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1423 90),(R Z5175 u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2503 u108 108),(R Z6312 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3229,Z7396,Z3229,Z3229⟩⟩,⟨⟨Z711,Z4636,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5659,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),(R Z6677 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3415,(R (R Z7753 u98 98) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3730,Z194,Z194⟩,⟨(R u24 (R u20 Z976 20) 24),Z4851,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5858,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),(R Z7128 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4006,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),Z5032,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2339,(R Z6182 u82 82),Z2339,Z2339⟩,⟨Z3099,(R Z7263 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z589,Z4360,Z589,Z589⟩,⟨Z1490,(R Z5447 u42 42),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z7635,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4668 u42 42),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5707,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4720,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z5747,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2792 86),Z6837,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3799,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),Z4890,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,Z5980,Z2134,Z2134⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7197 u82 82) u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z455,(R Z4093 u42 42),Z455,Z455⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5055,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u102 Z2385 102),(R (R Z6214 u82 82) u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3163 127),(R Z7290 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1539 90),Z5496,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),(R Z6559 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z7684,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),Z4749,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1970 102),Z5828,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),(R Z6961 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨Z2198,(R Z6036 u82 82),Z2198,Z2198⟩,⟨(R u90 Z3010 90),(R Z7232 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4130,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1394,(R Z5141 u42 42),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6248,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z7352,Z3208,Z3208⟩⟩,⟨⟨Z690,Z4541,Z690,Z690⟩,⟨(R u24 Z1617 24),(R Z5634 u42 42),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2632 113),Z6623,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3370,(R Z7724 u108 108),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z960,Z4809,Z960,Z960⟩,⟨Z2022,(R Z5845 u42 42),Z2022,Z2022⟩,⟨(R u24 Z2875 24),(R Z7047 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z349,Z3882,Z349,Z349⟩,⟨(R u24 Z1191 24),Z5000,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,⟨(R u127 Z3062 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4325,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1430,Z5180,Z1430,Z1430⟩,⟨(R u49 Z2511 49),(R Z6412 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3240 63),(R Z7568 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z716,Z4648,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5683,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6703,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3432,(R (R Z7760 u98 98) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3737,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z980 20),Z4855,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2104 u42 42),Z5862,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),(R Z7136 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4024 u42 42),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,(R Z5038 u42 42),Z1280,Z1280⟩,⟨Z2345,(R Z6188 u82 82),Z2345,Z2345⟩,⟨Z3115,(R (R Z7267 u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z594,Z4424,Z594,Z594⟩,⟨Z1496,Z5456,Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6488,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R (R Z7645 u98 98) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),Z5728,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z6767,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5733 u42 42),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6775,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z986 20),Z4877,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2113,Z5872,Z2113,Z2113⟩,⟨(R u113 Z2947 113),(R (R Z7178 u82 82) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1320 90),Z5043,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2358,(R (R Z6196 u82 82) u98 98),Z2358,Z2358⟩,⟨(R Z3122 u108 108),(R (R Z7274 u82 82) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z608,Z4456,Z608,Z608⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z6536 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z7650 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4733,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1900 102),Z5752,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u86 Z2797 86),(R Z6866 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3816,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1075,Z4899,Z1075,Z1075⟩,⟨Z2181,Z5996,Z2181,Z2181⟩,⟨Z2994,(R (R Z7220 u82 82) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4100,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1366,Z5098,Z1366,Z1366⟩,⟨Z2390,(R Z6221 u82 82),Z2390,Z2390⟩,⟨Z3177,Z7331,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5505,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6568 u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3299 127),(R (R Z7692 u98 98) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4760,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5834,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6987 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1167,Z4964,Z1167,Z1167⟩,⟨Z2215,(R Z6064 u98 98),Z2215,Z2215⟩,⟨(R u63 Z3025 63),(R Z7237 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,⟨(R u20 Z1403 20),(R Z5165 u42 42),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2471,(R Z6268 u104 104),Z2471,Z2471⟩,⟨Z3221,(R Z7359 u98 98),Z3221,Z3221⟩⟩,⟨⟨Z695,Z4550,Z695,Z695⟩,⟨(R Z1653 u88 88),Z5641,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2645,(R Z6652 u104 104),Z2645,Z2645⟩,⟨Z3378,(R (R Z7741 u98 98) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3701,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z967 u84 84),Z4830,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5850 u42 42),Z2029,Z2029⟩,⟨(R Z2907 u88 88),Z7065,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z366,Z3976,Z366,Z366⟩,⟨(R u24 Z1202 24),Z5007,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2300,Z6159,Z2300,Z2300⟩,⟨Z3085,(R (R Z7254 u82 82) u98 98),Z3085,Z3085⟩⟩,⟨⟨Z569,(R Z4342 u42 42),Z569,Z569⟩,⟨(R Z1445 u84 84),Z5190,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2519 49),(R Z6432 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3250 127),(R Z7588 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R Z4658 u42 42),Z721,Z721⟩,⟨(R (R Z1736 u36 36) u42 42),Z5694,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2712 49),Z6732,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,(R Z7809 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z4704,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z5737 u42 42),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6818,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z994 20),Z4881,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2121,Z5947,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7184 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1327 90),Z5047,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u102 Z2376 102),(R Z6203 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3128 63),(R Z7280 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4469,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u86 Z1528 86),(R Z5488 u42 42),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2543 49),(R (R Z6544 u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4740,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5820 u42 42),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R Z6905 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3842,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1122 86),Z4910,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2187 u98 98),(R Z6012 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3002,(R Z7225 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z491 90),Z4107,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1376,Z5124,Z1376,Z1376⟩,⟨Z2397,(R Z6226 u82 82),Z2397,Z2397⟩,⟨Z3194,Z7340,Z3194,Z3194⟩⟩,⟨⟨Z669,Z4524,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5600,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6584 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,(R Z7696 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4767,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1981,(R Z5838 u42 42),Z1981,Z1981⟩,⟨(R u127 Z2852 127),Z7031,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z4987,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6102 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z5170,Z1413,Z1413⟩,⟨Z2479,Z6292,Z2479,Z2479⟩,⟨Z3226,(R Z7388 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z706,Z4626,Z706,Z706⟩,⟨(R Z1657 u88 88),(R Z5656 u42 42),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u20 Z2665 20),Z6669,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3403,(R (R Z7750 u98 98) u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3726,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z973 20),Z4838,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2050,Z5854,Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7108 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z375,Z3992,Z375,Z375⟩,⟨(R u90 Z1262 90),Z5011,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,(R Z6172 u82 82),Z2326,Z2326⟩,⟨Z3093,(R (R Z7258 u82 82) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z585,Z4354,Z585,Z585⟩,⟨Z1470,(R Z5436 u42 42),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z7604,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4662 u42 42),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z5702,Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R Z6752 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R Z7832 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,Z4714,Z758,Z758⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6826,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨(R Z1048 u22 22),(R Z4887 u42 42),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,(R Z5963 u82 82),Z2130,Z2130⟩,⟨Z2966,(R Z7191 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5052,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2380,(R (R Z6208 u82 82) u104 104),Z2380,Z2380⟩,⟨(R u127 Z3153 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R Z5492 u42 42),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2547 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7674,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z790 79),Z4746,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1958 102),Z5825,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2820 63),(R (R Z6912 u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3848,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4918,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2192,Z6028,Z2192,Z2192⟩,⟨(R u90 Z3006 90),(R Z7229 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z7346 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z683,Z4536,Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5628,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6604 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,Z7706,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z925 20),Z4805,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2002,(R Z5842 u42 42),Z2002,Z2002⟩,⟨Z2870,(R Z7042 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z4995 u42 42),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2248,Z6124,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z7245 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4188,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1424 90),(R Z5176 u42 42),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u104 104),Z6328,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),(R (R Z7448 u98 98) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,Z4638,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6679 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3417,(R (R Z7754 u98 98) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3732,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z4852 u42 42),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R Z2055 u36 36),Z5859,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7130 u98 98) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4008,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),Z5033,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,(R Z6184 u82 82),Z2342,Z2342⟩,⟨Z3106,(R Z7264 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z590,Z4362,Z590,Z590⟩,⟨Z1493,Z5450,Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R Z6474 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z7636 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4672 u42 42),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R Z5725 u42 42),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4721,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z5748,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),Z6838,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3810,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),Z4891,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z5982,Z2135,Z2135⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7199 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z459,(R Z4094 u42 42),Z459,Z459⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5056,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2386,(R (R Z6215 u82 82) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3164 127),(R Z7291 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),Z5497,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2551 49),(R Z6560 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),Z7685,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),Z4750,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5829,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6972 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3859,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1130 24),(R Z4959 u42 42),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2199,Z6052,Z2199,Z2199⟩,⟨(R u90 Z3011 90),(R (R Z7233 u82 82) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4140,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u20 Z1399 20),Z5142,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6254 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,(R Z7353 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨Z1629,(R Z5635 u42 42),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6628,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z7733 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z961,Z4810,Z961,Z961⟩,⟨(R Z2024 u104 104),(R Z5846 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2878 24),(R (R Z7048 u82 82) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R u24 Z1192 24),Z5001,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6140,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4326,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),Z5181,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2512 49),Z6416,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3243 63),Z7569,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z717,(R Z4652 u42 42),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6712,Z2700,Z2700⟩,⟨Z3434,(R Z7763 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3739,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4856,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z2107 u42 42),Z5864,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),(R Z7173 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4028,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,(R Z5039 u42 42),Z1287,Z1287⟩,⟨Z2347,(R Z6190 u82 82),Z2347,Z2347⟩,⟨(R Z3118 u108 108),(R Z7269 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,Z4426,Z599,Z599⟩,⟨Z1497,(R Z5457 u42 42),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6492,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z7646 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),Z5729,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z6768,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29249 ok29249)
