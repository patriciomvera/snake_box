import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s19764 : Store4 := (node (node (node (node (node (node (lf 141841429315594) (lf 810733698323677212) (lf 141841429315594) (lf 141841429315594)) (node (lf 12148170901) (lf 1998964) (lf 12148170901) (lf 12148170901)) (lf 15772246187) (lf 3228003)) (node (node (lf 9731956875) (lf 918839882200645676) (lf 9731956875) (lf 9731956875)) (lf 13758963909) (lf 139104933028069) (lf 85766403620892)) (node (node (lf 10805780629) (lf 8855355988668131672116) (lf 10805780629) (lf 10805780629)) (lf 130306960629901) (lf 1056891) (lf 136352864952440)) (node (node (lf 12953329817) (lf 9298140911126400680014) (lf 12953329817) (lf 12953329817)) (lf 120410684874907) (lf 3326245) (lf 9150287705672744402968))) (node (node (node (lf 13355835527) (lf 900818891990007836) (lf 13355835527) (lf 13355835527)) (node (lf 16711688375) (lf 9003074078436385194076) (lf 16711688375) (lf 16711688375)) (lf 139104396091597) (lf 3506545)) (node (node (lf 3422773267) (lf 1080983764853276716) (lf 3422773267) (lf 3422773267)) (lf 127007486173319) (lf 16712130775) (lf 112161125400620)) (node (node (lf 14698373275) (lf 1080973873946427446) (lf 14698373275) (lf 14698373275)) (lf 1728595) (lf 8658067521) (lf 6862873421732043227152)) (node (node (lf 129205167022219) (lf 8707745985290935238668) (lf 129205167022219) (lf 129205167022219)) (lf 8389369885) (lf 3391797) (lf 7600842268271616311320))) (node (node (node (lf 11476787339) (lf 927851484870721564) (lf 11476787339) (lf 11476787339)) (lf 32439015923739) (lf 16175194319) (lf 3506559)) (node (node (lf 10268876947) (lf 7600977388355065577518) (lf 10268876947) (lf 10268876947)) (lf 120410416455883) (lf 8255332411) (lf 1116988376039227438)) (node (node (lf 8117288054694580748428) (lf 9298077853035035983936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14832672917) (lf 3293443) (lf 109960826814480)) (node (node (lf 16040452267) (lf 134150351650836) (lf 16040452267) (lf 16040452267)) (lf 1925349) (lf 3547567) (lf 7527109335172172431384))) (node (node (node (lf 112709673787531) (lf 9150666010240467468316) (lf 112709673787531) (lf 112709673787531)) (lf 175930450911264) (lf 16577896691) (lf 1080953530431176720)) (node (node (lf 10268893331) (lf 7527136372163099492404) (lf 10268893331) (lf 10268893331)) (lf 51132458688525) (lf 14020102025499227619420) (lf 927843788759089210)) (node (node (lf 1237135) (lf 1135024767264325718) (lf 1237135) (lf 1237135)) (lf 135254360342726) (lf 3326229) (lf 1135017066924834832)) (node (node (lf 32439284441139) (lf 134152364916786) (lf 32439284441139) (lf 32439284441139)) (lf 16577781959) (lf 3162451) (lf 7600977376260437671960)))) (node (node (node (node (lf 1335429) (lf 927827290380140572) (lf 1335429) (lf 1335429)) (node (lf 134152566751380) (lf 134155183489116) (lf 134152566751380) (lf 134152566751380)) (lf 62129722712109) (lf 3211625)) (node (node (lf 13892706443) (lf 112163608428588) (lf 13892706443) (lf 13892706443)) (lf 13758931077) (lf 16980549861) (lf 918823944650850332)) (node (node (lf 6107144219) (lf 8043708256622689763380) (lf 6107144219) (lf 6107144219)) (lf 1062970472097464460) (lf 1720445434587955310) (lf 927853684363739212)) (node (node (lf 2392108) (lf 9298276037806919712880) (lf 2392108) (lf 2392108)) (lf 1126020867820241050) (lf 3162411) (lf 837753097467297816))) (node (node (node (lf 2162704) (lf 8043591149838238384156) (lf 2162704) (lf 2162704)) (lf 1581237) (lf 1080994218402152652) (lf 3277175)) (node (node (lf 12013707411) (lf 1135043453861691436) (lf 12013707411) (lf 12013707411)) (lf 8486466154191170060422) (lf 16577781943) (lf 131952334995500)) (node (node (lf 10477894764999764770828) (lf 1117002671233892410) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16309215443) (lf 1056881) (lf 7600743184681767469072)) (node (node (lf 1053944578863022218) (lf 120955675049996) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 14832853149) (lf 3359035) (lf 9150368770466037219352))) (node (node (node (lf 13624500363) (lf 1117002669220626460) (lf 13624500363) (lf 13624500363)) (lf 1414197357163462682) (lf 16040911023) (lf 138549404860483)) (node (node (lf 10537345173) (lf 9150548926545760272430) (lf 10537345173) (lf 10537345173)) (lf 120410282221707) (lf 16980599003) (lf 1080962877555081268)) (node (node (lf 990879889489035404) (lf 9298239982621621616704) (lf 990879889489035404) (lf 990879889489035404)) (lf 120960373522580) (lf 3383707) (lf 900818891184701456)) (node (node (lf 1581231) (lf 1392682) (lf 1581231) (lf 1581231)) (lf 1990887) (lf 3293509) (lf 8855274908481676066840))) (node (node (node (lf 112710479126669) (lf 837768490630152236) (lf 112710479126669) (lf 112710479126669)) (lf 2105537) (lf 16577880243) (lf 83567380365336)) (node (node (lf 12282159251) (lf 8855301945472603127860) (lf 12282159251) (lf 12282159251)) (lf 59928551661581) (lf 139105067245789) (lf 1135009371618508858)) (node (node (lf 4362346525) (lf 1117024662405972080) (lf 4362346525) (lf 4362346525)) (lf 1108003719927611542) (lf 3490077) (lf 9150548910053085855760)) (node (node (lf 63225878437907) (lf 1605700) (lf 63225878437907) (lf 63225878437907)) (lf 1925227) (lf 3391835) (lf 9150503878454858579992)))) (node (node (node (node (lf 1204363) (lf 1116978477548273692) (lf 1204363) (lf 1204363)) (node (lf 65424633258007) (lf 8707773037675025088580) (lf 65424633258007) (lf 65424633258007)) (lf 68726792233005) (lf 3178861)) (node (node (lf 1187857) (lf 136352864600108) (lf 1187857) (lf 1187857)) (lf 118211393167559) (lf 9298276040563618513076) (lf 1134996726765027356)) (node (node (lf 10537361555) (lf 9150548929844295155764) (lf 10537361555) (lf 10537361555)) (lf 1504262753983479878) (lf 2056439) (lf 1117024659922944112)) (node (node (lf 2408502) (lf 107761535320076) (lf 2408502) (lf 2408502)) (lf 6241869901) (lf 3391789) (lf 927825091356885016))) (node (node (node (lf 2885787659) (lf 900819991501651996) (lf 2885787659) (lf 2885787659)) (lf 2039989) (lf 1957999) (lf 3375485)) (node (node (lf 12013756563) (lf 9150395804158429397038) (lf 12013756563) (lf 12013756563)) (lf 13490503876) (lf 991351) (lf 810743601377476654)) (node (node (lf 86322065875085) (lf 963880284305670208) (lf 86322065875085) (lf 86322065875085)) (lf 8929206034056095482002) (lf 17249050865) (lf 9150269686876188377104)) (node (node (lf 59926403964941) (lf 97866467393556) (lf 59926403964941) (lf 59926403964941)) (lf 16980353229) (lf 3522875) (lf 900818891721572376))) (node (node (node (lf 24740152582155) (lf 8043699236229295472668) (lf 24740152582155) (lf 24740152582155)) (lf 138001260109979) (lf 7584211053) (lf 783715955024183312)) (node (node (lf 10537312389) (lf 9150666020136072118318) (lf 10537312389) (lf 10537312389)) (lf 8634004080183119200394) (lf 16846250203) (lf 1135006070465912884)) (node (node (lf 221199) (lf 1117004871196672076) (lf 221199) (lf 221199)) (lf 134155184144532) (lf 3326217) (lf 8855247882485865283600)) (node (node (lf 16174817455) (lf 107763548586026) (lf 16174817455) (lf 16174817455)) (lf 1990851) (lf 3342667) (lf 7527136356769936703512))) (node (node (node (lf 918820095555379338) (lf 927840484519739436) (lf 918820095555379338) (lf 918820095555379338)) (lf 680003) (lf 9224480056519836713138) (lf 837759151089598488)) (node (node (lf 14429905047) (lf 927851486481334324) (lf 14429905047) (lf 14429905047)) (lf 12249124504285601103884) (lf 141304224653533) (lf 927847087293972544)) (node (node (lf 270361) (lf 9298086866831360507980) (lf 270361) (lf 270361)) (lf 991257) (lf 3473695) (lf 6641530511643681980440)) (node (node (lf 8929043885775664726162) (lf 1622086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16040960235) (lf 3375457) (lf 8855401009271242670104)))) (node (node (node (node (lf 10000375941) (lf 7527055294175667142684) (lf 10000375941) (lf 10000375941)) (node (lf 135252212596886) (lf 120959835799626) (lf 135252212596886) (lf 135252212596886)) (lf 132507057873101) (lf 3375473)) (node (node (lf 10805715085) (lf 1117004865827602476) (lf 10805715085) (lf 10805715085)) (lf 118210990497927) (lf 7986667575) (lf 102265520603180)) (node (node (lf 12550627475) (lf 9298140896832749518900) (lf 12550627475) (lf 12550627475)) (lf 113813011087502) (lf 2105473) (lf 684626311150501904)) (node (node (lf 10994736881380184383498) (lf 134149814779916) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 51133398229021) (lf 3440943) (lf 1116976278525018136))) (node (node (node (lf 9597722763) (lf 7896071240443822080028) (lf 9597722763) (lf 9597722763)) (lf 16711688345) (lf 7449960495) (lf 3539325)) (node (node (lf 1220629) (lf 918844286823923758) (lf 1220629) (lf 1220629)) (lf 50033081294923) (lf 140754200477940) (lf 918829992434565166)) (node (node (lf 121506840682645) (lf 7896125303430559924288) (lf 121506840682645) (lf 121506840682645)) (lf 16443400389) (lf 3162371) (lf 7084252365015470014480)) (node (node (lf 3154468879) (lf 129752305074196) (lf 3154468879) (lf 3154468879)) (lf 761889) (lf 3440961) (lf 8855247886883911794712))) (node (node (node (lf 42334217805837) (lf 8043744272225569259548) (lf 42334217805837) (lf 42334217805837)) (lf 137451504222362) (lf 140753663541484) (lf 864780748316999696)) (node (node (lf 3691192343) (lf 900822192135553076) (lf 3691192343) (lf 3691192343)) (lf 51132458688581) (lf 68727732019293) (lf 1080963977066709046)) (node (node (lf 1319063) (lf 1135020369217814606) (lf 1319063) (lf 1319063)) (lf 7986667591) (lf 3457297) (lf 7527136352371890192400)) (node (node (lf 1974417) (lf 111062620389426) (lf 1974417) (lf 1974417)) (lf 15906676933) (lf 3408207) (lf 963880281621315608))) (node (node (node (lf 1140973579) (lf 1116991671687872556) (lf 1140973579) (lf 1140973579)) (lf 1728707) (lf 139104933028083) (lf 1080953530968047640)) (node (node (lf 204823) (lf 1117002670831239220) (lf 204823) (lf 204823)) (lf 121509793849485) (lf 1153060609606975708) (lf 112163609141324)) (node (node (lf 10805813401) (lf 9150566957436944203852) (lf 10805813401) (lf 10805813401)) (lf 12765696388745191374874) (lf 3195173) (lf 7526974227183351070744)) (node (node (lf 3557187605) (lf 134153975529546) (lf 3557187605) (lf 3557187605)) (lf 16040943819) (lf 3490145) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 1106053) (lf 864776894657429532) (lf 1106053) (lf 1106053)) (node (lf 16443154611) (lf 120960372670546) (lf 16443154611) (lf 16443154611)) (lf 9224444023324234301610) (lf 3260771)) (node (node (lf 9731956871) (lf 963875879145439276) (lf 9731956871) (lf 9731956871)) (lf 15369576645) (lf 16980582645) (lf 783715955829489692)) (node (node (lf 87971199107220) (lf 9150503893848021368884) (lf 87971199107220) (lf 87971199107220)) (lf 1062970472097464516) (lf 1056879) (lf 136352864600131)) (node (node (lf 864779649611399312) (lf 8855419057754612645974) (lf 864779649611399312) (lf 864779649611399312)) (lf 138003407790235) (lf 3162407) (lf 9297861658262689251352))) (node (node (node (lf 13355901063) (lf 7527082315773431414812) (lf 13355901063) (lf 13355901063)) (lf 1499289) (lf 139104127590605) (lf 3539313)) (node (node (lf 5570453523) (lf 1135026961187029036) (lf 5570453523) (lf 5570453523)) (lf 8486466157489772093634) (lf 16577880279) (lf 113260637044780)) (node (node (lf 8043618171440365453450) (lf 1135017069474971702) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 63228026183699) (lf 8658034801) (lf 7084234350616960499728)) (node (node (lf 837765199679471754) (lf 111060070252556) (lf 837765199679471754) (lf 837765199679471754)) (lf 68725718491165) (lf 3359031) (lf 7895990173451506008088))) (node (node (node (lf 13624270987) (lf 963880281889751068) (lf 13624270987) (lf 13624270987)) (lf 67623924949035) (lf 16040943823) (lf 3539327)) (node (node (lf 99516339626131) (lf 9150503890549486485550) (lf 99516339626131) (lf 99516339626131)) (lf 129206509478091) (lf 8255135803) (lf 1135002774548742190)) (node (node (lf 990879889489084564) (lf 8855401031261475225664) (lf 990879889489084564) (lf 990879889489084564)) (lf 16443482261) (lf 3318163) (lf 1080943082922672144)) (node (node (lf 16040452239) (lf 97867943788586) (lf 16040452239) (lf 16040452239)) (lf 1990885) (lf 3178821) (lf 7600896311467144855576))) (node (node (node (lf 112710479093899) (lf 9298275991627431346204) (lf 112710479093899) (lf 112710479093899)) (lf 175930450911264) (lf 16846332147) (lf 1116982327450206224)) (node (node (lf 10268893319) (lf 7600923348458071916596) (lf 10268893319) (lf 10268893319)) (lf 59928551710733) (lf 14020102025499227553884) (lf 981886984287633466)) (node (node (lf 87971266216078) (lf 1080983770759037018) (lf 87971266216078) (lf 87971266216078)) (lf 118211594469526) (lf 3375389) (lf 8043699229632225706000)) (node (node (lf 30240126951443) (lf 120958225186866) (lf 30240126951443) (lf 30240126951443)) (lf 135255904018630) (lf 3277139) (lf 7896125281440327368728)))) (node (node (node (node (lf 1138823) (lf 963856087935975452) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 134156257230956) (lf 1499191) (lf 1499191)) (lf 68727060930637) (lf 3260777)) (node (node (lf 11745222791) (lf 113263120072748) (lf 11745222791) (lf 11745222791)) (lf 8412634141899923931268) (lf 139104664461493) (lf 927831143905607708)) (node (node (lf 3959644179) (lf 9150512901047276126260) (lf 3959644179) (lf 3959644179)) (lf 8707854107422429315212) (lf 2105595) (lf 1080977171206242382)) (node (node (lf 2392116) (lf 81373255860236) (lf 2392116) (lf 2392116)) (lf 1126020867820175514) (lf 3244331) (lf 864774695634173976))) (node (node (node (lf 2162712) (lf 8855247889082935050268) (lf 2162712) (lf 2162712)) (lf 12953493657) (lf 1135039063399416012) (lf 3449251)) (node (node (lf 14161191059) (lf 7084360467899201519662) (lf 14161191059) (lf 14161191059)) (lf 8486466157489704943750) (lf 16577650871) (lf 136350381572140)) (node (node (lf 85837127537679366701088780) (lf 1135017069743407162) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 14430134419) (lf 8657969217) (lf 7895891089861657165840)) (node (node (lf 8633913991695749628042) (lf 129751768203276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 139103053766861) (lf 3391803) (lf 9297942723055982067736))) (node (node (node (lf 7453250302387237781643) (lf 1135017067730141212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1414197357163397146) (lf 16040714415) (lf 734170311808974864)) (node (node (lf 10268876933) (lf 9298122879135705120814) (lf 10268876933) (lf 10268876933)) (lf 129207314800843) (lf 16980598971) (lf 1116991674574110772)) (node (node (lf 270363) (lf 963882483865796684) (lf 270363) (lf 270363)) (lf 134155184259220) (lf 3178761) (lf 7527082309176361648144)) (node (node (lf 1433745) (lf 120957688315946) (lf 1433745) (lf 1433745)) (lf 1892515) (lf 3342661) (lf 9150422813661565763608))) (node (node (node (lf 112710479093893) (lf 864790088797028396) (lf 112710479093893) (lf 112710479093893)) (lf 565315) (lf 16846315731) (lf 107212584615960)) (node (node (lf 14429642899) (lf 9150449850652492824628) (lf 14429642899) (lf 14429642899)) (lf 59929625468941) (lf 139105067180253) (lf 109964049014848)) (node (node (lf 270365) (lf 1135039060915486832) (lf 270365) (lf 270365)) (lf 991319) (lf 3522845) (lf 9298140877041540218896)) (node (node (lf 102816619585683) (lf 120959433146436) (lf 102816619585683) (lf 102816619585683)) (lf 7315742795) (lf 3473755) (lf 9298077831044803428376)))) (node (node (node (node (lf 1335435) (lf 1134992876326191132) (lf 1335435) (lf 1335435)) (node (lf 1396180759362289686) (lf 120959433146436) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 13429734148749316948012) (lf 3244397)) (node (node (lf 1140973581) (lf 138551887888428) (lf 1140973581) (lf 1140973581)) (lf 127007486189767) (lf 8121147479) (lf 95668450738220)) (node (node (lf 10537361547) (lf 9298122882434240004148) (lf 10537361547) (lf 10537361547)) (lf 1504262753983479822) (lf 2056431) (lf 1135039058432458864)) (node (node (lf 1400875) (lf 1146892) (lf 1400875) (lf 1400875)) (lf 8389369947) (lf 3457325) (lf 963853888912719896))) (node (node (node (lf 5033271307) (lf 900822190524940316) (lf 5033271307) (lf 5033271307)) (lf 16711590041) (lf 7584211051) (lf 3391869)) (node (node (lf 14161240211) (lf 9297969756748374245422) (lf 14161240211) (lf 14161240211)) (lf 1646790) (lf 991349) (lf 819750800632234030)) (node (node (lf 121506572230805) (lf 1080973874617516096) (lf 121506572230805) (lf 121506572230805)) (lf 14832787653) (lf 17249050817) (lf 9297843639466133225488)) (node (node (lf 7315234829) (lf 97866467393556) (lf 7315234829) (lf 7315234829)) (lf 14832738461) (lf 3350935) (lf 7527082313574408159256))) (node (node (node (lf 24740957921293) (lf 8855355975473992138780) (lf 24740957921293) (lf 24740957921293)) (lf 102816283967642) (lf 1657395039200723052) (lf 810737552788455440)) (node (node (lf 12147990677) (lf 9298239972726016966702) (lf 12147990677) (lf 12147990677)) (lf 8634058123378647646346) (lf 16846119099) (lf 837769597188259894)) (node (node (lf 188431) (lf 1135019269706186828) (lf 188431) (lf 188431)) (lf 1761367) (lf 3195149) (lf 9150395787665754980368)) (node (node (lf 16174669969) (lf 120957688315946) (lf 16174669969) (lf 16174669969)) (lf 1990819) (lf 3391821) (lf 8855301930079440338968))) (node (node (node (lf 918820095354028164) (lf 963869282075574316) (lf 918820095354028164) (lf 918820095354028164)) (lf 1614019) (lf 2007157) (lf 109962102767640)) (node (node (lf 7896026202252887867526) (lf 963880283500363828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 130305886871749) (lf 139104664527069) (lf 981890282822516800)) (node (node (lf 4362346513) (lf 8043744298613848326220) (lf 4362346513) (lf 4362346513)) (lf 1794139) (lf 3490079) (lf 6862891440528599253016)) (node (node (lf 8929061900174174208146) (lf 120959567364166) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16846266603) (lf 3408225) (lf 9298122867041077215256)))) (node (node (node (node (lf 13221601413) (lf 9150368772665060474908) (lf 13221601413) (lf 13221601413)) (node (lf 1499317) (lf 129755928952906) (lf 1499317) (lf 1499317)) (lf 139104127639757) (lf 3408241)) (node (node (lf 87970662170764) (lf 1080977167783411756) (lf 87970662170764) (lf 87970662170764)) (lf 127007083520135) (lf 13798705064518622036022) (lf 105564055535660)) (node (node (lf 14698111123) (lf 9150666023434607001652) (lf 14698111123) (lf 14698111123)) (lf 130855776895118) (lf 8658067577) (lf 6420151563962208682000)) (node (node (lf 102816082649227) (lf 7453367388276404027404) (lf 102816082649227) (lf 102816082649227)) (lf 68725718605853) (lf 3457327) (lf 1134990677302935576))) (node (node (node (lf 10403029131) (lf 8043645193033766928412) (lf 10403029131) (lf 10403029131)) (lf 2039961) (lf 7449731119) (lf 3359103)) (node (node (lf 29139004497941) (lf 1080973873409556526) (lf 29139004497941) (lf 29139004497941)) (lf 99740291179273090748661770) (lf 2056315) (lf 927837191689322542)) (node (node (lf 121506840682637) (lf 8043699256020504772672) (lf 121506840682637) (lf 121506840682637)) (lf 14161584277) (lf 3195139) (lf 900805697044971536)) (node (node (lf 7449468971) (lf 134150351650836) (lf 7449468971) (lf 7449468971)) (lf 193522637176864) (lf 3473729) (lf 9150395792063801491480))) (node (node (node (lf 9887797121270329483274) (lf 8855401011470265925660) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1126002723126591642) (lf 7852679251) (lf 927831143100301328)) (node (node (lf 5838675991) (lf 9150422829054728552500) (lf 5838675991) (lf 5838675991)) (lf 59928551710789) (lf 68727329366109) (lf 1135007172595253302)) (node (node (lf 1319055) (lf 981902379933450326) (lf 1319055) (lf 1319055)) (lf 12618104419007622332438) (lf 3490065) (lf 918844284810657808)) (node (node (lf 16174817425) (lf 1458226) (lf 16174817425) (lf 16174817425)) (lf 16443547845) (lf 3457359) (lf 1080973871933161496))) (node (node (node (lf 3154255887) (lf 1135006070465789996) (lf 3154255887) (lf 3154255887)) (lf 1613893) (lf 16712114419) (lf 1080947480969371672)) (node (node (lf 204821) (lf 1135017069340753972) (lf 204821) (lf 204821)) (lf 130305886871693) (lf 1153060609606910172) (lf 113263120769102)) (node (node (lf 10805813393) (lf 9298140910026889052236) (lf 10805813393) (lf 10805813393)) (lf 12765696388745191309338) (lf 3227941) (lf 7895909108658213191704)) (node (node (lf 7852171315) (lf 1720402) (lf 7852171315) (lf 7852171315)) (lf 16040943787) (lf 3514795) (lf 9298239960631389061144))))) (node (node (node (node (node (lf 1138821) (lf 109961632120860) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 134154512400466) (lf 134702322573461) (lf 134702322573461)) (lf 1941613) (lf 3309923)) (node (node (lf 13892722831) (lf 1080969471201902636) (lf 13892722831) (lf 13892722831)) (lf 13490495621) (lf 16712114405) (lf 837759151358033948)) (node (node (lf 1269787) (lf 9298077846437966217268) (lf 1269787) (lf 1269787)) (lf 990904631520952460) (lf 1007727) (lf 136352865214584)) (node (node (lf 1400995) (lf 9298276023513268551766) (lf 1400995) (lf 1400995)) (lf 1126020867820241098) (lf 3227943) (lf 783709901133545496))) (node (node (node (lf 108861718642823) (lf 7600869292068403839004) (lf 108861718642823) (lf 108861718642823)) (lf 2039991) (lf 9298240007368016167116) (lf 3277173)) (node (node (lf 10134659219) (lf 1117024657037197356) (lf 10134659219) (lf 10134659219)) (lf 7896134315035445444742) (lf 16577880247) (lf 117658683621420)) (node (node (lf 1286173) (lf 918844287629230138) (lf 1286173) (lf 1286173)) (lf 12470512451469747699730) (lf 1056889) (lf 900803498021683216)) (node (node (lf 1053944579064422562) (lf 8117477196528920117260) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832853197) (lf 3424567) (lf 8043564126041450856472))) (node (node (node (lf 11476885643) (lf 981894680399265820) (lf 11476885643) (lf 11476885643)) (lf 1414162721943142426) (lf 16040943791) (lf 89620667195420)) (node (node (lf 10537312403) (lf 9298077843139431333934) (lf 10537312403) (lf 10537312403)) (lf 113813212455051) (lf 16980599027) (lf 837768497676632116)) (node (node (lf 990879889489084556) (lf 9298140903429819285568) (lf 990879889489084556) (lf 990879889489084556)) (lf 16443285653) (lf 3326211) (lf 9150368766067990708240)) (node (node (lf 131403384971407) (lf 107763548586026) (lf 131403384971407) (lf 131403384971407)) (lf 1876131) (lf 3195205) (lf 7896044216647034552344))) (node (node (node (lf 86321394720901) (lf 810743593928343596) (lf 86321394720901) (lf 86321394720901)) (lf 175930450911264) (lf 16443662515) (lf 1134996725959720976)) (node (node (lf 12282175639) (lf 7896071253637961613364) (lf 12282175639) (lf 12282175639)) (lf 59929625468997) (lf 14020102025498824900700) (lf 1080966176089964602)) (node (node (lf 2214830105) (lf 1117012567778066522) (lf 2214830105) (lf 2214830105)) (lf 135254360342678) (lf 3391773) (lf 9150503874056812068880)) (node (node (lf 63225610018867) (lf 134152364916786) (lf 63225610018867) (lf 63225610018867)) (lf 2949232) (lf 3424599) (lf 8043699234030272217112)))) (node (node (node (node (lf 1204359) (lf 981870486713892892) (lf 1204359) (lf 1204359)) (node (lf 3691405335) (lf 111063828348996) (lf 3691405335) (lf 3691405335)) (lf 68727060930605) (lf 3309929)) (node (node (lf 13892706439) (lf 117661166649388) (lf 13892706439) (lf 13892706439)) (lf 1630279) (lf 16980549813) (lf 981874339434151964)) (node (node (lf 3959644171) (lf 9298086853637220974644) (lf 3959644171) (lf 3959644171)) (lf 1062970472097415308) (lf 2105591) (lf 1080983768276009050)) (node (node (lf 19596214316) (lf 93467883945996) (lf 19596214316) (lf 19596214316)) (lf 1126020317460381850) (lf 3309867) (lf 109961363685400))) (node (node (node (lf 17716936720) (lf 9150395794262824747036) (lf 17716936720) (lf 17716936720)) (lf 16711688373) (lf 1135037413930598604) (lf 3187075)) (node (node (lf 12013723795) (lf 900818893197967406) (lf 12013723795) (lf 12013723795)) (lf 13490503876) (lf 9150697582724241866934) (lf 136352529055788)) (node (node (lf 10478164982626875818004) (lf 9150503897146556252218) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16309248211) (lf 1056833) (lf 8043465042451602014224)) (node (node (lf 3020251149) (lf 134149814779916) (lf 3020251149) (lf 3020251149)) (lf 121510733389981) (lf 3440955) (lf 6862999526919656341528))) (node (node (node (lf 1155085) (lf 7600977378459460927516) (lf 1155085) (lf 1155085)) (lf 102816351084699) (lf 8855513644349823500462) (lf 734172510832263184)) (node (node (lf 12147957909) (lf 9150566940944269787182) (lf 12147957909) (lf 12147957909)) (lf 8634058124478226456770) (lf 16846315739) (lf 1116999922052169780)) (node (node (lf 270351) (lf 981896882375311436) (lf 270351) (lf 270351)) (lf 134154513055892) (lf 3211529) (lf 7896017190651223769104)) (node (node (lf 1974447) (lf 129753781469226) (lf 1974447) (lf 1974447)) (lf 1990891) (lf 3260743) (lf 9297996766251510611992))) (node (node (node (lf 702640716170477700) (lf 109963242799148) (lf 702640716170477700) (lf 702640716170477700)) (lf 581699) (lf 16846315699) (lf 783715955561054232)) (node (node (lf 12282159239) (lf 9298023803242437673012) (lf 12282159239) (lf 12282159239)) (lf 12249124496039062568972) (lf 141304224719085) (lf 918839888039215168)) (node (node (lf 2214797329) (lf 1135043458961997944) (lf 2214797329) (lf 2214797329)) (lf 712729) (lf 3359007) (lf 702645107706527768)) (node (node (lf 6863008549520194945170) (lf 129755526299716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315742763) (lf 3490139) (lf 8855364980474223640600)))) (node (node (node (node (lf 1335443) (lf 7084333436405832597532) (lf 1335443) (lf 1335443)) (node (lf 12282388631) (lf 129755526299716) (lf 12282388631) (lf 12282388631)) (lf 13429788191944845393964) (lf 3309933)) (node (node (lf 1224996691971784716) (lf 981896874993221676) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 113812943986823) (lf 8121147447) (lf 98966985670700)) (node (node (lf 12550643867) (lf 8855419039062914973748) (lf 12550643867) (lf 12550643867)) (lf 1504262753983447054) (lf 2023663) (lf 1135043456478969976)) (node (node (lf 32438747504683) (lf 120955675049996) (lf 32438747504683) (lf 32438747504683)) (lf 6241869853) (lf 3359023) (lf 981868287690637336))) (node (node (node (lf 2885902347) (lf 900825489059872796) (lf 2885902347) (lf 2885902347)) (lf 1581209) (lf 7584211023) (lf 3416479)) (node (node (lf 14161436819) (lf 9150449847353957941294) (lf 14161436819) (lf 14161436819)) (lf 1646788) (lf 16712130805) (lf 837765199141748782)) (node (node (lf 121506572230797) (lf 1117002671636545600) (lf 121506572230797) (lf 121506572230797)) (lf 16443482323) (lf 17249018097) (lf 702640709660016656)) (node (node (lf 1351139264859291660) (lf 1212436) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 16980353181) (lf 3375425) (lf 7600869289869380583448))) (node (node (node (lf 42333143965709) (lf 9150503880653881835548) (lf 42333143965709) (lf 42333143965709)) (lf 137451504287914) (lf 16175194349) (lf 819744752043212816)) (node (node (lf 6641530511650192507012) (lf 9298276001523035996206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8634058124478159274122) (lf 9298289549712696230074) (lf 864791194952532022)) (node (node (lf 1288047087359016974) (lf 1080977173689270350) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 5839151175) (lf 3293453) (lf 9297969740255699828752)) (node (node (lf 1581201) (lf 134151828045866) (lf 1581201) (lf 1581201)) (lf 8929278100447367282850) (lf 3490125) (lf 9150449835259330035736))) (node (node (node (lf 918820095555379332) (lf 981883680853491756) (lf 918820095555379332) (lf 918820095555379332)) (lf 1630403) (lf 68727597867061) (lf 109964250251288)) (node (node (lf 1253401) (lf 981894682009878580) (lf 1253401) (lf 1253401)) (lf 112713566560397) (lf 9445872513900345131228) (lf 1080969474624847936)) (node (node (lf 270353) (lf 8855401037858544992332) (lf 270353) (lf 270353)) (lf 67626206978123) (lf 3522847) (lf 7084252369413516525592)) (node (node (lf 8929061901273685835922) (lf 1654858) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15906726091) (lf 3440993) (lf 8855419023669752184856)))) (node (node (node (node (lf 13221666949) (lf 9297942725255005323292) (lf 13221666949) (lf 13221666949)) (node (lf 1581239) (lf 8707854105766852788298) (lf 1581239) (lf 1581239)) (lf 139104396091621) (lf 3457393)) (node (node (lf 1543675923) (lf 1080981565829988396) (lf 1543675923) (lf 1543675923)) (lf 127008023109831) (lf 16712130803) (lf 13423108140)) (node (node (lf 12550627467) (lf 9298239976024551850036) (lf 12550627467) (lf 12550627467)) (lf 130855776862350) (lf 8658067569) (lf 6641512492847125954576)) (node (node (lf 129205167055019) (lf 107761535320076) (lf 129205167055019) (lf 129205167055019)) (lf 8389369933) (lf 3522863) (lf 6641611576436974796824))) (node (node (node (lf 11476770955) (lf 9150449837458353291292) (lf 11476770955) (lf 11476770955)) (lf 1116998272919437464) (lf 16175194347) (lf 3383707)) (node (node (lf 1243008891927830546) (lf 1117002670428586030) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 99740291233316286277107722) (lf 8389615707) (lf 963865988708352046)) (node (node (lf 121506572181645) (lf 8855355995265201438784) (lf 121506572181645) (lf 121506572181645)) (lf 16443400341) (lf 3219847) (lf 7526974222785304559632)) (node (node (lf 1360147563759878158) (lf 120956211920916) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 194621209395266) (lf 3506497) (lf 9297969744653746339864))) (node (node (node (lf 9887797121271134789642) (lf 9150566931048665137180) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1581121) (lf 7986896947) (lf 963859940119330832)) (node (node (lf 3691175955) (lf 9297996781644673400884) (lf 3691175955) (lf 3691175955)) (lf 42336231399437) (lf 114852675792889672658419804) (lf 864793393975787578)) (node (node (lf 1269911) (lf 1080981571735781462) (lf 1269911) (lf 1269911)) (lf 135804116164807) (lf 3522833) (lf 1080973871396290576)) (node (node (lf 131954281660560) (lf 120958225186866) (lf 131954281660560) (lf 131954281660560)) (lf 134156258156740) (lf 3490127) (lf 1117002668952191000))) (node (node (node (lf 5301739535) (lf 109963645501484) (lf 5301739535) (lf 5301739535)) (lf 178125984538690) (lf 16980549875) (lf 1134996726496591896)) (node (node (lf 270361) (lf 7896125296833490157620) (lf 270361) (lf 270361)) (lf 130306960629957) (lf 1139548161054703836) (lf 117661167280214)) (node (node (lf 12953329821) (lf 9150666036628746534988) (lf 12953329821) (lf 12953329821)) (lf 121510733439179) (lf 3260709) (lf 8043483061248158040088)) (node (node (lf 7852171285) (lf 1802332) (lf 7852171285) (lf 7852171285)) (lf 16846250187) (lf 3539297) (lf 9298275989428408090648))))) (node (node (node (node (node (lf 1204357) (lf 918820090991181852) (lf 1204357) (lf 1204357)) (node (lf 16443154581) (lf 129757136912476) (lf 16443154581) (lf 16443154581)) (lf 68727060930667) (lf 3178857)) (node (node (lf 11745222795) (lf 1116998268757737516) (lf 11745222795) (lf 11745222795)) (lf 15369609413) (lf 16712114357) (lf 864780749122306076)) (node (node (lf 3959660571) (lf 7896134304032744914996) (lf 3959660571) (lf 3959660571)) (lf 1062962225558880396) (lf 974959) (lf 138551887888451)) (node (node (lf 1466531) (lf 9150666044325327929434) (lf 1466531) (lf 1466531)) (lf 990912328639266970) (lf 3309863) (lf 810731499300421656))) (node (node (node (lf 17716936720) (lf 7896017197248293535772) (lf 17716936720) (lf 17716936720)) (lf 16711606425) (lf 1135039063399416036) (lf 3252619)) (node (node (lf 10403094675) (lf 1135039055815114796) (lf 10403094675) (lf 10403094675)) (lf 8486430125394151096454) (lf 16577781975) (lf 119857706909740)) (node (node (lf 51129237020685) (lf 1080973874214862906) (lf 51129237020685) (lf 51129237020685)) (lf 14698602707) (lf 8658034753) (lf 7526956208386795044880)) (node (node (lf 1053937981793255562) (lf 8707773006888699510796) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16980353243) (lf 3522871) (lf 8855220865286147522584))) (node (node (node (lf 13624369291) (lf 1080973872201596956) (lf 13624369291) (lf 13624369291)) (lf 1414197357163462698) (lf 16040911055) (lf 10939293740)) (node (node (lf 99516339658901) (lf 9298086850338686091310) (lf 99516339658901) (lf 99516339658901)) (lf 129207314784459) (lf 16980599019) (lf 981883685752750132)) (node (node (lf 990878240020267148) (lf 9150666030031676768320) (lf 990878240020267148) (lf 990878240020267148)) (lf 134155184259268) (lf 3482023) (lf 7084360451406527102992)) (node (node (lf 130853629149326) (lf 111062083518506) (lf 130853629149326) (lf 130853629149326)) (lf 1925351) (lf 3227973) (lf 8043618169236979400728))) (node (node (node (lf 112709673787525) (lf 1116988373152940076) (lf 112709673787525) (lf 112709673787525)) (lf 1581217) (lf 16577880275) (lf 89620398571544)) (node (node (lf 14429659287) (lf 8043645206227906461748) (lf 14429659287) (lf 14429659287)) (lf 51132458639373) (lf 139105067245805) (lf 1116994973108994106)) (node (node (lf 2214830097) (lf 1135026966287581274) (lf 2214830097) (lf 2214830097)) (lf 135254360244374) (lf 3473693) (lf 9298077826646756917264)) (node (node (lf 32439284424723) (lf 111063828348996) (lf 32439284424723) (lf 32439284424723)) (lf 2949240) (lf 3359067) (lf 8855355973274968883224)))) (node (node (node (node (lf 1335431) (lf 1080949679992438812) (lf 1335431) (lf 1335431)) (node (lf 7986405427) (lf 8117477227315245695044) (lf 7986405427) (lf 7986405427)) (lf 62129722466349) (lf 3342697)) (node (node (lf 13892968591) (lf 131954818023468) (lf 13892968591) (lf 13892968591)) (lf 179226167271490) (lf 16443547829) (lf 1080953531236483100)) (node (node (lf 6107389979) (lf 8855401024664405458996) (lf 6107389979) (lf 6107389979)) (lf 1695823) (lf 2105583) (lf 1135026963804553306)) (node (node (lf 2408494) (lf 97865930522636) (lf 2408494) (lf 2408494)) (lf 1810525) (lf 3375405) (lf 918817891967926296))) (node (node (node (lf 1138699) (lf 9297969746852769595420) (lf 1138699) (lf 1138699)) (lf 1482905) (lf 1135039063399366860) (lf 3219847)) (node (node (lf 14161207443) (lf 7527082325669036064814) (lf 14161207443) (lf 14161207443)) (lf 13490503876) (lf 2039929) (lf 138549404860460)) (node (node (lf 10478164982626875817996) (lf 918844288031883328) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 14698569875) (lf 17249050873) (lf 8855121781696298680336)) (node (node (lf 7315234859) (lf 8707854071681992327180) (lf 7315234859) (lf 7315234859)) (lf 139103053766813) (lf 3506491) (lf 7084360455804573614104))) (node (node (node (lf 15944059559947) (lf 7896125283639350624284) (lf 15944059559947) (lf 15944059559947)) (lf 138001260109995) (lf 1974385) (lf 89619861700624)) (node (node (lf 99516339626117) (lf 9298140893534214635566) (lf 99516339626117) (lf 99516339626117)) (lf 8043708269824413548682) (lf 16846315707) (lf 1135006073083625524)) (node (node (lf 221207) (lf 1080976074177642572) (lf 221207) (lf 221207)) (lf 1098999269451923604) (lf 3293449) (lf 8043591143241168617488)) (node (node (lf 12953444497) (lf 134151828045866) (lf 12953444497) (lf 12953444497)) (lf 1925283) (lf 3162443) (lf 900825488791437336))) (node (node (node (lf 918813498284261508) (lf 918833285130780716) (lf 918813498284261508) (lf 918813498284261508)) (lf 614467) (lf 16309182643) (lf 810737553325326360)) (node (node (lf 14429642887) (lf 918844287226576948) (lf 14429642887) (lf 14429642887)) (lf 12249124504285601153036) (lf 141304224719069) (lf 918841539252813888)) (node (node (lf 4362346521) (lf 8043708269816829296716) (lf 4362346521) (lf 4362346521)) (lf 8120885273) (lf 3408159) (lf 6420169582758764707864)) (node (node (lf 8929061901273753084066) (lf 134153572876356) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7181262891) (lf 3318163) (lf 9298086838244058185752)))) (node (node (node (node (lf 7158066364012550996100) (lf 900815593455075356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16577388723) (lf 8707854102468317904964) (lf 16577388723) (lf 16577388723)) (lf 139104396091627) (lf 3285391)) (node (node (lf 9731956877) (lf 1080976068271767596) (lf 9731956877) (lf 9731956877)) (lf 127008023060679) (lf 7986896951) (lf 100066497314860)) (node (node (lf 14698127515) (lf 9150566944242804670516) (lf 14698127515) (lf 14698127515)) (lf 130855776895174) (lf 140754267586798) (lf 5756068777307456864272)) (node (node (lf 58827831894059) (lf 129751768203276) (lf 58827831894059) (lf 58827831894059)) (lf 68725718605901) (lf 3408175) (lf 1080947480969183256))) (node (node (node (lf 5033517067) (lf 7527136358968959959068) (lf 5033517067) (lf 5033517067)) (lf 2040001) (lf 7584210991) (lf 3506557)) (node (node (lf 7748434236364146507923) (lf 9298023799943902789678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1663051) (lf 17249018101) (lf 864786796906020910)) (node (node (lf 88521223348365) (lf 1135017070146060352) (lf 88521223348365) (lf 88521223348365)) (lf 14832787605) (lf 17249018049) (lf 6641530507245635469328)) (node (node (lf 1433647) (lf 120956211920916) (lf 1433647) (lf 1433647)) (lf 139103053652125) (lf 3408193) (lf 7896017195049270280216))) (node (node (node (lf 42334217707533) (lf 9298077833243826683932) (lf 42334217707533) (lf 42334217707533)) (lf 137451504287898) (lf 17248952557) (lf 837759150552727568)) (node (node (lf 1677910035) (lf 9150404814656219037748) (lf 1677910035) (lf 1677910035)) (lf 1679437) (lf 2072701) (lf 981884785264377910)) (node (node (lf 1319067) (lf 1117005970708299854) (lf 1319067) (lf 1319067)) (lf 7986667603) (lf 3375377) (lf 900825488254566416)) (node (node (lf 1974465) (lf 107764085456946) (lf 1974465) (lf 1974465)) (lf 16443613413) (lf 3359055) (lf 918844285347528728))) (node (node (node (lf 1171471) (lf 1080962874132037676) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 1675407239156768882) (lf 918823944382414872)) (node (node (lf 1677910037) (lf 1080973873812209716) (lf 1677910037) (lf 1677910037)) (lf 130306960629963) (lf 1153060609606975724) (lf 1135012670153392192)) (node (node (lf 532513) (lf 9150548943038434689100) (lf 532513) (lf 532513)) (lf 51133398212635) (lf 3178789) (lf 900805697581842456)) (node (node (lf 1482805) (lf 120959835799626) (lf 1482805) (lf 1482805)) (lf 15906726059) (lf 3473761) (lf 9298140881439586730008)))) (node (node (node (node (lf 107762072780933) (lf 7084360458003596869660) (lf 107762072780933) (lf 107762072780933)) (node (lf 12953510041) (lf 129757136912476) (lf 12953510041) (lf 12953510041)) (lf 132507057823949) (lf 3482023)) (node (node (lf 3422724115) (lf 1117010363385823276) (lf 3422724115) (lf 3422724115)) (lf 118211393151111) (lf 16712130791) (lf 13423370284)) (node (node (lf 14698111115) (lf 9298276004821570879540) (lf 14698111115) (lf 14698111115)) (lf 1071970524325265550) (lf 1056893) (lf 6715299469142098378768)) (node (node (lf 129204361715851) (lf 8117450174931155845132) (lf 129204361715851) (lf 129204361715851)) (lf 6241755165) (lf 3375413) (lf 7527055291976643887128))) (node (node (node (lf 13624254603) (lf 918844285615964188) (lf 13624254603) (lf 13624254603)) (lf 1531963) (lf 16175194343) (lf 3473791)) (node (node (lf 1243022086067363858) (lf 1135017068938100782) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 99740291233317385788735498) (lf 8389615675) (lf 981880387217866798)) (node (node (lf 720662262378037388) (lf 9150503900445091135552) (lf 720662262378037388) (lf 720662262378037388)) (lf 16443482309) (lf 3285391) (lf 810727101253910544)) (node (node (lf 11745452175) (lf 129752305074196) (lf 11745452175) (lf 11745452175)) (lf 1892581) (lf 3522881) (lf 7527091320773662916632))) (node (node (node (lf 86321394720907) (lf 9298140883638609985564) (lf 86321394720907) (lf 86321394720907)) (lf 21475368992) (lf 7718199347) (lf 981874338628845584)) (node (node (lf 5838921751) (lf 900825490670485556) (lf 5838921751) (lf 5838921751)) (lf 59929625469003) (lf 14020102025499227619436) (lf 918836589504331834)) (node (node (lf 1269903) (lf 1117010368754810966) (lf 1269903) (lf 1269903)) (lf 118211661586583) (lf 3277077) (lf 1117002668415320080)) (node (node (lf 1466419) (lf 129754318340146) (lf 1466419) (lf 1466419)) (lf 16040911047) (lf 3539279) (lf 1135017067461705752))) (node (node (node (lf 5301985295) (lf 109964048203820) (lf 5301985295) (lf 5301985295)) (lf 21743837250) (lf 139104664576181) (lf 89620667007004)) (node (node (lf 10268893333) (lf 8043699249423435006004) (lf 10268893333) (lf 10268893333)) (lf 130305886822541) (lf 1153060609204256988) (lf 117661167542358)) (node (node (lf 10805780625) (lf 9298276018015710412876) (lf 10805780625) (lf 10805780625)) (lf 121510733439131) (lf 3309861) (lf 8855139800492854706200)) (node (node (lf 1387172460461703188) (lf 1933420) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16846250155) (lf 3162467) (lf 783712100156801052))))))
set_option maxRecDepth 524288 in
private def p19764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242a566c17901920502565c90b15930b045204ac780fa10d422986210bba0c5414682ae956f147455b8a7494bf12fc30f8437032a186453685a914be06f2562c35b12212b0e1608ac18242134c1c54abf85220c7428a8366957b05ac1dd4abb82d22ae255bc5f30bee185c30e8ab6957314ac1314ab789c614142294ab585020c32559c55b0b792ac61938a32955f108c24484f494cb29d4532812e955b14b452dc26314b60eea555c07d06252aa601f8072954f04bc53283ba954b076c48d4a7b8b7e188a52fc151049529761dd85f90c41295e2eb85568acf10bc2b34a53897a0de2321c4e30c2e17ca320c117122d18fe0208049063515ce2a085728c7b0554301463b812a114c2ae86228c6b05e4551463380c6005a316c29106cd18ae0c9824a8c5302d423781f28c13006430445478722151a095c16b0255187e28e8a7a8c03297c52e45fb85c618022f7c4c714ad17b624f84b88b8314bc52942bf84de0afa15dc26f05750c9613883248adb17042b645bf8b8216fa2d8c5c10b61169e2e085a68b3b17042ce455d8b8215720aac5fb02a915a62fd85688bab17ec2ea45dd8bf617722d9c5fb0bd9156e2fd855a800316cc00045818b6616022a8c5b30aa115062f785408aab17bc2aa461d8c3e18722edc61f0bb5166e30f859a8b27187c2c945e58c56179230bc6350c6517a631a85e88ba718d42e945ab8c6a16aa2d0c6350b41164631a85908bff18f42ff45458c7a15122f3c63d0bcd175e31e85d68b5318f42d445a38c7a168a24dc6170935189630b86248aeb18b42ba45398c5a14e22f0c62d0bc1142631f85088c0b190c28446038c8214222ffc63b0a11126e314849a877b180c1de45758bfe0ef22b9c605077905562b981548ae315c40aa456d8aea05522a2c56d02a900062a280008a831504000453b8a76000229cc53900010af613782bc954306145504a898a262a22545c185151529d60ba8a788b0b14b4132408b81161612537c27714dd298e2378a74942b09dc531428f84ee2852136c26d051d29561398a54949309cc5244a33875e28ca0d1c1850345069e0c281a6834b06140d2428b84e60a2a16ac27705a90b3e13b82ce859b09dc1664a2d830e28b20d4c185035107b60c381ec83e3061c0f8433184f20cc2154c275055107d60c381f483df061c0f741f3830e07ca0d5c18503550aae13a82aa854f09d415342a384ea0a8a152c27505490b4613b82d085a709dc1694a2f888228ba513c277144d269e0c289a68293061c0a44aa38192040a2b7c56f02a9169631585a4954306fc02081a6953f105c20e83d4953b061c26584c503e92a6e0458087002d09fe135827e953313241d784f8952f039c5464a9582d617f4096856b8b8215aa549c4cb04a92a4621f843d07a92a3e286851109e92a36253829706cd2a2e13b840107a9291600c8a449513143c1f884fa950f132c12b4a578a62295a51ec02b0c1a153e2f7854e8b2b28f42ca4a8589960962541c1150289269e20080490351269628d847509c12686224844507a9267e01881988eb71d6c41f80531111266e4cd89a1133e0b6c4d749a19336269416c89a0934b0b7c4cdc9a7134a0b944cd462781ce0d92300c2e105ba285a2c5c15702ba040a2b0c5b30ac1161628981c68ab314cc27d449782ea14a421b807b047e17c42fb863d0c3e15b42ca863b0ab21874540809508a6064c01883ed033216342c585ef0c4e1504300858500020ef40c880dd092e0554284810509760962540c43700f606f253fc51d097a102c1cb84e308a6186e31986350c3529f628f826494f710dc206845284c314841304a798a520eea53bc085013529d605a833094e715342e24a7184ea008404782aa94df045c08982ce94db18f42ca412b877604ac532c5f30acb18d42b24a1b947a175a44ac4c7098a0f5203ac395112901c6038800500e9285601f82d0935726ac50a8a65141926ae50d82dd05b626aa50dca1b05d2268a535c151012929a626483af09f5299e084837a94cb0b8c16d899c9483023c5204a63807e0b4a530c4cd065a0e2252fca5f142a0b9c4d54a5f85ca0bac4ce4a5d9352287c1748a1294b716f42fcc5fb0bf109960bb826494b3130c087824894af10f428b4a55803a0a2a529c48309f1052623780b503e1051e0a38157029129460c48a4f805218be2bc854d8c5e15322e4c4cb0a2d15ee2e4857a8c27024401445c7882a171c2e4c6270c25150e2e48543149b15fc0c445cf8b9e18b42e14a4b8b9e18b42bb457d895603c41b2455f8afa185c2af4a4980360a2a523c4c90711291601e806c948709dc200804905a1182606a8011014a026403640a5814e02940b145838c12160a520c44b063513fe225831e89fb13f428584fe947f008c00b4a2b830e08145154a3d8c7a1862304c62d0c0d162631685888bc7039c0b1453f8a7e178a29ec53d0c1128ee2e7862d0c2128e63168582946f17dc217c61f0ab110ae07580ef002d03b621783c1085503a607680e9002d28d607180e1002d28ce2648a31822e0e22517c2c1063515262d4863d0c61151e21b852900f605d41dd85f10bee15242a385e70ab218741bd809505c6114a516c201015207c2515c0a908ca07c2514c15902ba05124bbc7e906da25da513c113022e0b4a512c15b02be0512511c98f03f6266213ec26b04f9) (ReplayFast.packedGroup 6 0xe4448b81171466050c3a9c33b05691b2e0e881cf03a601a44818879081e1904475861f0a5a05dc04b804d071e0ebc1dd89170be617dc2e9861d05de114c15b82b908620c6c485461f83a2073c0e98069120621e430f891e83a721e40e881cf02f61b2c48d81d311621d4c541814511b6044c46b46cb8d961eea3a9c7530f77247c32088eb039e05dc5a04753876a073a365c1cf0a5221e40e8817b013629dc03b8a2512160edc1d78903122e103c50d41db868a13f20e7c82d039e240c0e8816b16da23ac0ed891b03a205ac5b341cf90f220b40e881cf02d619044758aad071e0e5448b84c90d962bd44ff8061035e27240e586cd834e068c2008aee8d9720b40e7816b0c8223ac5568395122e14b420284211596246a320c1d503a1073e0e7891e8c3f10444ff83a383b203b20e7c82d02d620b459981d10bee17f430e85bf04c223ac0e788b110f2187c55241d1958e07440e6891a83a31d4c1d181d102ea2b1c320804d122223ac29686cb120621e42078acf04be2ab459185b90b760e440a9807d0bca187448b890b08a628cc225831d0a0e0c84193828d15891b2e56381d1122223ac29687bb0c8201343a981750d9a1b2c57b807700fa242c520844b063a0b0c17d84fd11f2122423e8ae0958f2444475852d0c8201343a9817516a524460e488b115e61d4c1d181d102ea1904026807b012a155c5368879160a2a0446d819316b91eee320804d0ea60e8c43c838f15ce2d7c58988ea8c83264c32088eb15ce0e8c296875310f2015c4818b2f12362cec0bc87bb06da244447c8281061a1014563890b05220ab259dc87907461d4c0ba864111d62b9c02b8903165e077448d8a250a5a2a0c0a288db020a045c48b825f098616d42dd85a90c3a092c0c981b108a610c40e34b2f874619044758ae7028e07442108b7c95cf1d4c0ba838f155919061d1817d0c8205140898a830392236c43c88b111af068c321c195139119063a983a303a221e41c783b71206015c5af8b1283a31d4c48f81d111d605cc2908641009a2be457b88b100fa242c5208aad073a0e4c57389028c83247c0e888eb0ea605cc5a083a283a3190402683a3123e21e43a986cd0d9605d4321891b03a222c403d8b5f012a0e3c1ce83930aae240c48b85d700d6045c58f890b08760c541468ae911f1190e48f8753074621e459d8b128c83247c579851f0ea605d41d1817d0c820eec2fb861d10f2103422985050c850e8e43c8753105a059c02983a3123e235c48d853116fe23ac4c9807108422cbc5564b7f91ae2bce0eb891a91af21e43a9882d00a6113c46b88eb03ba14ac4c98af300e1235e0e483a3123e21e43a9882d00a6059c458807b160a025446d855714da2a040c98a85020a08d410e87bb11ae03642a243a390f21d4c416805302ce0e8c4758b7f12360744458807b1703025421785f716652dfe43c8aff0ea52df627e8345061917a62f485f296f7098c0978b798ad216f2579c75302ce2bdc556807d072a2bcc4854b7780fa02525bac3b106192bd64c98aad071e049c27e830d068a26d21d1c75302ce09842de85690ab62cd404a8a6b116201f41d1839b1216240c579cac9122d2b2e5798af515952dce583827e8c7710d403e863a96e3102c59b446988d212b25b7c5f907752db61cf8aac96d716542294b698222044c00b4b678a520e7c1dd85f70c3a073c4588879086e103c2294b65822e051250dc4350572286a5b1c42f0ae1286e2298a1b062517662f485d896c318642294b5f82ea01ec04a8557085e29b42fb83bb0a06147c0de891f0326065446d8b5d822a2a125adc111018a050a2e7c5cf04fd2d0e21b807b0bbe175c2ae859d0c322d0a59dc52902ea2d6453a840d1676013459b4b59886e01ec2f885f714da10bc30e8b4395022d0c04a4547821e130c2a34b578a1a144427d4b5595320cf40a14acf80ee023c567863a96a72be44584b518946145a5a7c2b9169b10ec1894b4b899e095c5a4c4690a2d2d1e21d81bc968b05f45414b438362114a5a0cb3b15592cfe1f38b3d8a7a15e259dc38f145219041c9815702f2245c3dd836d12222ce619383890a220d92320c38f072619040a24b3780f610dc31d4b3580f60252599c3a11663147c1dd4b2f871e0e5427d84c9122d2cb608384bf04952cae1fb81a4964f14845934b2985020c0a593c26309c62c9630b85b6964705cc02b8af696430a0415a4b1f945e0b040468089070e0cbc00b455380ba0f9c29e8552963b023c0e34b1b822e2b4a58cc0c90b162b3258bc17b00d229da58ac17715592c4e0e488b0962301ac06881408c8714a43218a74961f10dc5844b0d856e0c4a585c05316092c262958af2960f16042e54b0580f6065404a8a8114da155a581c4c305720dea580c07f06292bfe1d08afa95fb05a41d08aac871b134c1c64afb82d6014c53a8a650bee05442178094955710d45554af980f62bde1318ab39566025257ac43715e72aec578ca7b08a52bbe090838a8adf15942b7498d83662632576c10f0986092a2b3c12f0ace0252575c47d09e92ba614082ae95cf0b0448b4ae585020c1a571c15b02c2040a570c29307a92b7e160838695bb190c1dd4a6b94d604ba56dc11707152b6621a831295af057c04d4ad5897a0dea565c435159622c2569c2c107152b462bd841494cb05ac5324acf886a)) (q (ReplayFast.packedGroup 6 0x16e526805a8ad715ac5c44c55881a2502629c40d081e254a628c3ab09e925d64be836b12e9313e090825a989b29cc0164c4b98921f6a2c1c58307c931261b88968988f0e941938346988b125406c863c97cb000c5f24c4386d61e4a44fc79906da227a2c6c54f0b190b8e1718312988302a40f84c3f814a035261ec3b1076a01c261dca3f005130e601e806e986f301c0144be397c609f23eec3930fb9139628e84e4971305ac5c446cd89a61b32319c1590c652be60b98af8984b02c46164c1782ea30925a7c395182d01fe03f8b4e9607043c5814b1187662c42557c3b1155d2ab60ba8aac986b05a41304b3382d62cca58dc3ad16352aa600d82f515510df61be82d2954b12ac5524c2f875230ba619c495042530c61dd8acb062930be1938a3088e314542898471152100860108162938305ec0418162936726cc0fc81fd13c926ce4e081fb1365009e3178026985b2d240f942e5985a0b9416d89f6985b27ac16f89e6985707840ff4c29880201241db83af05a5309e22183d4984b01ec51b8a7496f705ac2968b7a9847103428e8452984301f421a8314983f00f40d44c1d8a1e144c27a4c1b8a5e12e260cc39114e9305e084816b025d25ce1ca897290b30e4442c4c1587261faa609c20303e130462328490981f0044003806c981b0a040374c0b87de062a604c3b30281301e51c854a980b0f9c2c1818e980700f40d347b786d60dc43db4bab87b2006c5d546418c8209f2600c0d300e12ffe0ec84268ad715ac30246418c820f9a5fec01101a92fee0e381dc97f302a406a4bf787ee06a2191c539064615d25fac39510912fce1ca885497e302a40f94bef87ee109a5f6c465015208140f94bb9877e2ee25f5c823072a23fa1a1c34309ed2fa6024840105a92f9e23281f297cb002c0364af782ea01f457b477d8efa0e541d087f6968f01fc5a34b2582ee14b425e839304c2189659284e08c1718943054a6384f2298a4afc4d3024209623bec95f0ef9172629885c897c719041f24ad782ae2b5a3b4c3710ed129362aa8a4c97c30f340d44bdf8a6a12e45eec51508b12f6e264838497b30fdc2164bd787ee10a25eac40105a52cf659e818897a70fb40d8899e97a315142da4bcf82d22dea5e6c0fb00552f2e1fa842c979316fc1314bc78a4e098a5e2c007002201ba5e1c00b00dd2f06003801100e52efe1e183cd0859285617d8a148af706cc0c444138af6104a583c18b160e09f20d5c3cd03552ef613f8a7300512eee2e1827e97730f1c2164bb7877e0f1c2144bb5879a12425d9c0f508bd2ec65b9818a80b700c402d4b8396e606224bbc401009206aa1f7cb3d07c90d4e1a98b830fc50aee1f782ba86a70d4c1b589768b9b0acc52a453f8a7e173259fcb3f03151da63b4836d0e6118be3178188975f01fc0aa40bf813e07e405f4bad8a8215fa50ac3f5142916062c0818a825b2de40964bab85fe0a2a5d4c46503dd0176018805c8abf00f40d1445f895e08f205fc0bf0abe062a192c45f01460c925d3c43708a52e9625f85fe974714ac5d0c17315ed150e2a1827c969311b45a44b9f87b629225a6c07f16992e76073810296df13745b78636973717e42d983bb02960dea5ccc06902f605125cbc02b172b18bc0c54a3f94e609f2057c163015e28fa5c9c12109a60e225c8c0810106005a5c7c4a904312e3628f839307752e2e2ef85bf0b092dde0ba8b76965b06545964b89874204ba5c3c5a50b5926161b8836d1309228e5c388a3072a204a5c3c393074220325c2cb8506d625941c9896c970b210c1d0896089cb1034272495f87261e0a3eec4bd123d1f663ee895f06e21f623eec36b06da1f7250ec111027d283e4cd85fb141e0ba450e4b8386e225da057c0b3015e058a3bdc36b0ef522a6207840b1151217e1ce839f0722217a5bfcb7f073a0e843bc4b7f8fd60e7c3c14b7d822a058a5b6c11504b12a8e0bc863315452b1e1d98b11158e005a5b0c19516c12d9e0bb85b504bd2d8e225808f0639240e06f890296c307844e145ab82ee0654261810f04be092c2d585b68b2700f42c7c3f7034d053621b8195036a163c2c98a6d0b7606f40a68ab896bf04545434b5382e62a042958a6d0b6a098a366c8f902421b3412c4b4182be2a8412c4ae18986165a0e9c2810762132416081d3155e0e14181815f065a106c5708318967717fc5b04a6b82ce156c2b48a6a965f01f40b38b80946f28dc04a463b8a5205d431d4b138182032c00b4af596c60252579c32706c92b3e567811b03d92bbe1eb849095cf058410c4acf82922b3c0f74165817605940964add897a138a569c3a1073a2152567c46d07112b2e2ed85f6958f04440628140958b078452c4ab7815207b2552c0f106cd2a0e073836694370a2400f491f8a3e2b7248dc1ed03c22772164c2c9064e14441c4491784f209dc1c34597832a2a042cb824a92230654540490b822a050a319c3b302ba038c0708acd162218ca481c49904250b26193838706ca0b2421548f98592047c1c5400d801a0352475c2c10a16143c1c588db82be0c6a2cbc5ab0b2d235e2068ab691630064036487981ce18b2416c15f07151eee193857c8d97042c12446418a7a171230fc3210699074e2648ad283a3159409741cf83a2073c0ec891a839f1b2c0e881cf03a601a4481864111d6187c0bd8b1511f2) (ReplayFast.packedGroup 6 0x340251dc2911a45100663187408093012420081a6936307ec0fe89b093c326ec0fc89e0857b01f40b48ab90b7a32442dd861d0b7a17742ad852b02e6340c21a807d062602541f58053009e105451d82bc9a87059c02a8b369a8301b44cb4c678a66319a2f4c16b072a29e42f483789a7f0cfc0a14b0d8b7a177421a807d161a01f42de85bb0ab6187404a8d03009a10141844d3d969207d269dc059179d0df61a8837d06990cbe07884ab0431046e08d832f070d33262078cc89a7305ec0a14d3781b215b269ac52102120e6c5e74ba380fa2e8a699c391057234661dd85e906f5326e26585589857013431d4b0b822e245c1d78a690286051417d8d1893130edc27e48a9834601060208c9a8ddf059c58545ad8dde1bb400b42e585ca27fa2d1c3f505a5167e1e783c50859114645488a508222622209c185038d091e209857a829f1c7c39081e10e3902f60f084bf0a3611d40a7863109be02f42d68247035e16c4228856187de062205ec475097e146c0f0814f0c62137c270859f185616942a68c3301ba16c422883a1017a15841f2414f8b4616a40a74d31890a11ec1ea4d2f8892145a649c11f192534b6073817902052f265e484de9a57133413b838a884b0f5c21242cb899a0f54165838a9a530b041814d278242134c12b4bc9979218e2690c447053a0c7213bc27707ae348267ec50f0a1a33f2649c11b002d0b1e1638c9294ef05ec53b4cf599ea0f52416c3170632144c416438d82420e32266c4cd09a20f52692c4410635348e042831c9a430fd41ea4d1f88aa145a68ec53508b1346e29a8d009497292c15f4d19807e345e00c806e9a2b0bec689c03f00dd344601c803f0635042e17f8070806b162401a8199021614e215ec3eb057918fe220863f0b1d2f560248bd49a1f0024009806e98c7015c6314d0d912621b423a88909a172d240f7446b88d6119c28b43698946145c235836888c7118c2308516825f059c029812e865b13341964d09818a034454d4d07893e12741ea4d0587ee307a681c43508a5340625084b899ff128467ec2910c5a058418e421383c6084a67dc291056533c60ee808f089633c45204cf98a5e13d267bc29116c533d600982d2994b11e460d42a385463294679c3e10a2d33c64d381c699df05cc1314ced886a0aea675c0c9028533a61df83c7084d339e1fe82cc99cb0fcc2134ce3876a13f2670c5130a16116266fc3b5091a13f266ec48318352bc62958af104c931d60a8831298df05740b0804a98cb09d466e432989460ca2580c43b1601310e2668c74922f13246324323894631ba138c271064502be13a80ae8593245c1644b1f922e2c7a526c963072a211a44fc89f149a310a66ec3df07a9336e4be83710fcd2fce5f98978932f26344cb4cd987aa19ac1b686a4934705741c4438185b2268a091c0470702048a66bc1ad1391335601f82fb00e529762948a5d08a526360d7898c99a72c5443f4a7b82fe026a15dcab914f6332201bc03705752dce1ec8c76831b2dcc0c64cc5998a2542527ca4f03153136626827c99a3041c5e74997932e06b44e6414d881e0532667c009002601ca122c1070489333651c85770315316e1ec82b48fab333462d87d4999b0dc43e7405b835a016a642ca93190a2a1a665c15902c2026a664c52b08a5331e5d88990998b0dc43eb4cc386e21dda660c3710f1909ce13a8273055d02d605a834c991302b40fa4c5987be3162553c5bf191128461ce83ba8b6312540f086050b4e16c40a7cc33029e0922507c3a709e9266e0ba8aa68bf7266c50785fb05d60b9c5084aa780aa0e7c5534cbf81a6051a65ec0d318f515862b0860e997731c43ec4cb982122f3a52dc52d14b50a7e14f80248c5f18bc0154c6b8a2a31ac6134c5786da23223b4c0f50ed102ae055834695d7144c2878aea815b02b462b4cb7872a24ea65ac9db03f62802659c3df055532c651c8190995f11940f84cad81060092655c32b06c91dd60bb816b02e21dd2654c8fb072623d2653caa50fb132961ef82a2801f003c005800301d200922d0c5a10b6d31c66398c7088df11942374ca38e0a0dac37f43d181520f42122c5a904890f461e88b909943122460e4b7982d232245bc812887a30f440f84c9f807600e40b14c9d87f6069a481c1e11205326e0228162993325a41b5895c992f04c40394c958006002c039446f88de0d32649c3a507093246084815491ff0e741c988fe991f10342078904991b144c28784f7060213e2645c39f025531d61d48c748d3f061c10c469d8d3e1a741ea4c8982d2098a643c3c9079a1132642c11d034d0ca61948364990705745234c8185220d82196c32d05820e1263fc01901a931f61f8842698f70ecc0a34c7987f6300a63bc3f1085131ae1488c6a984f111c6134c75865a28c2565cacb062131ce13c827506c111be0c3827908de0f52335c6670cd60f52356c6ab0d5a0f52638c42b06cd31be194862698db0e3c1a34c6b86520d82634c3290af91ce60b5873894b705dc52d4b0381ce2bca2ecc041034d01fe58185d900fd319e1db84fa98cb0ebc56d4c6380aa2012630c50f0a2a12e254aca950775317e0ae82188a9b0364619453b8a9a14ea52dc39f14b5317628a8219049a058a62dc37112693166148844c87bb123c14383dc98af02c40b14b8983c2276a526c371113d))) (q (q (ReplayFast.packedGroup 6 0x10ec34a86470d32096c12a86a70a2212ec285839b09c2269423984b90d5910ee20983d3030e0f141e783cb030a086c11782310d2e199c35580d9092a0dbc352869d19f61a8c21d8baf174a041412986988b4f0054357869b0a42169c34c82650b6a16a43238695045e08c433383710d55191e25f8647030e19bc34b832f044a088c35286ab06de199a337c413030e06140f089c30492065c0c480350aed169e0c381851aed166610785fe8b2f045c1d48acc8a9b1ba41c986e28a1305e46754241892617fa0b2c187030a0954129851118bd00560ea8413030e0f141e78185043a166400a81d70db205946bb86d3084e1a5c20681951399059600a821d03ae0f1400983cf030a0024213806d132e1a5a00ac599082608d4114823702ca10dc28e80150ca6073c337807b092a05b435f86c5097e165c28486050b36169c54082410a99165e209843700f605b435f86c50b2e1a5200ac599046a08a411b83c507a612440b2844f030e0f3c0c280151aee19e405e8475084e1a642068a0a8cf3104c0c381850dce07844e181950d5500560c38015001203544d889e082cb19e40eb81650cc119e60eb86c882cb104c03d8187030a075c33c871102da02f4372825b1aee094c386868f020a0e6c0b24599843a199436d82350b32075c38945998cfa05b411b8715082601ec36086e90b321aba360c523082610dc35fc187030a095412984bb020a31122ccc67d046e1c542098195150216642d2854d03c208a4367465d82fa2d9232dc59f132d192e33e83710e291706140830a8827170436081cb0392061c32c81cd0cc2104c32b825b0cbe2c541ca83930c9a2d7c33244138d26196c21a864f0a5a05dc0c38b1505760e3c202840d0cca104c32a832f0cba0dac1b68663044e192a209c6bf00ee104c361c50f0a2613ea35fc187030a276c35f89c88d831b042e08693039a072437a86f10dd61a6c37a83c5079e061421386f70d86265a375c07d086a1a6c0ba80910026061400486fb080a103c4c68d410dda01341db80950aae175c18982b706060a0437546fb886a14a4229863b0c42015c2ee86ed18420a3457486ea8d87103461546c18b821b0c0ba852d0d262c542c286c10d461c2403b841308620aec20786fa8e1305d42968b150b0a1b043518b230df71c2459086fa8d871b0c0e6807d0a5a06145d08cd70d511b0e34981cd0e151b062de85dd071e2e8c6768b0d18420bac14682b30df11afe120863d84860834107863c8d671bd429687130dca1aa41e283cf084e0614347899707421aca35ec6bd0d1e1c4c69a870c8d7b14ac35e869119721c3a35ec40d0cfe34d435346b782e62ae235ac17319d91a4e047844b08251a0e261810f02da148c622466d819234b2328c393162917060098009170e19443418693009a35e466a866d0d6a1afc36184c9070a170419386c106d61af2336c66d0d6e19443418395162919463288b87078a0f3c34980690d77076421446938d26061461f46b9886a2bc2328cb870d2619b40ee86510d76108435c8d0f19a3015c4c946bb8d26061435d8c3f99ae264a35dc66d0d6e1b0c290865119de16f42ad81dd170e167c22a804d05f62ddc35d831b00ee2e8235ac66d0d6e148469a86bf04b61ad41d08cd0970f1a4c4dd81af13fd26ee0c289c88d67013466846b1941207ec4ee44e187361382336c693043a1acc11b86c113761ad40c3818504521ac40f080bd13861b0c33681ad0a661afc4c7826703aa004c0048b0b00d919b64dd86b5046e08d410e86c10cda1acc0f08ac5170e15324ddc229030e06146bb868307a60f143588a9304a61b0c0ab815f1b1230fc4f08491137608e405d866c93c3061c4f049bb830e06146bb8a9304a6055c0af8c3f0d8636244dd4c3f801208d461f49bb87a60f144dd8237092136263588187002a002423a86c1047203544d8425b8242096a6c3c4830a22306a6c2c25704a60ffc6014675822a35dc12c846d0ce9360e24f83e29b032c5446f46258a4218941324d7d932627f409389b484b7061c0c284d304b5352e1938d4a9a7705a40b3865899470e842714b3782ea2cda63ac51309f115be03d856f025d31ce0d3825895ab144427c439982120e6469d47058702264229dc53b00551bfe0b0831e8ceb08740f842758bba16cc15c8c7515a909ce13a86ff04e61c141b686748e0b09d4139823b194509d613a8c731afa09cc1b887049aff05e4064858b027d266e084899a825b04b46774d7d84e619d237fc2730dfd138625e852109c135ee0298bce9af30c040394d77822a094a6bac0010ba20afa51fca3f005535ce28884f69ae301ec6b7c175012935b61d983049ad705d451bca37077535a60ba8a5c84f30ec4181416581b215bc0b2427584ea09e46b3c0e706c531ce2508c729acb05740ac81429ac7281c0d789ca89ff023c27f4d61881629725bec17916f9357e1eb8428937326e40fe8a0a89e313c427585169abb0dc43d84d5b82d60e5454a4d59874205ac48f42c9874a0b226abc3f107e6145a1bec4e709d60d4217bc37d05ee0d425dac3c1176935560758d48995712846554d5388f212041ea4d51834e068c6a7c3ff04ad32ce13a829706460f52220c44119653536026809a9a97039c6a4c4a106c917a608485e89a8f05ac1ca83ba9a8b103c1cf8a5c99230edc1864c639a62) (ReplayFast.packedGroup 6 0x16142da85a904822e6408b86a709862b142ff8695092a076a120c24701b61aa40f3869b0b0a16f42fc8177078a0f3c21486a114f20e4412086a6848f06142098643041905960048015076a09cc1e783c501b600240b280690852005427e818716ae08646b2834507a60f2c1208cf5056a0b9437c42418012005451983af022e13f419e8d3882cb002406d817b002a05941d78b6482cb059406d800900260f3c1208b1705a905960c38009002a245c12083b71452051c10c850d0a220592120c187065e08940f3820d08260f141e781850852265c34d86a90d4a1aac35384370a56124c26185ff16cd079e0ea80db841a002400a8413030e06140f3853302fa2c2c120821d0452036c36c8b610d9109061208009002a079c0be8533161608342098187030a087411480db032a270c12186d703c21b1a121c10f15c109060f384130cc210dc11b82410a46198a120c20d001200540be85331616197c2618237043a08a433186550b62194a106c413036e083412081dd030e061400a8a93046e08d437383710ce109060eb8015048208340c2818715261a644cb804d0cae104c36e852d15f109060c38185002a2a4c34c820d0cae10846878cd10dbd08360c38185002a2a4c34c8187030a0054549820d04821b942948413086e0024034898d08a6188c2df825a848300241068069030e061400a8a930842265c34c420d8826061c0c280151526076437281d50dba10dc36f81770576103c34c41db84621ab20dcc015076a00220cbc2d7028e051451381db0bf50216042831a82ab00542988009084229a435340db88260f4c1e283cf079608dc11a821d0c9e1aa435386ad0cd61a5c03d84370d0503662948b36804f128466e4009841a19fc0b58187030a00545498699020e26ec013800880db0e5453340278122104c0dc806d0d2e075434d85850b7a055406c802680db104c0dc81d5030e0cbc35283d3078a0f3c1e5869b0b0a16f40aa80db044619aa004c20d0cfe05ac0c38185002a2a4c34c81071376104c0cb80130012193c0368249089e06ec4c780550d42108412389de8377104c0dd864f00f6090c12086970c7a14b40eb869a8483061c19786a503ae1a6c2968585044a16d412086aa8493104c327816b030e061400a8a930d32041c0db86a903ba087434b80150a6614a4209843700f6061c0c28a930d320f4c1e283cf079618f412480d9046a19aa124c5290a8a05542f886190b5e29d42298249071e101425d84fa841b26ec2098013001206540d681af041a01b44c9420d83b2061c0c2801515261a142098187030a005454986e5086e083212dc58503aa1b72106c1d516121b720f3c413036e07720b2c4f9068a0c12086c4370a522dac54040158826061c0c280150876079c0b2825b04ca138c1cd820d0a9a15ac1b984e1032a12fc2da89c314da16a45a38b2d0496191434581510142043416081bd138e10e46ba439b84ca096c0b281e70876104c2b5819503b20e6a2b5c3a10d0915361d0868689c7099421d8185199e196a1cdc26502ca079c21d8015078a0f3c0c28427139a103435942658826061421d864309c6099421d8413002a059436e81e70a42096c1c783c5079e0e6c2138a7d0a9a16f42da81170ab629b45cc86570ad6289451786e1168e06b45bb456b8826013457c439b8876104c00a81650dba079c2908185132e01341cd44e383ce00540b286dd0a4210ec20981850366263420886df073701a457c865684b7059400a825b162a1b72132c59f13fd096e21d8413041f06143214165830e0614129811504b6079c0b2820d874208320b2c187030a094c08a839b009a083c0b281e704aa12ec12d826503b21af2132c52109c618e42df82648737169c107c43b02ca079c2908187030a094c12a84bb022a096c009800900da13844c685b70c2e138c651820d87261a320b2c187030a094c082811502ca096c0f3843b002a104c00980090de61b54343839b041e19640368d3b00a615bc106898e841f00540c3818504a6045434381e704b61bcc1cd81650daa095425d85a7041e079c21d8015030a15ac4e6840d03b21bd22b5c0150826079c21d81870376076437a851d081a138c4ef85990c61083e0c3818504a60454667804d002a1a1c0f3825b0de60e6c0b286d5020a095425d8413060227744e5820f0376147c2b545a788760f141e7818517fe265a0f3c1e7045e08c432541e78876104c1e98187078a061436781e70dd206544e181e103f61b6c4e782250921079e36781e70cca10ec00a86f7030e0f141e7818504a60454082869102d2097c2de85690b4e270c0ec81f9084e04a4323c04d132d169e00a86f70826061c0c28253022a1a440b4825f0b6a16f40b286db020a095425d81e70cca169c11d87150a4e12542ff843703b21c4a2d3c0150dee1a440b484130cfa03640dc815483cf079c36d821b082610ec0c285a70dd206540f386db044a061c4e183d3078a124436781fb139d079e209843b002a061437b85a70dd206540c389c302e601ec324820d03c2079c12f85bd02aa04345d6818a8b4f005437b8173082601ec048843b030e004c0c2800904a6059408a81050db601b43488053131e08345e8825e89c314846778c350c9910ee00a869b0d5e169c33f8c350b6e185c2da85a90b7a05a429083d3030e0f141e783cb030a)) (q (ReplayFast.packedGroup 6 0x19400b4715822e1c52165c2930595208e0ed848319ba144424f83cb104527563cd839d0f1d1c5628b81150e29168e1ec82f3085a0a2c26480050b4513de67084f693a327fc4c982e913d122363c6836d111910f622c843d087e15ba4e7ccc11121273665089cc8d331a6443949cd95d60e6a041c081010610e2312c4bd0c49272e1798bca894710fc25146bb8d76212c1ca89669387057402580e89377332c08149b1939606b44ca49a581d2005c0b180b1043110ae034817b19962b5c04d89c1085526864ce81ad13a126361598ca68c7f18fc2c7800b055525ee25383e28df3129c37c494d935a06b44ea494b890633e22c1c583032125060d789c8927714345ee493185020d4a497c299002d24961b6894a917329541a08308912b0ffc0d2485f839e0dc43d94857876a2a3a012c18501fe029400e8163004a011400b42a38a6a12e468d85110545214619787d8908b2c5449748238a6213da40cc463169208223e7c417083a0dcc38645ab929a22e449785ab12491efe3f587c1017a1efa3b4c16106351d9e1f984d4835301140d44633803218ca215c08108551d8e25f84b8855314c4154851689a7134c62747159aae1352389c3d7176a109a039cc9f00e51bd62318aee894710f437a40f3801603ca154c3df0552128c1e542c5858a0c6a388c05310551c3e49080bd12d11c3625285168e172f0463f470987e6133c13246fd96a2129c13246fb8742208a37cc29707c51bde603802a8a9b05c439144a987620c2a252c4a9094a099229fc7690a7d0e2e2a6838a8893006c6064445836e104c22484450deb15bc63046f187fa145a376c4b5096e145a375c28101d903ce00880f28dd32d2451644c5885a131413246e780b2015c39d46e580a620d2371ca431355068e01e8d8503450b6616c89e88dc314bc27b46df82be04ee0ad8142826b04ec09a81628d8b1b1450042d993fa0b644fa432d865a2df236ec4ed08c51b6e00d82ff00dd1b6664f806e8daf13840b146d58152005a369c099012e058a05bc15f02c202da27ac37309e906860f581a1002d1b3e6ae81ce870b13341c246c984ea0d8a363c6a1039d1b160fe89b48d832d240f842d587fa0b5235fc4cd07151af6448836b11191aee1d083931089046608e8119002d1ace02382d28d5f270464a46ad81ca058a163c327058d1aae19383a517251aa60dc81c68d4f057c5378a2708860c72352c4cb09f11a8e168888f1112102c44942d198a6253c208896a859f0b4416783fd07110a9e01082a68cd7217c335461f84f6187a350c36b11e51a760848d5a8d3724c41b687ce8d330dac0e7469786e21e5a13fc27f14e600aa34ac011035114fe395836b0e610036001800c86ab239c1c988ec84db0d54136853f06491a4634387de8d1f2fd44b2426d86aa09b2346c875072621ea345c36b12c11a1e1b689608d0b32dc41b468386e21e3a33ec76707261d8a33cc1cd103119c649d8393128119be60a87e48cd719ac42b839310a119ae1ca83a112f5199e47f89048ccb0f341e184288cc7153c5e6459f80062f0a06dc11701b60a242cf466188ae347a32fc419083e099232dc41b084612fa1c6c089011a10e2090c12109a6257c12b804902920e3226cc5bb0c3a147457e84d9174d19660298b808c2b0e7458a461182e62acc12f459d87222c522bcc4c918a115960c485770afe15e451c854f0a7b14f40c8820b0ac91576680850b185d1556106850d0c79105611b81dc80bb05d403d85290bbe175c5a1859d0aba17c430c8a81012a0eec5d382eb07da105430886150b1228e42a7855517a60644015805d020e34da2a9c32706c51366206843702ea169c03d85290b7a16d42fc855b14da0eec04a8a8109b200c42ff84b10aa515961f38bb3005504be2b2812e80470cb408140218046008232bc529157919561ce8a788ca7014c5d0464f942a0b4c1fe84fa8c9b270c0d789de875f05f4299811714660ebc5aa427184e22eea325c08d002d19261d884fc83a723ac0e9464582f2057409f864380be019419645098752045c284463d864e2bcc1d38c828c7300fc00d82f500de0f641fa86ba8c6700ec64b46238a3a102c56e45fb82d635122d8c0610135169e1ce8d6087bf0f7c679459f8766045c06d82c100d60c12139c2731aa516661398c628adf09cc698456b84e634aa165c2730595133613984cc8a9b09cc64944e384e63422270c27316d112fe1398d06893b09cc635400f84e6003a249c273184d11c6139847088df09cc5c8443b84e62a8a21cc273162510ae1398ac687ab09cc4d043d184e618ca0e9c27303a50f2e1398a9e873709cc548437384e62252074c27301d10cb61398a3484eb09cc215401784e6005a132c27307a9096e1cb84350816147425e82750c6e1372124c7b7039d091e380836b0df909061ca8b7a84270ecc55a415587860552107c51d16e108362648a0e83cf037410941db893a32920ddc3a5065906e613981b708262a6a0b2c16b152905561e4846e81b70e9458f4015830e0f42004c413041a083c13980db001200541e983c5079e0f2c0aa81d90d42343c0eb869b162a0e3c1c881470d4e2ac40648cd882ab036c0b2864f041a05540878175030e06144e481bb13b505960ec80db841a002420983d3078a0f3c1e580db03ce05940dc82470d361aa434b84370a56) (q (ReplayFast.packedGroup 6 0x63a583cb0713d12ff62708144979721ec1d088009793310465a4b65963a07725aac00517f92d060258ae781a2031400b4aa1981e31fa3b8c1430222045c198462987ee2a821a7cbef187d047608e822f069e01c45cb80ed001218a44bd82b507b2007419d842917ae0fd461f8c15113d18a65b28b9686ff0fdc6428b2a869f2e5c069811c849f093c28b4135984e077208ec135046a04d408e81dd056a0f6400e8c7717ae03043544135823a2edc0768009026a14cc15a83d906822eb209ac135023a08f407681dd056a0f6400e834116a22fe44bd8ae6823b04745718235056a0f645a881dc83df0fdc59585d916c2321208ec6c5023a04d420281c9069d02c60f881ef01622a121a7c1cf0a4a217c5e483710ee21ee46a1879c823b04741ec8bd7026a01c43628c3f18a107ae029886e823b0d4408e823c838b015c39b411d823a04d40e2832f04910716628818300e2199407681eb07ee085410b81c509e107ae5d889a0823b04d411e89b3042e085433280ed030604741fb81c509e20d3c31484cb049a2d040b141c58386317458b41c3838a176208ec3511366085c038866501da13c408e8b170386077208ec9b3042e002454281eb02be047400f801717960a641bf413581da2d5409a8019178a30e409e8ad5176e002415a83d906e613e429986a903b904d65aa80ed026a05f462a86db02260ed40a1413583ba2d5409a80ed16be34145e28c5707b2006c63b86a898af03b462ac3b506a104d65aa8bc50cca03b40f881f316ba164c5eb81bf07b2085409a835098a72fc462080e516f9314662981ce96ab2d54076853318a225ec6ab8c5b08512d560ee80ed076a28945aa4c5386e21e1a628c3b501d91fde1c887f6989f05d43a3473982ea1ce2622c39f10bb0e4442e4c35815a07b21b0cc5906c130ae14b8360984f29c40e34c15946a31bc1b24b97936a03ec3628b9698270a4c22383168097044c0254beb97d607ba606cc07039d2fae10b8d56905320a45f548fd86d623f2414c391073e20a23bbc84306da1dda603c4b314012ffe3258bf589260c6a5eec23d17a315f43ec49eb960e27aa5e6c64b06390b1600b864b058911a61f0846881570d1c05583309797003c4d247fd826e1ff23d1cbcb0f461ea25e5c37118ad2f260e783710e39243e0f6846d04b11a9e1b5890e815702ac1a8413b863a1a9c09d49f78a0a297216ec9eb05ba27da5e1c2e70df91e8e1b583710f45230621a88c0978328ac0a483488c9702243254bbb831232c42bb4bb38d8a2fc465a4083999605fc04d808302052b562878c7492f7143456a4139853a25ea099c1390266058a59fc4b3167d2ebe3d888ad11ee05bc46f4bad86e613e25d2cab7145a11b45b6425182c6094458b46f981d208620c6c18d13d10b9e28986f885c30b8417389e69723039c1b286b38a1a1aca5c3c117070d048e51681f101c2040a059c0b302452e062e982f096f70d340a489b28d67144428a86fc8d2b0fd435943ff87be09921fec3fd051d093e1ff824f0d2a34f227bc53109ed27d60158c07032119660ba865886172c5418549c787da0fac4e348b1993e22c23adc0a918591b9e4c986e58eb6100637384008ca71fa43cf87d10ef2149c03d8652887b002421e430b8dca1d5a14fc049061503be077829e85b727a44fa82db13fd0a7e046829e96e30e7451349c382c2270a5b7c15b09c60502384c2970e121bf236ec6dd09ce0f7c53947fd818a04c401080168fe71fcc1b587fc96d71f84580879e947b24fc1b887d087cb28f41f24b6988fa12241324b6789e603b25b2c34105692d8605681f096ab316c5a8419f833e071a5a8cbd718ee071a58ec44b16390b5601f82d4917322e41834b498ee6297c3b7493d98aa24f2052c097013202925a3c2b705dd2d0e1408b74967b025c3044b37807a2cb60e08c9c963f0d1415a4b17815a07ca589c6c1029202a41a544d583f2275a231c4b708c613521e1c3cd07852a7654e84f8933b276c0fc89b48e031c041c0c38113392c364ff81b313251106220845889ab13543764af984020552578c4ed09ce1c32575c20306a10e06173838085870a4c161826486ff0d441bf834c95c3191407646f98df20dca56ec65f087f10fc1f14ac78a2230ba551caa30add109e1eb8d5709ce109a55ec7b906da243a1bfc37f06612ae664384628de30fe43784a0d8926348a4cec99d05c2283255acb3d07cd2ace0ed83d513c102d605480b495470ffc1fd86ec953f13cc3894623896e188a54dc39f109507d629784f8835709340d581f492ef144428584b891332f5469389768d071a0c44c49e18a5e27821e1c3c3084d2a5613b830494d3124c18e464587ae13b46ab84288c4712d46ab856e834306140d0416f82de29a22d1c3f50b450e5e1cb862289a300243224155879a0552163c4d1058d2a462328c128d4b14cc352465f8012197a075c0eb195529ce20e841714df0024132412d82ce04b2339c67319750bde1fa82f694d310dc15d4a1987360f8a371c2d70dc5284e1d2830c8e0328644d482dd142519ce38083710ce51efe3df87e894cf002423740bd817a2122290c521179128d613a8364946705c43e840bd9066212c05e8830944f147c5b74925924a1f5a1e5c41d0a620f2c1b98b508dfb1bf428b4a0f897e33724f0c4bf0ec6139c28b406580be) (ReplayFast.packedGroup 6 0xd0406a8bf912ee029c67c83890cd602943588844814b02045cb80230462007405280d4831b109c024899719a5033e292885a81030204004842b03aa008c3668b9703960e0c067808116aa163c5908023047a082c048818d048e2eec0d6834287bb30fc4e740cf83aa02045908023172e02041c181cb019e08f4105818d060e0124438418d80460cec5ee40cf83ee06341ee88b90092265c0674383810204ce0348b970046024404b8609018707dc52740818c662e5c01181d90186332c56b81d5039608f409980ed0cca21640bd8a771382026c040858f16ba2fc41c1898c8b9b0f642e648598c660764099866501da030c01181d5047a2e5c0e58ad719962d542c78a8517e2086442c897a826718cc5cb8ad7199604cc0bd89c101360204430c00915cd21661a08337056a2f721bfc0230d05030e5cb863319962b5c0618133039608041d1837f10b20d0415a8c3f019d21660e5820107460dfc4bd8c3f19962164011833b06ca227a099c633161a2e5c099834110b30ad4067413389fa27f46038862819f008c4e740c382f6051406180cf026518ce3668009172e0064011870b0c66017c01181d510b21b4a3eac38f0fa9217633589fc90b714a4452485981d208f2370c009183625dc32d86e0908b0764076883b961a1bea267cc3516c2045426786a704b106361408869031920e60bd88388d9b07dc366483995ae04fa400c86506111f5658a87d4854f103c4a4408396c2020c1e482a68df721ac437861510f51bce10a804502c5119e2508c1a86bb0d741f084670959053643688ad11ee236446f814d11dd04ce53381328d9b024452745d98bb2353c45446ad986a310423683cd18e50e0e1978b8f0555011e02383830a2d1a9e60181a3079a2d8234fc2fb191a0c6a05fccad017d1a164a089fe87070e0c16945ab80120dcc0fa424d987e35f43628800808b01141268be1162d05fe23280b081c716ac44440bf8d3e2692041c24d1869008e04180bf01fe025c0bf80230c66058a011c02301ea024416b8c4d13d102fe0bf802301ea08bc07180be8caf120c32440738cae0e7403946578df62412321c6a7039d189646f88f5048220822d8c37f17dd134635189fe884f26ac4224343977a2642123cbbd1389020e00480828357361c370415599ba1434288834316ad048e2b7834681cb123410489bd06a1038e08180e502aa048a056c15f01590386288850b084d02b60568a908047008c064817f09a2040a039c39f105d008e004802301c20a0406580ff010605fc03940e181c6008c1a0800901062eac06580c108de033407f817f0b62091c03984fd02fe088c11d81cb024606ac0708323170a358c35e45b18046038c066823b1819091e0718cb4817f26d405f89da81c31b34567402d962a24da011c24702fe002400d8023007a040c0708ae30b161ab407180f5012208bc2d889b3172a00b22d8c90f02450f4e1ec8bd6848f2b8c53d41ab82c602b40d540e38476038c1a283d30512091a228c68f06d61142123c3d302fe2e7457182470b62008a228c843072a256a1e9c3db02fe29244dd40e3868a162c19f8d39068a162c5718285067e0ce40bf80e3070e0024011803f0135038e07183d3068a0a0419f823b0cd62b8c0bf858b020611cc321822b08a224fc4bc862512fd114633581d901da1144503464382fe1ab40708a91136e073a071c3450b160cfc69c83d309060cfc1a2858b0672291c0bf8103173a2b8c142828104f6076411a80e30c86251c4be8987114a218429683988c8714a4321893f12f221540848d4d179d190e58a8839110e190c32b40e397e6038c52d885c8b5b31145f943d3845e08d43428281068a162c19f84af07b61244530817f050a0f4c01188fd173a09ec2d684af0b161244530885a8d0b0d140bf858b173a0a14140833f067209ec523823510b634e42d6c36b0b5a0dac29284af0de6195c34285fd154e24e2379cb1510711a1652d86571106190e2f9840f00b22e022d6c5ad12e6213a2d6c39f10b1038e07180e10d0a2b3447e86430b5a0e4437946858d0a0e7c41d485b8a4a12bc0bf858b173a07644ba836b128600244c1802311fa216c1cc889c91fb017c566454d82ee15322d0c5a104bd21c64cb8bba90d32b94432c049132d1dee47e81ce835f06bc4e2432b80220cac51a40b5816a1b02338c671073a1dea0fec9ad03fa262a2a6c1750a9901fe438886f10ca21d403f8868859f0b3c1c349e39aae0ffa41ec3b106a120e641e836b107127760888142937b0d341d38af9016a0cc2489c36d12251dae3b581ce90c72b4c431897e928b26f405f89e284e709cc25f8d2e91ff28945a0451b8a3613723c0c1770a411dee33883911289199e33388ff07222462357c77b0f0119f6357867c90c72b4c1cf88628ed70dac3a6426d93ba280c13689f28d5f0e741c8876a816f071c05b86a88087010c53441278d5e049c615483b872220ea4dbc6af136d30ae0fc898e8d5f07e44ee43fb8d5e167a0d5c0450355036e00480da833f129c6154139888e04e2043c087033d070e1fd81c28dab061c36a456782ce159a3e7c5310f9d193e01f864e8ad70f5c2b5493192621f62411c00910451f1e1b883950f8d093e596824e98ab2c8408e42c588960a5614a82c491f32b0426488f917ed0a5614a8bcc984f2b5463e4c15999a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c252870d04320a4c2648ce713850cc61558341082e002420e8a0f06760d140c68531045e080423884f91786132c0e68b2b187e227a155c2b308aa14c436e8b96849b051c126425585560aca0c6c45503b2108403883b5178a107420b85310012283c1988bab07960d441be834915e212340c6850904a90f2e1988bab082e0764004841d141e108403881d7076a167c298801915ce034c06485391a2a0f2448b85c3047a2bc40554331856a07642108071076a006c19886d90796133c12fc0c904bd0f2e1da80090796067c19d8d64899f10840ec801b06621b64224803d00e22d7420b8009083a283c1da853101e614e46b28af10792133c5f8860b996a0922198c1d9084201c431c8917082e002420e8a0f076a2f142988159026e05e429c83c9151a0cc41a58af1091a095203ac027073e01d20a0c15f02b6050229cc00916d2108429c4609883e286432f45c591ee1d2431d88f08b8704dc0698c9f01e208f229ec66f073a1fda23bc60b08ed13062e185cb0b8a28e42a8853c83d313040f486ca8353307c0d4813e84bf05e42c58142812b05cc12f85bd0ab6025403e86090c2a0e4c4b7460992e20e444c04607822a2e9412945e3833607722efcd7d004d17660fd8b3e85e70fd4179411982322a12043c26507aa021a2b6c50d042e1b022a7cc9f007a08545d24539898a13e421644c587e61312194c3290d79143e008800503361aa2269c3e70c1a07742a7861289a30f5c6728c7d0dda1c4a179c3d905e610a2053c0a71541133e17f8c0088a707342c744278a621162195cc71051f0cac497413b82760a3a1fcc77106910e362868d7287132f140f94343899613ea175c00f0479044e0a2811310c109560eb823c8247145456a86450d85037611a81dc8197094c2698694818303bc57340b382922e4c567403580ee28ba013c0270eda00d4405836b07f100d6013876d01ce030408180b3101e201459080270eda039c54680350cfe201c1a188130a620f2c22c40c18182200c013876d100a02cc40780e7151a0c8c5908807019629cc30a881281970ad419d893b0c4d030621381228167109c4088805004e1db419180230e6a114c28884ab05d62e7451680b3101203041468c210bbe16fc35b80dc81832014213881105d6009c3b68b9d1ace0cec15740b3804e1db406580c101ce00d433f8291071a0a542a9831f1ace178c5ea825501650bae29180270eda039c011873502b606044018b150d6e16f42dd855b0bba0bac55f880885d71874013876d00461cd46108b771a060a3417583890561114e40280270eda039c01187350c5a2a0c404828d1842177c2df84cf08a6040a267c0270eda20143a9862688a7060435b8802884f009c26843f9847620421c1c2b91555048e1c1881081bb08d4401402786e2204440280270cfe0fe44018b1501ba048a1fcc371046e2042091c803004e204c30a880681bb0db41c788a310160c9c1638281033e048a013c37106da2044013880a806b201406e8035084e2024011873500fa05d426783f901290b8e15d85bd0ab617741718094884f145443c845281bb204411d80358eda0dc42878811088a05c44078811100a037439a836d1016109c40385150ffe00d453a8cdd11460b1c1938360806b14a434085f10bee17f4536842f0c3a00d45d3450f86e2204433f84a288a7202c187845310220db4268c23b0ed9114e1b8876d10121454402887906d6202a1fcc175009a01f41b8876d0a4a144c28784310a2a19fc1b5880b0c4e2a0c1918327051a203418a8c310bae0e444518619100e0a04557845307f23192267c07d086214542ab85d7062a0dc4146836b0eda2a0c4054453886212a4202842108a6203a213c4310a2a169c66e881281bb0764407817108620dc4408880518c2120c4098b210b4e201a01ac17100f62a046b783ed00620f9c3038a390a7200d40c880dd0ad90e261408806870708d41b8876c8687060430a8802866f0fd46af43098046227a0ccc3ed03310c1e0bb8a32854f03440a0801b069109b615b8aaa848f145c10b8d0a83eb1d7c0298848831b11ac37e8330829b2a741044133891a2fba040c93d08220a9a03fccc310910056142801e801b0054004842b172e02041188225002a01fc0e586e100462d542c782d703b202441e18c41014e2b5c0068247149e016c511400d83b233a40118b21001a00241a0833b05e600741ec86bf01aa309c6aa8085054a1aec13640a780462cf203fc015172e008c040807f1642332c0e5813306820cdc05383068267008c18683090676029e0248d49132e223203fc133002b0204112823103aa2e5c0ec8015080a029c56b81cb074619945db8c4101362a1c15a807e814f2e5c040801503b2029c09e80ed014b361c0fa407f976601fa04dc34107b216aa03fc02303b22eba00ac0a502f6072c00a81d500fe2b5c0a2838f056a063203fcb97014a04c402f804d02f6072c00a8081044a08c40ea81d9012e1ab46c282b5196a053200ac0a502f60204112823103aa2e5c00e834319962b5c53b809b0396270400a800917fa17641c78253132e32d441d807f0a5e2a621a1cb9701020294118833b02f6089409e84fd0396025c2678977146205564fe8cb50ccd02960408b97014a0ad40aa81d909a1029e01182310e1502960408b97004608c40ea833b003a) (ReplayFast.packedGroup 6 0xa94166829909a60c5a166c89f05ba0d4a152c147001223fa149c48d090613cc230800907c209dc00782a5056a0d141428293049212ac14c837d02fa08f2149c00908c20f8413b84f307ae120c007800317ae2d7415282b5068a00241eb826509da0a4c4ce42a597560b64662400f89e6097a003c48d00060cdc23083d700062f5c27980070046032411a86df08e1001e00183d709062edc5eb8b5d0a2a13b4279800f054a001c00c801b185a0abc4ce86ce854b000c1eb8bd7090613cc5db800f054a05f40ea83f10db235941a282d8854b120c4c6823c801f11840048147144a012c19e80d115ce1b2400784ac84c306dc20983d484ab11fc245849283a302a416940cd8e1a12fc11e40bd858e1aca059c16b06162c5449b8757166619642f9815103a100d635d814d03b200d41d088930ec224dc4a980530a5a2e8403b807d145e256201ac2cd0d7605340ec884b004e20d441f851f04c216f42ad8035016602f429a8487046634043bb40bd809a00240fa807f06d60334421858b14360b22059c6bb004e20d40a6883f1096147c16682610b7a156c01a838f03b2208405e80b3044e1eec3bb40b39042076439d80b31062349c5c48446817b053441f86bb03ea0dac42187bb0d5602f201ac1d90e762ddc5d080351081058612a81610a6a12d46ab83d7001211e41cd89e082c30764004825507ae14d423d839b090e188c25a8d57085a0c0417d82d709f20ad420281cd03ae08ec11285930a9a18245e0816100d61c5437684bb08e635dc23182c90d3614843484161890e2f94053816106920a9419386bb136e27aa27cc3d705fe120c21642558a6a076400484f905fe2eac36d85ed1a02167c2518d1104a913e622a853503b213e42988301044a1ba41a84531978a08c411286c089f325dc33084a1056a08c411d8cb504a513ae0c08b9c87ff0f5c276841b07fd138602b802686330c6417944d3961a2fdc61f44cf881a2972252cad1031111c600481dd07aa2fea236c0bb13690906084824088d32bcc19389a2853f157c14f444d8e9223dc41088d90dde22b2220c441111d111e43e8053106511060298846884302c454942e382e610d403e82e30d6d02260448ae687e3075410e8235046e08a4341853307e21f9c3938421039205f4585879f0fca0ed45ad81230d822d7c12187c0884308d41f88727046e1a0c3bc807108410fc610e8235046e08a4341837107e201c442a87650843014c4c943f192fa1d943418533039205f458588c312f20ed45ad81230d822d7c121892c87d70724457416980a62dda0b3c16702d21f440118758879b1efc3d943cb82f21b5a1d5c4a115e50b0e1618bf486fb138469f42f585ea344a198c9990366282a16ec9b105ba1c12019c03307d615ca18cc00303d906be0d789ec85c3192c18c42dd85c20b7218ecbd51a4e269a18bc9cf094222320cac7ad0f3a06543c341199aaa15f40f8408780120462009c013010d031e0638c5285a714542b640ad82ae02b20d3c1d9034d0b360bb877500461ce2155c1f716f500960808024855300643fe42a183ee2eca14ec3ab11f10a4e1e68bea84a311b412840db822e0ea40048b1b0582036c288850b0a262e1c08d832702b6257418f829302f20db43ed429392ba002458880af00c630241b5833d097225a20adc15b1622192a0c6c18d10d9010e16980430599069e00681cb07ee0f5c5f7848309da139c01181850b62069c232820300222da40f883df1319091e21183730df908661f8844c83db0f644e54161888e0c6c0b0815b062e0a741f082a1182629040818219048e14d40f6866109721b7420284bb08e608dc34d87810d21094e479836d0f61091e257823709a508666098447062e0a7418d815b02c2040c3ec41ed8a6a11020c6c74900a620820a6c39d1535039616b80cb83ee2c1a05ac231045208bc3ea4003801210842988417083a086405a8a550516001c22a800309e613ac50786fd019608bc3ec40cb883a105c29880090e1a1b044d986c68007086405a81cd03ae06340728421083a0a2c002858f019611540018417001205341528293097e30fc35e414d8842107452a841700121acc33084e70499032e22a8421083a0a2c0038531029a1b040f682530196236a0f6c455083a105c0048a0f08421074145800703da000c52a823d01ea091c0048ae305520c72123c4e70992051c4d9882912890536210841d0516001c20b853100121f3c386837d0b461da2072c4210432107405a828b000e2954298848d0436053205ac455055602d427584f30432063420e84170a6210840ec8009048e1bf40724247876a080419840b585560ed427584f30432063420e84170a6210840ec8009039a115438680b5048e0cc63728a23198d02d605a8c84855708640c6845503ae0aac198842103b21b9a198c41d082e14c429c814714520314198837d879200242528b8f0b9207ca198c0c9104608f2155c18d197e063410c81f7084207643728cc68527107420b853107c614e210cc2b5035b115419884170842107400482ab141e0d0419d8345050a063429881d7039a0acc10c85c917261c2425283e108d208f431f8b5f01ea0a4c4e989a9035a18ba149c5ad00ea12cc4a64219882e10740048a0f0a622cac10c8cb30a720f2461f8bb30d31086620e84170a621084004823d0eb6)) (q (ReplayFast.packedGroup 6 0x145460e844306c20ccc15741ff81620fc20d6c0b1000a07fc6714177801a06b405887e7000a1fa4291867702ee16141b585bd0b7e1f8c2fc85dd08fa122455887e504de1f8421a8a790962072c302879f06ea2d32137c291141906b60ea87d0800b120c00281aa82e72c543e840b183ae1f442c285bd0bf21f5c29681d90e4e05cc137835301620eec33b838f0a7a1eec193819f172606b41e68283091e0d1a058c7d10cee2c541c780b084df19dc25185350fae1164002c005056906b629e82f516fd004e33b8353056a2a9463484ab05060a1414b8013051d04d6206878e810b35f40a38c3f004d00160028085035a03141ec842d17b2075c22b845504ee0fcc09a8161044a08c43768b13136630fc37d41358566355c227813502f60d2c137822306b909be6ab823d09560d4a09ac1f7181500161ec8a49000a30fc444400587b20a2c0028453010b0f6409a808514aa29241374085810a03b45db83d906fe0d1409a836486ff04d41ec8bb701da02141b2800f0156042c6be43658b56047209ac3d918ee2edc076808507a613cc1a084f106ca099425083f1026a0aca1b2ca49187e1b1418b822f10dd09be0a3826e85371f9c3f086b90fa102161d182f307b231dc04281cb03aa008c202800d15c2003c25a829b01550d0e1da80c90dbd0cb624680d3041103161a080c484e71204139430b893e10fa184c0ff0202058a137cd7d015500ce137803286032b1c58142f5899a30ba16ec6971149016e4c9805b13910b6e076800f076a001c60d811c85a715c42cd81bc842f0f3c1e2842882ab139c10b40c5856a0a0400482b507b207b45dc833b070a217415a833b068a034c0628009056a0f6407681ed17720e14262866105a60552167c05509c1071605581c5004d0b3624683a285971f443f3872717461f82156c0e716710836297820c854b051c33589b0812b0254338429b860e336c51e8b0f11820aea149c0ed19d20f0c54a4277867e2e5a132cb670239098600d82f484b327fc12ac4db13f909460af8b6e8433198c2bf421789da145a102c17d121505ee5df8aee822730fc0d38b0c800f2d5c003897a80cb05ec5ad800900ca044c0a341ff801e31520d7ca61056a0acc14182ca82cf1e3c20680ab02ce1f441d08b270a0a2c2205fc43703961e7a058c003139a000c21340ab815602c41b5884e816320fc05580bf01620dc43bc40bf817e08d43bc40bf86e202ae42a80bf0ef20db442784a1107e1a2411b8231106e02ac66e8b15035e0e3c242828306a107ce1df83c10b3106be1c7866b08d20c9c0cf84cc834312fc2784187881a2c9a063cc230c361392058c0b1017f08ec42a40b1906e149c25780230e7a05cc13185bd0bba0acc14682910162213461088528163215429380230e7a05cc13185bd0bba0a34148884d160219e2055c23b016202ac58f800c81631de4241852f1a020db442740ab84761de411b88370e7a2d541b68aad109e0e3c33584a115e60c9c640815d059d026647a86250212208204bc86d11f6103447b4087868e11ac055406985ca0d4a020c1cf06d6209a005c00500160044020808717cd00ee0ea82030906008c11e821500d20684369803b012e026410b80b103b2024405f8ae1018e2ef40d740c781622e0c4f440bf840608542328251042e02440c382d700ce02fc1ff8a51187606ba034c0230406120c11e821708ca061c03484ed07ae139c4f1898c80d3120c0e580b100d2012425489ab161a0dfa034c203132e01a45f384cb15ae0962034c203004602c40ef8473015220e45ba877513a201a2058c20308ca07cc29784b5018e07c40588011049d07ce1018023047a0d1410589b501f627d20d0c099012e011436940c78046031c241833917a1031e2418215042e080c0ec8339067e0a040e5857d15c2048c27d84cb112a30943698997061101a6013878f10de220405d85a103fd012e244804b08ca061c1cd842680970ed4241846503e601a40a3820514562fb419e857d028e03445ae8219144a031c3618b57030e06845ae814703ba0674132829b009508662f186d48343061c17583e3034209920f9c46502fa326c1018b5b03e501a6034806b00c608645ab8483030e0ce41a284491aca28d431a87d8843301a418181dd00d6018c3618465030e09545ae81bf15160cb4361830304aa2d740df834300c6061c10c88eb16c6348453182a9069109565f689a70dbe071a10cc30309062d745f486ab056a1f62034c48300d22d7461c801b0032359436f8b7d056a0d243ec8cc5064e2f5416d406988ca080c1c4400f89e6003c0a3833d000e13cc007814700d2120c5148365009501a6279800f163e051a007c4e709da001c28b866107ae31dc279806905fe018c5968b5d04320ad4007421988ca2fb413086df03ba05f410e8c88801f139c27680070a2e19841eb8c7700d6018c0078009090609dc23f825504c2086213bc48309ce13b400385170cc20f5c63b806300d6003c00486f9047a072410c847d0925086628b821907be19ca06ec02301b9001e230800907ae139c2798483000e106c1ff86b304ee0bfc15687d9009605e41fc427788c2120c004800707ae106c35984e707fe0b5c27981470096032449882ac809703243ec40078006118400483d709e6120c5eb8b5d000e0f8413b800f0526051c512804b068a) (ReplayFast.packedGroup 6 0x75401d802300120f5c28a8c7700ce018437c8cdd0479016e0068ad700b60e8c10b8665176e003c279856b022601d44fe405b85ae069c048805a8347130413e41a180e21b9a079c23701e608d4114821d03ae099c0e4866503de10840d040f3846a08a411b84230a660ec435280f30792068615086ce831732d43634183968e29020bdc1470bbd05de133818281670554278824c80bf0384376403f89ce07ca003c23b046208942418467001200fc00380b3082a05dc1da805e82ef2eac1ec83b504a22d42059c48310ae306a003c009000e120c059845509ed02ce68e841d082e068201ac03519a602cc58a883482e7002421d4163889e03d41f24127824e26d20abc3b504bd04f62468292826f08640c5412f80322912096c28100c9048e1d0812e823f2aec2dd861d0b7a17540298ba30a56103c1cc8cc9164610cc03c8bb10316292c1764119801a2c8415a811903aa0764279812309ce1bb401d8023091a0d1419c823d0afa2674124411983b22c8407640f380122eb205cc20500322d12009c013113a02e41b68796819f0b0c53440b9802622741b5823b1149004e00987970cda004c3cb8119004e2c5405c80130f2e00241cf8395112e228414380bd160502e600987970cda055c0098797027a008c3a18027023e0e9c1d888a1112e03cc084812d0942033c64580b909d604da096c02700261e5c0118743027a047c1d88897074e22840ab817501ce0d9c14681ff113621e4447411f804e055c09e811f114204240b1817302ee20f405c812d084613f2096c0130f2e039c0b98367027a008c3a1800902f600241e3841b09ea1464299812d110905de009879701ce0d9c0ab8323027a0024244817702aa068c2638559026d068e09e848900261e5c004817b9966223a0bbca8918c905ce09e80090a1a145425381af16ad058e013815700261e5c011874300e203cc4d4411f80261e5c0738009055a0c9c2a9811f069210e414c888e82af004c3cb813d001219b4013839f072a225c4508b03058e311c2538b68827b004c3cb88a7027a0e3c1d08393004e091c450413d80261e5c58a8119846a2212009c13d111e128400984b9090e21dc15a847b090e0ce41a281191339004e2508cdd114e004c2858537185e221432888a08027009c00988a702ae2bf4442415786e208dc4524013802604f411888768027055c01380bb01ea058c450801305b9058e34e8237019d055e0138885162a0e544508013027b0dc44524137962a2212098c4a1190103ce1678053112d03a60e2816702e501be16b80710e0101a60be81170cba00640a14065874a34a201fc4830a5e0edc25c865b151d00f6011810101fe22c201ccac50a920e5a010c89f0656273a003c00719b9006600480c90032089401082a91319008600c8225027a034c064815700c600fc1978021056a1b3c034817b196900861a2860a803303cc06480d3047a0084004803905520acc00c403982ee00e401e81dd088a2fea00cc0f30192034c11e81770042002409e8131026e0064154806f03ba138c22281c702c6360c13a81850dc2017c5d5869104b2280202fc34704a6052465a402181e604dc09e8b5b01a6002409880c9003207645cc806500be11bc1fd802105d609d407482b3001a072c24186a709a21a1444641778a6a058421e8bde81e708dc10e81d7026e04f40698009026203240e182a900be055c031803f007a327c079835f170e09cc0d18177088609bc09184250d0a273a139c0d3056a0b6c1a28ce313fa32d4342868c838708dc09b813d16b6002406480190566068c5e682e10a2a00fc33941a3846e08740eb80d30262032413481c903862ae451581a3139e1a140078aee838708dc10e8137027a2d6c069813104d2072413786a70346070c360426f81922e9465a86ce82f7003c0bd424b865e08f2123c1170559083631581c683ff0ae408481ff1a660dec28185eb0bb60c420ffc5010a0a2b2c6a341f38a5e09ca0f5c3c503e5011e378804683a7120c106404b801e012a022c15f008906be20d824682af04dc2a7404582ae01120c2c185154506b634982c482ef05140a18d111a2d05ce0f5874a82cf071416780590e7d04be32c8b3302a204bc2f9413580a62aac078ca5716ed02fe1d881d28163147c508400581621f9c00287eb01e2059c05f80f102e502fe05f819301e21f4405887e7000a1fac28e838f0a7a04d4187843514862b6c5c38ac109760c9c3e087e30b0a16f42da85dd0b5217fc125835902a20c5209ac0050fd602c43f381350fc203c43e880050fd616142db86170a7a045c1c7830701621f9c28e86770576141426f847309661fa42ae81af124902fe07883070fa202c43f38177035a02fc15d41ad81621c9c0bb80f10fa21f9c00287eb0b0a1ad426c87e1163a1e7a0bbc0b10fce001409a87ea81e303c43c780050fd602c43f381d50e4e103421b810d14be35a40c987c112be14f20b5c16b0742103426785051ab103c60e4879e8027128431e40058fae0014009878f016207fc0788727035a194c0558053059633dc1a940f1800a004c05887e703fe1f44295817701562aec2de85f906a603c414d8d47080a15543f240f184de28ec62d8c768027123424181ff047a07fc3e887e906d61f8c25580f10fae16142de85dd154a18b4146801316d509be51d8cf70522))) (q (q (ReplayFast.packedGroup 6 0x30c4238a5b129e0b045ed832712ba32641b6823b0fb5030e5588007193102de05a802902ea14b413185bd0bf22ccc30a884701b6253a05ac02902ea14b413185bd0ab617e44aa8b77009a02dc4b58b330c2a211c05a894e816f00a40ba852d04c616f42ad895516ee013458a838f012202dc58c8ab1000e1f6205bc02902ea14b413185bd0ab625542208b7680531d74011c0910186008c04880b70052082c2a8860f07ce075422f40c182d62d2205bcc37032101860e6806100061a14227856080c30184001893b18062cdc68e85ef03b204bc05b844f181502de0fb8bb50d89018605b800303b2113c0eb8c0b018207dc4df80610ac9030607d83e4816f264c22783ef0af502d60018a1304f60eb403381468167045c1d582c902b22c42053cbb113d1027e3a887110025026e0ea8932812b035c2a0408d93ee289a044c3a51581021616b88991355020e4c287f280eb03ec4da404593d2000c022406f80de27a400189ff068a0954500406f868227a2033c9e900bf0d141a0833b00bd01860018685025e2c3202fc003140227fc4fe89fb09b6116c5008c0708ee0f9a02dc9130f7901161a084fc807f006463f403b813e14ea00dc00900360df201ac39f1ad500960018c9a803f01ac047844b035a0c6c08882f90285003e28f839d146d003614882c11059000e001800f01a6003c01282b5016a003422a8457001e206401d8003004a07340a38593003e00d43b38aeb1aed00d601d800d08aa000c22b800f1032007c28887151aca08c401282b502c62ce43ec401f8006051c007821b0462003422a8661003e2b6c51883f505f60d7409d401f801a073400181470b26003c5b686611aca086c1188025056a058c0eb8a1506920d7400f803f0fb1007e16c80e2801f003c16b8025160e003401d845508ae007c0b0803d0dea1b1200fc405001a075c01282b50076058c0078419083e007c0ec854d00b60b5c22780350089016e25d887f1126148423989771a1900d60068025001e000c0e680491ad9003e01d8003001a073422a8457089e2ee45df800f006a302c02d858f00221b0465a405b8d8a181c1504035841600342278582800700340018034808b2f8c4d0403f801a107c20c80090d66115422b836915b900d60068025056a075c0ec8034804b00fc01d80c504ee00ec1ec800d007e0a045ec80c503b200940858084807f009400681d903ae000c01a4025804a2eac01f80b5197d00fe0068319004a2eac0048045007e34940468089028101161a08276807f003401281631756075c01f8bdd0676051a01fc00d0632000c22b802502c62eac1ec8009007e0a3418586230ec612e44bb841907ee0c5c56d85cd054900fe00680251756051c4f88345054500ee001800c804b00340018025018a09da012c00d03da0f6422a81d703b20024012804d0892006c17f859f1a222ee4262838b13fa025433e4025818a051a00fc00d08aa115c0eb8009019a1982007c0090c462bba006c03b004a003c15a800d007e007c16d810a807f2edc1a2809b0239007e006800f056a0f6401d8bd7187e2dcc5db8665004a007c0bd80b304ca08dc25081dd08e229c4159403b9642003a012c01f001e0ad41ec80ed17de134406282fd05fe093200fc00f056a1bac118800f001a123462a400f804a0f5c00f8bab068a0cfc007817b026630fa007c01f05e60094070833f068a2eac1eb803b001a0024268800f09da07740bd89fd187e0fdc0e083d3053a00fc37e8450803f009401d800d003e011416b80e500b50116076800f00e1007e006803b03ba00940048045040e080c00f813d07ae13cc19a8bef18fa02da022c00d00760094268800f1326100402d402580be00ec006804505e62eac1ec800903ba2904033823b0446018461f83f707a618a417e822304762c6401286c51afa2082012c33b020200945c880830315019e006803b03ba017c02283d900de21b465a86c5015200741a081b9184e019c0e3406f808a2eac61f8067808a0f6401d800d17de0fdc0ee805f00122acc3678bdd06761b1202fc04517560f64004822f0462273c3ec8c3f07ee0f4c5f786b305fa32f431e89fd180e1a3a022cb97008a003406582d701a60682022c00d008a101402f804d007a1b142e2403d803200f4053405f801a00ec02281dd00be03b40338c3f0382290c02d8701070213c46c08cb503a21b12033c0131112222c43f82e30e8101864368cb50d8a28b407f832880bf0b5c01d805b834627a2022c045044a003401d8b6503ba016c67882230c52086c37981770336002436786c501821f6202dc223044a2142022c00d007607745b28a41008a016c02f831c80b7003401d8b6519e2077452080450336016c10082f680b705246368d80808b18a401d81f7196a01140a486c5145a0c245ee81db078500ee01d8237045208d40e486cf04ce2eac10e805b09a22a7c1a2847d001e07bc03f817f024d016e11b8235139e2eac1ec80f3069d00ee11a8229043a08dc01d80f307861b3c5e482aa807708dc01d81c9046a08a410e800d09a22a7c007841b00b60bec02483dc80b70c1460780a7152232144e7899d089900ee00680ed07e203cc00784f3066e01ba006c00d0076046402d81f717560b3402fc2d7160d00ee08c800d03aa008c268803b00be055411e84ab0fb100ee006805b09a2) (ReplayFast.packedGroup 6 0x24dc2c2837117420aec5a985b5036216a400f4035846a0092018c5291a8e17dc30e842f0be216a453685fd021205d403d8a811ae22e9c0188035003d0746250809580d6018c0e840618762010e1d38043076a0cfc1f48bd509e6135c0388061132627a44ff82e90129018627989968087122427484ef08fa066c1ef804280470184011409f80c2027a04bc061012d037603080dc838b01840e241c180c20702118c0610c8508b60308c988457018455e421f80c21a8a09dc0610275086e030882a843301843e4421780c21e9a106c0610fd9082e03087f881cb0184072420380c21ee2100c0610fe107fe030877e83eb018446841e980c224720d6c0610fe90666030867a82db01843e9414380c2240209ec0610ff504d603088d2824f018448a412591f60a0448240a58286100c53740958b8e09f2046c95701c624d401f8af68103120c052403b81f600ea01acd370a8a064404a8586803f0fb4018802b0a76152c2c4857503d20662009c01f006a23b4009881f00c2020400188df0502049c474886b026a015615b8278806b004c40f812700c207d4474401f8026207c09388e100aa020403088e900fa14a401a401380060184474812511da007c00988e108160e7450f4013811a049400987af02da0d54004813c82db0494476812700261ebc0b6808100c223a421a84cf10d5023604681ce803f0204187806107660ea400f408d80260232092c0130f5e000c1da812502f30dc40e741259b0e252a040c8e30102032446f844b024a207c00987af19fe04f61b688e4824b01840928b628193018409e408191c6073c040808d86e21eba040c8df039e004c1b588e50522039c2a98ae900c2207c4738109024e23841cf805514ca23a200fc12711ce23a447088e30706175c2f88c188027097c1da81ff071e013446f80c902f206b409388ed166217dc217886b166a2ddc45588e300c2007c4748081011a11cc1c781ad166217cc2e985f10bce049c1d483b311ce2384009841102a20bc430f8a5283ff06b458c83b511da165c1d988e711c21f74208886a824b23a446f8125024e21ac0ff8aff11d907fe146881f0006049c435805301e2238c14888e506d6073c24184fd071e2bea078c0f1184107d657f886a83e714142f441ef80e20b3c4c941ab8906000c0d5412b80a614a409541ed892e0eea0eec0031921076e0018ce283b3000c4c440b3800602ca0ebc2e30579075600186e282cf2cac14f415f85ae059a0adc15f02b503a603880e91325070e1c988d6825704ac0a88d6a807f070c4484023804600fa061c023187902ce01180c280130024059409f8046027a097c023025d0746004832a82ef008c0bb4021801200820c6c0230319059e0118166817f002405f41cd80460982074c02301d1072e00482508097008c02540bd801202f2067c009019d056e004815a8087002402141c580462fea0e1c02303e907060118b648373008c2a641af80461daa0d6c023189d06a60048294834f00245ff41a380120b9a0d0c023181d066e0048b688317008c2cf417f804614fa0b5c0090add053e011814e82c7008c5e2416180121272057c009015d055600482c8828700241b94071804601c209ec02303b904ee011872e8267008c3aa412780461d1a08ec0230e910466011874c8227008c38e40178012005a088c0230e31042e01187208203008c39440ff80461cca079c0230ec103b6011872481cb008c3a840e380461d7a070c0230e35036e011874481af008c3a540d380461cda066c0230e55032e011871e8173008c39840b780461c5a05ac0230e45026e011874e8123008c396408b84063042003c061000d00fe0ee82050abd00a618182d5061900964b683710fbd004e02b800e800f00a4048809b000e211c52681d500261d7447b8441132a00f44da80bb07c9004e04d822d0456312a003c09104be026c04880070172249a003c007129e026c0488029004a051c00985330c9e000c1728b9f09f9004e048802912c6001c4a7839100260b440768a06804b1f6c06988f70052258c003894f072202d2003c09b02fa0244004842b007e25ac00380250006319c62584c701920f4406e834318f606a4045806b079500fe04d8091007e03241028927016e08bc47b40b7813608e410f870e807f1f6c04d803f11ee08b4624403f813605f404881f7016e249c5a2820516b600fa05bc7db0052258c1c980b586e225a411f81f7013605f40488b5b0442246c490409b9266026c01489630b3a253a04dc0230eba24cc04880b70136013405a81dd0b0a16f42da855b0b522ddc4aa808f0896032c4938b5f0186012c34f40cb8052258c261810f0419030e5af804b09f9026e011875d126614b40148963013602dc01180070122312458c87da816f00a44b1896b07262c5449940b580461d74499852d0052258c04dc847149a04246bd80128123008c0148963012225ac25e851f071e1d740ba809b129e02dc6998d1912aa0adc52088bb00f602d205bc17502a202d600780570025026e1d988470eba0244061896a812302443ae83b1129e0ed4423802912c6223c02c8241013502461da88470762253c048805500e2264a014c0b512d600a406180b7108d02d605a893309920e9c062c0030ab1030e0918012816f02d449983a900d102d60148091162a0e3c05a80b712d6)) (q (ReplayFast.packedGroup 6 0xecc030817d009603fc001806b01220e4c0888035140d01ae1d98117064e0a9c0aa40618086002405c804b01fe11d405a858506d62c942de80cd012217e408b83a900262ce4002815916220552025c17f0172012c0dc80b5178e16d42d48043076a02cc0858ab1012229640ef824a8097010c1da80b3000603140ed84c7009608740e4814f034a193408840438276010c11480b50222018407f803500d612ec25e809116361ae4080406b845202d4088806101fe00d40648043027606e435c818702020e4c564809080c3010c24681d88087000c0218cdf01fd010e00281110276185405a839d0006103c50383a9012229fc020c43703920382009c13b03721952004c0090086314402082370025016e26485588087016c020c009000601046288b1500862f2c32b81d31051010e58a838f00120104628878710da0db4040887300d61a32020cb150012010443a8391072a21bc0b9802680830e3c020800316ae08ec0e7800916060dac4394041847600243468bcb06021a62004c0410086004c03080f506e2073c0d581e915fa086c30a8b15028608ac1c98009024d018602180130082039400180610436027c0918241162a07a4093838f035608c42648b5708d101860208203047619b411840438392010402180dd0405010e11b81788083018402181ab0082103c3678b2110bd018603980610086000c03b804d1686063203bc04300e6018459081ab00061b1c07383b10c922d5c31e862701320cf40c0810280e703a4030c1570085016e11a80128087010404b80f30266010464780890766010c12f87bd00b60dc403081ce8087010464780f3026602241d9890d00e6013402181470a12045c068815500b501ce07981330082323c04483b300062ddc2ab85d704be2aac3de805b056e0dc42e081d1039d010e0798133121a03bc2de8041191e0224026858501d62d14009404180860e3c020807304be010407987bd008601cc03b838f00060dc402d81cf0942023c035c4a100122bcc193846900d628a464083fc811f199c1408095061901060d5800300860e3c5ab84fd00ee0ee404d801301920aec2c284350b7a17e42ad80a504be06ac0e7836b091211f40698119120e010404780cf023e1dea069c52910f218f406f8824814b073c1b887b719ee1ed204dc043071e06ac0e783710006072411a8c9b02261e740ca810c80ef010c1c78003013606ac5ab81cf0d421b3c313832711ea0e5403b8820813703cc00b407381e604cc04480728087010c04d81750a5229d45ac88ad03923602021c09b14ea17f42df81750a522d6402185850026046c1f5409b808603cc001813301ae0ec450f404381e604a409981ab039e010c026815f06e235fc089404381e604a409981ab039e047416b800301360c841b881af02262a5c3138d67064614541c68b570522010c24480c3014a0cfc0ea409b81e604a409981ab039e050404d814501a60dc40d7866d022505160f985fa828303cc094813305ae000c09c8071074e26ba09cc029122d04a62948a751ad2015c2f885f30a0a10d42198d6b0bce174c0a8807905de0bc40928379057e16042e8412584e2173c15f411b85ae0a04583410f80060ecc50f4089811220bc079c40d01e3000c4ff408980a62bfc044891904820e540098c1701e502260788aff0582043c04488dc821f03c457f86ef159222ca078caff00a60b5c486863b01e2025c1468125056102be58d8513075a045c56f82c11622046c0ad80af063d03ce0e488b281d703ac48681c3121103ae21a80ef0c4203ac611891881df14a40ba80030bf2156c2ee83bb16ee2aac1c78667009a0adc2e08ca881d701f421a852902ea16bc3108c231a061b4446e8409021e130c5768a590c0606c422e80f115ea0ef425883590422126a06fcd47013605a44844077895e1a8433686ce80d70c9c1d5815d070d018667f8cfd03d60582028c3b700522ca2022c6f7031d00a60ed8045075e05f40018061018a1b0c0238051039a01ac00c802913ba06a2028c28103b9011e0018b570d860ebc299817d0c9e011c0a24045876a014403b804501be0d140a3404580ee037c13d8003183a01dc02281410389037e001860113d2265c2a14077985202cc4d34051839a0ad201ac0ff081a04ea016c017081a001a012c05100f22e8200bc025046e224c49b802d0fbe0094079800702ea2e2c58a8585071e16f42da868701f2156c01a88bf00ee013402b80530126254c42585450012072c4b3810f06ee24ac56c8959089603ac0e380ef0a1e06744308017027205ac0944077804a00b400380f302ea1f7c49b88930b0a16f42ad86870b6a00d445f80eb0b6e16442d4856901f62c541c78d6f16ee01dc0a8895901be112c0e380ef032604e40da8185043e15744b38aed1256143c430801702530a241a840df8252212a01acb3516a606c40b7402d806a248c016838f04be009411988fb071e212c35d814d1a96254c4b080df004a03cc0038239126e16140eb85b912b216945618903125500b60128239005900d61138025806a088c0124035924600d445f81e7039224da0f3c96d092a161401283710b721a2c2d280e703ce054c61980f300f21c1c117853b03c623ea0f3c0f3000e14a43838ba10c6a08bc42588fb009e079c29d403592da001c29480f302ea1c1c21b807b006a) (q (ReplayFast.packedGroup 6 0xec0b2401f886e01ec6b48c1714ea101c2f88a6d037a267c2c6802a802f29d42f88a6d0b52007c540400d819208dc00b800d0096235200bc0c9046a005c02288b5006a206c45e83b503b6031424481a30f4500d602687a903ea14a402b800901760db44648045116a14cc433812b0d3a0e7c46688c3099200d202bc045002e08a445a404584ba032200bc057019100360258057116e013409a83710f56000c1b580171196039c31a881d162a296c1c78395118a233c022800d118d015e025805706e208d43d5405786e2015c11a80230edd015e11a804d0006085c002878507622bec1ca805b0f49014611480c88097012c026c0db01920dc411a8012809701340fa88670096032411a817d11ae0e741c988c3119a01ac3d1404d819208d402583710045012e025881b009a0dc411a876e809b205c40a8b210c2a02aa025c0c900962bfc4338aff06e208d43c2404b82461582023c17502e2004a022c585155a2e8c2de838f009a177413685c0807f001c064403b8126151407b809d0a7500b60db8044800f06dc0038371008900964ef81b3131d003e0018991036627b2003c007046e03240db8c04800f00b4007838f008e2124347839f12a2132401f8849000e14a438180e30006156449a808d0c222aec01281c1158605442da819312522de401d8244808f00b4007838f016624a40718007008e0ebc0e48965048622f2023c02d001e0e3c0598929000e14a4071893519de16d40ab85a90fb22ac44b28a5903be2144196823c805b00b4078400f81c605d4003852914ea2d6445e81c9162a24d2002c00f0009010e114803c807300e408a821d045207241348d850086058c3608c790ce9010e00c83b3040900e60e48229043a048411a81a118fe002411b804300e200e4023801300361df402588d70f05012e57d8012808f11b4590807e8073009c23680388087000c26580c30ab100e60268785002601ec2b0843702ea35c460b80030aae10bc1c78c9b14da17dc3cd81bd171a064c4af8794806f00dc0094023801e00141d9801b002600e4021804d039205d401187910f420364582840d0f8602cc3f740238392003c00283b300860134001801b002601f421a8b770aae175c18982b7060609ec140806700461e3201cc043039200e2021c00f000a000c1d9830d04f6019c63d4039801e0014001817d0036004c0268063015e00e43c28795182e0e4c3cd81ab00a2273a01cc00f000a000c1d980390606012400186848073003c0028003076609ec033802380461a1201bc7ab160a1f3200dc00f000a158400d81ad006e07fc1d98039027a0e4c4fe40398ac2000c0078005003606b401b81ff076606ac5ab820b06d608040038029850200a404a84a8806f004c0298109072a00dc106807d0acd00de001830f0026014c120816d072a04240cc8005024604f41d88c9b169e159c53582190ac601e42d784c314b22bb42f3806d006e0de42e880a30001006e0018561001e0014009801b02da14b401c81ff00a633bc2de855b16ee08340968006807300e400780050006084c0034039803605b429680c9001e0014009804d15922bdc106401b8006003c002801b0072068402181bb00ca0b041438289034d010e0078005003600e40ff804d074a000c009820d165e016c09e4039874a01a200dc00f000a0e94001856103922002007c039001e04f4001801b073e0e440ff81ad03a62ac409c822c803700e4007813d00060b5c02183b5162a05b40be80c5008e076c263819705ca062c00c801a808700e4007813d0026158402b82d703fe01c40d5899504160e9c292899b0359003e009803902ea158402b80b1073a104400785f300f601f42e9821703060832020cba70b2a244201cc0430026010402b803903921e6c30a878a8073004c02080570072012c3c58b1507221e5409c878c80970724021c0130082015c334803902ea14a43c284370b4e1e6c06483af0f2a0e442a381ed0f110106020840f01e10106009817505ae01043cd89d5081602c410785f50be61e142f285d305e20bbc15b878d00860c3c27f828d05221e4c00785a702a601e42838433024a0d6a021c01302ea01043cd80b10bee187420585291a061e42020c78d007214a4009813900521e541c88c171ad61e1403e8a410f2100e600982d703dd004e00980b700720014088807100b2264a01ccb2101d900d631e8aaf0179004e020823701da00e409c8111006a03fc001813b016a29f435c85bd020217e40968013000900e60208039035603fa01cc4d7007200d4088403981220e4c25e8041009611cc03085371a0202440258473008203b425e839300c208840658537027614a4066849900e600e41d98281010d00e625e839300c205f402584730082010c0048221019614dc09d80050072042c08a8b4b12ee095c0f88a2d02c62872039c431167501860dc891e80970e4c0878393097a289c0a5813b0a52137431b85b314a60c845cd82b70c620104076800504b6040409880cd06ae17fc21b8a4101c10106076813b0a52010c00480b9009603fc23a8073000a102c1ce8041012212f412d8b710a3604040a586370b662e6c52982b702fe0c841488c8106c6145437f4041809603fc0398005073a04ec20580610086002405c847501da000c62183a9144212441418a1717060104063407382fe) (ReplayFast.packedGroup 5 0x1800103ee2ec2001c9e901e2001c1a080010452000c00382070032002c55481f7000a0022005c013007d00160028b3f05be2822004c003000e0064554812f138e09ec03784a4800f26d400081f7026d000e00180f0800b00144fc85d913b1000e02f8001000a082419f8993036605ea000c011000e07240058003001a001400a803d0012003c4cb826b0326005c0428be3147e30ec13e843701fa03e403d85cb05a604140508d51005e000200bc0050049002600481890aee28e42c48005170606444eb81e303c207944c889ed00662f4c4f38049138900560018009000a005c5c1801b0072157c00a401b8012001400b8003132e01244d58075147d002e1a2800b001100564da81f90c99002e002899c800f001c0088345001500460018009000a26cc01e8a23002a2ad400884b306762e0c4f74015800a0cc40d9801a802300140c48ab50c5e15dc259836f0bc227941928a04800f159415a803e800b001c00a8043000a007c00480110d890056002827b00ce002e03a8026800f002c00f8005000e004600183db046e08740458ba9067e326a005c007003e0024002821d046a1b1400e80a9156e03541a08b44800f008c00283db003e000c0038c11096e12d41128caf002215941278996800f00140118345003e0cfc0a380030672120c5ab8029042a088c5ee8177002a002c0648021000e265a014c0230906007c11e80f5004f00b40644023803e001402f8003001207f44dc81b30ac9007e11480c9036e07dc60a4007837e1bca002c0050392007c2b282b5000d007e0fb80a6800b001402880030192087401e8a2b003e003c4cb8331009212cc4d58640803f2e0c4f784b31569001600f80c904ce08d40288149001226d41a680ad175200e409f800501f609fc0074005804e02ec002401f843a0322002c0050f19006e0fd89de802f13544da4013850201c2002c235003e000c00680170036004c0028533001a011c2948b5914ea0e3c64d808100520dac140802302ce00ac37787c70f8a15e419382c7033e066a015cc9b00261dcc3238b048053006c009800d0f962c140d98040802f005c0d58798802f004c00d84d700ba19a40028003002e0e3c014802700621e5405f82810f2201545554029800a2d5c1b580290f25007e00682350026006c11b802b0f3619a4023801f0046009a00bc4371ad2005c60b402b8036004c002800d008e14a45ac8a750056020c01187830efa014c35580368057004c00d800d0a52011c5ac8a75000a2bfc01180c10d5e1aac3be401f8a5201ec1d08b33003e35ac2f88107009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19764 : (runProg 6 (evenMask 217) (s19764,get4 s19764 0) p19764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h48 h84 h86 h88 h92 h94 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u4 := (R (R (R (R (R Z6832 u30 30) u40 40) u68 68) u94 94) u104 104)
  have u18 := (R (R (R (R (R Z7241 u30 30) u40 40) u82 82) u94 94) u104 104)
  have u19 := (R (R (R (R (R Z7346 u30 30) u40 40) u83 83) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104) u108 108)
  have u52 := (R (R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104) u116 116)
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u3 := (R u19 (R u4 (R u1 Z91 1) 4) 19)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u36 := (R u52 (R u44 (R u4 Z1838 4) 44) 52)
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u51 := (R u52 (R u49 (R u19 Z2598 19) 49) 52)
  have good : Claims4 f s19764 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),(R Z5074 u86 86),(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17)⟩,⟨(R u92 Z1317 92),(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u113 Z2745 113),Z3769⟩,⟨⟨(R u79 Z328 79),(R Z5364 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u106 Z1749 106),Z3002,(R Z4127 u86 86)⟩,⟨⟨(R u92 Z603 92),Z5556,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1970,(R u63 Z3232 63),(R Z4582 u36 36)⟩,⟨⟨(R u79 Z790 79),Z5831,(R u79 Z790 79),(R u79 Z790 79)⟩,Z2339,Z3496,Z4919⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5105 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1427 92),Z7851,(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2793,Z3831⟩,⟨⟨(R u1 Z423 1),(R Z5409 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1810,(R u127 Z3050 127),(R Z4278 u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z5614 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2083,(R u63 Z3268 63),Z4739⟩,⟨⟨Z1069,Z6999,Z1069,Z1069⟩,(R u48 Z2364 48),Z3564,Z4958⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5149 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1464,(R u127 Z2840 127),Z3885⟩,⟨⟨(R u106 Z489 106),Z5473,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1899,(R u63 Z3137 63),Z4362⟩,⟨⟨Z719,Z5724,Z719,Z719⟩,(R u106 Z2180 106),Z3325,(R (R Z4789 u36 36) u86 86)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7157 u40 40) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2526 113),Z3620,Z4993⟩⟩,⟨⟨⟨Z277,Z5190,Z277,Z277⟩,(R (R (R Z1629 u28 28) u30 30) u31 31),(R u113 Z2940 113),Z4038⟩,⟨⟨(R u79 Z539 79),Z5533,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1933,(R Z3200 u30 30),Z4482⟩,⟨⟨(R u79 Z751 79),(R Z5778 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2236 u108 108) u111 111),Z3420,(R Z4867 u36 36)⟩,⟨⟨Z1236,(R (R Z7587 u30 30) u94 94),Z1236,Z1236⟩,(R u113 Z2634 113),Z3697,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5080 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z7729 u30 30) u94 94),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,Z2757,Z3794⟩,⟨⟨(R u79 Z341 79),(R (R Z5373 u36 36) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u106 Z1756 106),(R u106 Z3008 106),Z4154⟩,⟨⟨(R u15 Z622 15),Z5561,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1974 u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4590⟩,⟨⟨(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50),Z5872,(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50)⟩,(R Z2344 u111 111),Z3517,(R Z4940 u86 86)⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36),Z5110,(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36),(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36)⟩,(R u92 (R u84 Z1431 84) 92),(R Z2802 u86 86),Z3855⟩,⟨⟨(R u65 Z440 65),(R Z5417 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1815,(R u127 Z3062 127),(R Z4302 u86 86)⟩,⟨⟨(R Z692 u30 30),(R Z5670 u36 36),(R Z692 u30 30),(R Z692 u30 30)⟩,(R u106 Z2112 106),(R u63 (R u48 Z3272 48) 63),Z4743⟩,⟨⟨(R Z1074 u86 86),(R (R Z7018 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u106 Z2381 106),Z3589,Z4964⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5155 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1470 u30 30) u31 31),(R u127 Z2850 127),Z3971⟩,⟨⟨(R u106 Z498 106),Z5497,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1906,(R u127 Z3153 127),Z4410⟩,⟨⟨(R Z723 u94 94),Z5751,(R Z723 u94 94),(R Z723 u94 94)⟩,(R (R u106 Z2184 106) u108 108),Z3341,(R Z4816 u36 36)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u113 Z2531 113),Z3639,Z4999⟩⟩,⟨⟨⟨Z288,(R Z5328 u86 86),Z288,Z288⟩,(R u92 (R u88 Z1650 88) 92),(R u113 Z2953 113),(R Z4059 u86 86)⟩,⟨⟨(R u79 Z550 79),Z5539,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1943,Z3209,Z4510⟩,⟨⟨(R u15 Z761 15),(R Z5786 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2241 u111 111),Z3456,Z4892⟩,⟨⟨Z1254,(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),Z1254,Z1254⟩,Z2700,Z3735,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5086 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1357,Z7746,Z1357,Z1357⟩,Z2773,Z3810⟩,⟨⟨Z353,(R (R Z5380 u36 36) u86 86),Z353,Z353⟩,Z1796,Z3013,Z4186⟩,⟨⟨(R u79 Z645 79),Z5575,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1998 u40 40) u47 47),(R u127 Z3253 127),Z4722⟩,⟨⟨(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R (R Z6982 u30 30) u94 94),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51)⟩,(R u48 Z2350 48),Z3528,(R Z4944 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5117 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u92 (R u84 Z1435 84) 92),Z2806,Z3873⟩,⟨⟨(R u65 Z449 65),Z5429,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1868 u68 68) u108 108) u116 116),(R u52 (R u44 Z3079 44) 52),Z4314⟩,⟨⟨Z702,(R Z5711 u36 36),Z702,Z702⟩,Z2135,(R u127 Z3292 127),Z4749⟩,⟨⟨Z1086,(R (R Z7096 u30 30) u94 94),Z1086,Z1086⟩,(R u106 Z2391 106),Z3596,(R Z4969 u36 36)⟩⟩,⟨⟨⟨Z250,Z5160,Z250,Z250⟩,Z1492,(R u52 Z2860 52),Z3990⟩,⟨⟨(R u106 Z503 106),Z5506,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1920,(R u127 Z3164 127),Z4419⟩,⟨⟨(R u15 Z732 15),(R Z5759 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R u106 Z2188 106) u108 108),Z3359,Z4823⟩,⟨⟨(R u88 Z1217 88),(R (R Z7446 u40 40) u104 104),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2537 113),Z3670,Z5003⟩⟩,⟨⟨⟨(R Z297 u86 86),(R Z5332 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,(R u49 (R u1 Z1679 1) 49),Z2961,Z4074⟩,⟨⟨(R u79 Z557 79),(R Z5543 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1950 u40 40),Z3217,Z4522⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5795,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u48 (R u44 Z2261 44) 48),Z3464,Z4907⟩,⟨⟨Z1285,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),Z1285,Z1285⟩,(R u113 Z2727 113),Z3758,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5093,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1393 u83 83) u95 95),(R (R Z7799 u40 40) u104 104),(R (R Z1393 u83 83) u95 95),(R (R Z1393 u83 83) u95 95)⟩,Z2782,Z3826⟩,⟨⟨(R u88 Z393 88),(R Z5388 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1800,(R u63 Z3037 63),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z656 79),Z5580,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z2025 u104 104) u111 111),Z3264,(R Z4735 u86 86)⟩,⟨⟨(R Z1048 u17 17),(R (R Z6991 u30 30) u94 94),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2357,Z3539,(R Z4950 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5142,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u92 Z1439 92),(R u63 Z2821 63),Z3879⟩,⟨⟨Z459,(R Z5464 u36 36),Z459,Z459⟩,Z1873,(R (R Z3118 u108 108) u116 116),Z4334⟩,⟨⟨Z710,Z5719,Z710,Z710⟩,(R u106 Z2170 106),Z3317,Z4757⟩,⟨⟨(R u19 Z1141 19),(R (R Z7126 u30 30) u94 94),(R u19 Z1141 19),(R u19 Z1141 19)⟩,(R u48 (R u44 Z2467 44) 48),Z3616,Z4976⟩⟩,⟨⟨⟨Z267,Z5178,Z267,Z267⟩,(R (R Z1497 u94 94) u95 95),(R (R Z2906 u104 104) u116 116),Z4006⟩,⟨⟨(R u15 Z518 15),(R Z5522 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1929,Z3185,Z4458⟩,⟨⟨(R u79 Z743 79),(R Z5767 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u44 Z2197 44),Z3395,Z4850⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z7580 u30 30) u94 94),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u113 Z2573 113),Z3682,(R Z5015 u36 36)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5338 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u113 (R u65 Z1705 65) 113),Z2992,Z4110⟩,⟨⟨(R u44 (R u4 Z574 4) 44),(R Z5549 u36 36),(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,Z1959,(R Z3226 u94 94),(R Z4554 u36 36)⟩,⟨⟨(R u79 Z785 79),Z5809,(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2318 u47 47),Z3489,Z4912⟩,⟨⟨(R u18 Z1296 18),(R (R Z7711 u30 30) u94 94),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u113 Z2738 113),Z3762,Z5054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5077 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1318 92),(R (R Z7719 u30 30) u94 94),(R u92 Z1318 92),(R u92 Z1318 92)⟩,Z2750,Z3771⟩,⟨⟨(R u79 Z331 79),(R Z5367 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u106 Z1752 106),(R u106 Z3003 106),Z4130⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5557,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R Z1971 u104 104),(R u63 Z3234 63),(R Z4583 u36 36)⟩,⟨⟨(R Z810 u112 112),Z5854,(R Z810 u112 112),(R Z810 u112 112)⟩,Z2341,Z3498,Z4920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5106,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2796,Z3832⟩,⟨⟨(R u1 Z426 1),(R Z5411 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1812,(R u127 Z3056 127),(R Z4282 u86 86)⟩,⟨⟨Z669,(R Z5616 u36 36),Z669,Z669⟩,Z2102,(R u63 Z3269 63),Z4740⟩,⟨⟨(R Z1070 u86 86),(R (R Z7009 u40 40) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2368,Z3572,Z4960⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5151 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1465,(R u127 Z2846 127),Z3886⟩,⟨⟨Z491,Z5479,Z491,Z491⟩,Z1900,(R u63 Z3140 63),Z4366⟩,⟨⟨(R Z720 u94 94),Z5740,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u106 Z2181 106),Z3326,(R Z4796 u86 86)⟩,⟨⟨(R u88 Z1165 88),(R (R Z7412 u30 30) u94 94),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u113 Z2527 113),Z3632,Z4994⟩⟩,⟨⟨⟨Z282,Z5192,Z282,Z282⟩,(R (R (R Z1630 u24 24) u30 30) u31 31),(R u113 Z2943 113),Z4042⟩,⟨⟨(R u79 Z543 79),Z5534,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1934,(R Z3201 u30 30),Z4494⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5780 u36 36),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R (R Z2237 u108 108) u111 111),Z3451,Z4871⟩,⟨⟨Z1238,(R (R Z7614 u40 40) u104 104),Z1238,Z1238⟩,(R (R Z2645 u83 83) u116 116),Z3703,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5082 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,(R (R Z7732 u30 30) u94 94),Z1341,Z1341⟩,Z2767,Z3797⟩,⟨⟨(R u79 Z343 79),(R (R Z5374 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1761,Z3009,Z4158⟩,⟨⟨(R u15 Z630 15),Z5564,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1975,(R u127 Z3248 127),Z4638⟩,⟨⟨(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z6894 u40 40) u104 104),(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50)⟩,(R Z2345 u111 111),Z3521,(R Z4941 u86 86)⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36),Z5112,(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36),(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36)⟩,(R u92 Z1432 92),(R Z2803 u86 86),Z3861⟩,⟨⟨(R u65 Z441 65),Z5420,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1817,(R u127 Z3063 127),(R Z4306 u86 86)⟩,⟨⟨Z693,(R Z5671 u36 36),Z693,Z693⟩,(R u106 Z2113 106),(R u63 Z3273 63),Z4745⟩,⟨⟨Z1075,(R (R Z7020 u40 40) u104 104),Z1075,Z1075⟩,Z2382,Z3591,Z4965⟩⟩,⟨⟨⟨Z244,(R Z5156 u36 36),Z244,Z244⟩,(R (R Z1471 u30 30) u31 31),(R u127 Z2852 127),Z3974⟩,⟨⟨(R u106 Z500 106),Z5498,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1911,(R u127 Z3154 127),Z4414⟩,⟨⟨(R u15 Z726 15),(R Z5755 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R u106 Z2185 106) u108 108),Z3351,Z4817⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z7440 u30 30) u94 94),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2533 113),Z3641,Z5000⟩⟩,⟨⟨⟨Z291,(R Z5329 u86 86),Z291,Z291⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2955 113),(R Z4060 u86 86)⟩,⟨⟨(R u79 Z551 79),Z5540,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1944,Z3211,(R Z4514 u36 36)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5787 u36 36),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u48 (R u44 Z2248 44) 48),Z3458,Z4897⟩,⟨⟨Z1273,(R (R Z7693 u30 30) u94 94),Z1273,Z1273⟩,(R u49 Z2706 49),Z3738,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5087 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z7750 u40 40) u104 104),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R Z2776 u50 50),Z3813⟩,⟨⟨(R u4 Z354 4),(R (R Z5381 u36 36) u86 86),(R u4 Z354 4),(R u4 Z354 4)⟩,Z1797,(R u63 Z3024 63),(R Z4254 u86 86)⟩,⟨⟨(R u79 Z646 79),Z5576,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2001 u40 40) u47 47),(R u127 Z3254 127),Z4726⟩,⟨⟨Z1023,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z1023,Z1023⟩,(R u48 Z2351 48),Z3531,(R Z4946 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5128 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u92 Z1436 92),(R u63 Z2808 63),Z3874⟩,⟨⟨(R u65 Z450 65),Z5430,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R u52 (R u44 Z3085 44) 52),Z4318⟩,⟨⟨Z704,(R Z5714 u36 36),Z704,Z704⟩,(R u106 Z2167 106),(R u127 Z3294 127),Z4750⟩,⟨⟨(R u18 Z1095 18),(R (R Z7100 u40 40) u104 104),(R u18 Z1095 18),(R u18 Z1095 18)⟩,(R u106 Z2392 106),Z3613,Z4970⟩⟩,⟨⟨⟨Z261,Z5162,Z261,Z261⟩,(R (R Z1494 u94 94) u95 95),(R (R Z2883 u24 24) u40 40),Z3994⟩,⟨⟨(R u106 Z504 106),Z5507,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1922,(R u127 Z3166 127),Z4422⟩,⟨⟨(R u15 Z735 15),(R Z5760 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2189,Z3373,Z4824⟩,⟨⟨(R u88 Z1218 88),(R (R Z7470 u40 40) u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2538 113),Z3672,Z5009⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z5334 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,(R u113 (R u65 Z1695 65) 113),Z2965,(R Z4082 u36 36)⟩,⟨⟨Z562,(R Z5545 u36 36),Z562,Z562⟩,Z1956,Z3220,Z4534⟩,⟨⟨(R u15 Z766 15),Z5802,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2295,Z3465,Z4909⟩,⟨⟨Z1286,(R (R Z7701 u30 30) u94 94),Z1286,Z1286⟩,(R u113 Z2731 113),Z3759,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z7801 u40 40) u104 104),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2787,Z3827⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5394 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,Z1801,(R Z3042 u51 51),(R Z4270 u86 86)⟩,⟨⟨(R u79 Z657 79),Z5584,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z2027 u104 104) u111 111),(R u63 Z3265 63),Z4736⟩,⟨⟨Z1063,Z6993,Z1063,Z1063⟩,Z2358,Z3540,(R Z4951 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5143,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u92 (R u84 Z1440 84) 92),(R u63 Z2826 63),Z3880⟩,⟨⟨Z471,(R Z5470 u36 36),Z471,Z471⟩,Z1894,Z3124,Z4338⟩,⟨⟨Z712,Z5720,Z712,Z712⟩,(R u106 Z2171 106),Z3319,(R Z4758 u36 36)⟩,⟨⟨(R u19 Z1142 19),(R (R Z7127 u30 30) u94 94),(R u19 Z1142 19),(R u19 Z1142 19)⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3617,Z4977⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5180,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1499 u95 95),(R u49 Z2920 49),Z4018⟩,⟨⟨(R u15 Z519 15),Z5530,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1930,Z3194,Z4466⟩,⟨⟨(R u79 Z744 79),(R Z5774 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2215 u47 47),Z3397,(R Z4859 u36 36)⟩,⟨⟨(R u88 Z1228 88),(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2575 113),Z3684,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5339 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1712,(R u106 Z2994 106),Z4111⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R Z5550 u36 36),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,Z1960,(R Z3227 u94 94),(R Z4558 u36 36)⟩,⟨⟨(R u79 Z786 79),Z5810,(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2319 u47 47),Z3491,Z4915⟩,⟨⟨(R u18 Z1297 18),(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u113 Z2739 113),Z3763,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5078 u36 36) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1324,(R (R Z7722 u30 30) u94 94),Z1324,Z1324⟩,Z2753,Z3773⟩,⟨⟨(R u79 Z335 79),(R Z5370 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u106 Z1753 106),(R u106 Z3005 106),Z4142⟩,⟨⟨Z618,Z5558,Z618,Z618⟩,(R Z1972 u104 104),(R u63 Z3238 63),(R Z4584 u36 36)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5862,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2342 u111 111),Z3501,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z5107,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,(R u92 (R u84 Z1429 84) 92),Z2800,Z3847⟩,⟨⟨(R u65 Z434 65),(R Z5415 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1813,(R u127 Z3057 127),(R Z4290 u86 86)⟩,⟨⟨Z671,(R Z5663 u36 36),Z671,Z671⟩,(R Z2107 u42 42),(R u63 (R u48 Z3270 48) 63),(R Z4741 u36 36)⟩,⟨⟨(R Z1071 u86 86),Z7012,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u106 Z2379 106),Z3575,Z4961⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5152 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1468 u30 30) u31 31),(R u127 Z2847 127),Z3903⟩,⟨⟨(R u106 Z492 106),Z5480,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1901,(R u127 Z3151 127),Z4374⟩,⟨⟨(R Z721 u94 94),Z5746,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u106 Z2182 106),Z3327,Z4811⟩,⟨⟨Z1171,(R (R Z7434 u30 30) u94 94),Z1171,Z1171⟩,(R u113 Z2529 113),Z3633,Z4996⟩⟩,⟨⟨⟨Z284,(R Z5313 u86 86),Z284,Z284⟩,(R (R (R Z1631 u24 24) u28 28) u31 31),(R u113 Z2947 113),Z4046⟩,⟨⟨(R u79 Z544 79),Z5536,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1941,(R Z3203 u30 30),Z4502⟩,⟨⟨(R u15 Z759 15),(R Z5781 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2238 u108 108) u111 111),Z3452,Z4874⟩,⟨⟨Z1239,(R (R Z7617 u40 40) u104 104),Z1239,Z1239⟩,(R u52 (R (R (R (R Z2670 u20 20) u36 36) u50 50) u51 51) 52),Z3719,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5083 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u19 Z1355 19),(R (R Z7741 u40 40) u104 104),(R u19 Z1355 19),(R u19 Z1355 19)⟩,Z2768,Z3799⟩,⟨⟨(R u79 Z344 79),(R (R Z5376 u36 36) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1765,(R u106 Z3010 106),Z4170⟩,⟨⟨(R u15 Z632 15),Z5565,(R u15 Z632 15),(R u15 Z632 15)⟩,(R Z1976 u104 104),(R u127 Z3249 127),Z4698⟩,⟨⟨(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50),(R (R Z6939 u40 40) u104 104),(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50)⟩,(R Z2347 u111 111),Z3524,(R (R Z4942 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36),Z5113,(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36),(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36)⟩,(R u92 Z1433 92),(R Z2804 u86 86),Z3866⟩,⟨⟨(R u65 Z446 65),(R Z5421 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3068,(R Z4308 u86 86)⟩,⟨⟨(R Z694 u30 30),Z5678,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u106 Z2115 106),(R u63 (R u48 Z3274 48) 63),Z4746⟩,⟨⟨(R u18 Z1082 18),(R (R Z7021 u40 40) u104 104),(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z2383,Z3593,Z4967⟩⟩,⟨⟨⟨Z247,Z5157,Z247,Z247⟩,Z1490,Z2855,Z3978⟩,⟨⟨(R u106 Z501 106),Z5501,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1918,(R u127 Z3162 127),Z4416⟩,⟨⟨(R u15 Z728 15),(R Z5756 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R u106 Z2186 106) u108 108),Z3352,Z4820⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7442 u30 30) u94 94),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u113 Z2534 113),Z3647,Z5001⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z5330 u36 36) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2956 113),Z4062⟩,⟨⟨(R u79 Z555 79),Z5541,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1947 u40 40),Z3214,Z4518⟩,⟨⟨(R u15 Z763 15),(R Z5788 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u48 (R u44 Z2249 44) 48),Z3460,(R Z4905 u86 86)⟩,⟨⟨Z1282,(R (R Z7695 u30 30) u94 94),Z1282,Z1282⟩,(R u49 Z2707 49),Z3739,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5091,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1370 92),(R (R Z7752 u40 40) u104 104),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R Z2778 u50 50),Z3816⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5385 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1798,(R u63 Z3025 63),(R Z4258 u86 86)⟩,⟨⟨(R u79 Z647 79),Z5578,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z2002 u40 40) u47 47),(R u127 Z3257 127),Z4730⟩,⟨⟨Z1025,(R (R Z6988 u30 30) u94 94),Z1025,Z1025⟩,(R u48 Z2352 48),Z3536,(R Z4947 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5138 u36 36),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u92 (R u84 Z1437 84) 92),(R u63 Z2814 63),Z3875⟩,⟨⟨(R u65 Z452 65),Z5462,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R u92 Z3101 92),Z4322⟩,⟨⟨Z706,(R Z5715 u36 36),Z706,Z706⟩,(R u106 Z2168 106),(R u127 Z3295 127),(R Z4752 u86 86)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R u106 Z2393 106),Z3614,Z4971⟩⟩,⟨⟨⟨Z262,Z5163,Z262,Z262⟩,(R (R Z1495 u94 94) u95 95),(R u88 Z2889 88),Z3998⟩,⟨⟨Z506,Z5508,Z506,Z506⟩,Z1923,Z3175,Z4426⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5765 u36 36),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R u44 Z2191 44),Z3378,Z4825⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7473 u40 40) u104 104),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u113 Z2540 113),Z3677,Z5010⟩⟩,⟨⟨⟨(R Z299 u86 86),(R Z5335 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,(R u113 (R u65 Z1701 65) 113),Z2978,(R Z4084 u36 36)⟩,⟨⟨Z565,(R Z5546 u36 36),Z565,Z565⟩,Z1957,Z3224,Z4542⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5804,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2303,Z3467,Z4910⟩,⟨⟨Z1287,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),Z1287,Z1287⟩,(R u113 Z2732 113),Z3760,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5101,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z7813,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2790,Z3829⟩,⟨⟨(R u1 Z408 1),(R Z5405 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1808,(R u127 Z3045 127),(R (R Z4274 u36 36) u86 86)⟩,⟨⟨(R u79 Z658 79),Z5585,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z2028 u104 104) u111 111),(R u63 Z3266 63),Z4737⟩,⟨⟨Z1064,(R (R Z6994 u40 40) u104 104),Z1064,Z1064⟩,(R u48 Z2362 48),Z3543,Z4952⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5146,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u92 Z1443 92),(R u127 Z2834 127),Z3881⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R Z5471 u36 36),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,Z1896,(R u63 Z3127 63),Z4346⟩,⟨⟨Z715,Z5722,Z715,Z715⟩,(R u106 Z2172 106),Z3320,Z4759⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R (R Z7154 u40 40) u104 104),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R (R (R u49 (R Z2524 u17 17) 49) u50 50) u51 51),Z3618,Z4978⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5185,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1606,(R u49 Z2927 49),Z4026⟩,⟨⟨(R u15 Z524 15),Z5531,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1931,Z3198,Z4470⟩,⟨⟨(R u79 Z747 79),(R Z5776 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2229,Z3399,(R Z4865 u36 36)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7584 u30 30) u94 94),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R Z2593 u82 82) u116 116),Z3686,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5353 u36 36) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R (R Z1734 u2 2) u36 36) u42 42),(R u106 Z2997 106),Z4118⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z5553,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,Z1967,(R Z3228 u94 94),(R Z4566 u36 36)⟩,⟨⟨(R u79 Z787 79),Z5814,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2326,Z3493,Z4916⟩,⟨⟨(R u18 Z1308 18),(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u113 Z2743 113),Z3764,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5079 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1330 92),(R (R Z7728 u30 30) u94 94),(R u92 Z1330 92),(R u92 Z1330 92)⟩,Z2755,Z3793⟩,⟨⟨(R u79 Z340 79),(R Z5371 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u106 Z1755 106),(R u106 Z3007 106),Z4146⟩,⟨⟨(R u15 Z621 15),Z5560,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1973 u104 104),(R u63 Z3241 63),(R Z4587 u36 36)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5866,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2343 u111 111),Z3505,(R Z4938 u86 86)⟩⟩,⟨⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u20 20),Z5109,(R (R u4 (R (R Z162 u2 2) u3 3) 4) u20 20),(R (R u4 (R (R Z162 u2 2) u3 3) 4) u20 20)⟩,(R u92 Z1430 92),(R Z2801 u86 86),Z3854⟩,⟨⟨(R u65 Z437 65),(R Z5416 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1814,(R u127 Z3061 127),(R Z4294 u86 86)⟩,⟨⟨Z689,(R Z5669 u36 36),Z689,Z689⟩,(R u106 Z2110 106),(R u63 Z3271 63),Z4742⟩,⟨⟨(R Z1072 u86 86),Z7014,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u106 Z2380 106),Z3579,Z4963⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5154 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1469 u30 30) u31 31),(R u127 Z2849 127),(R Z3911 u86 86)⟩,⟨⟨Z497,Z5487,Z497,Z497⟩,Z1905,(R u127 Z3152 127),Z4402⟩,⟨⟨(R Z722 u94 94),Z5750,(R Z722 u94 94),(R Z722 u94 94)⟩,(R (R u106 Z2183 106) u108 108),Z3335,Z4815⟩,⟨⟨(R (R Z1181 u83 83) u95 95),(R (R Z7436 u30 30) u94 94),(R (R Z1181 u83 83) u95 95),(R (R Z1181 u83 83) u95 95)⟩,(R u113 Z2530 113),Z3635,Z4997⟩⟩,⟨⟨⟨Z286,(R Z5325 u86 86),Z286,Z286⟩,(R u92 (R u88 Z1649 88) 92),(R u113 Z2952 113),(R Z4058 u86 86)⟩,⟨⟨(R u79 Z545 79),Z5537,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1942,Z3208,Z4506⟩,⟨⟨(R u15 Z760 15),(R Z5782 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2240 u108 108) u111 111),Z3455,Z4875⟩,⟨⟨Z1247,(R (R Z7689 u30 30) u94 94),Z1247,Z1247⟩,(R u52 (R (R (R (R Z2671 u20 20) u36 36) u50 50) u51 51) 52),Z3733,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5085 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u19 Z1356 19),Z7744,(R u19 Z1356 19),(R u19 Z1356 19)⟩,Z2769,Z3800⟩,⟨⟨(R u79 Z346 79),(R (R Z5379 u36 36) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1789 u3 3) u36 36) u51 51),(R u106 Z3011 106),Z4178⟩,⟨⟨(R u15 Z634 15),Z5574,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1977,(R u127 Z3250 127),Z4706⟩,⟨⟨(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),(R (R Z6960 u30 30) u94 94),(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51)⟩,Z2348,Z3527,(R Z4943 u86 86)⟩⟩,⟨⟨⟨Z194,Z5114,Z194,Z194⟩,(R u92 (R u84 Z1434 84) 92),(R Z2805 u86 86),Z3868⟩,⟨⟨(R u65 Z447 65),Z5422,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),Z3071,(R Z4310 u86 86)⟩,⟨⟨(R Z695 u30 30),(R Z5708 u36 36),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u106 Z2116 106),(R u127 Z3291 127),Z4748⟩,⟨⟨(R u18 Z1083 18),Z7032,(R u18 Z1083 18),(R u18 Z1083 18)⟩,Z2384,Z3595,Z4968⟩⟩,⟨⟨⟨Z249,Z5159,Z249,Z249⟩,Z1491,Z2859,(R Z3986 u86 86)⟩,⟨⟨Z502,Z5502,Z502,Z502⟩,Z1919,(R u127 Z3163 127),Z4418⟩,⟨⟨(R u15 Z731 15),(R Z5758 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u106 Z2187 106),Z3357,Z4821⟩,⟨⟨(R u88 Z1216 88),(R (R Z7443 u30 30) u94 94),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2536 113),Z3661,(R Z5002 u36 36)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R Z5331 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2958 113),Z4066⟩,⟨⟨(R u79 Z556 79),(R Z5542 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1948 u40 40),Z3215,Z4520⟩,⟨⟨(R u15 Z764 15),Z5791,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 Z2252 44),Z3462,Z4906⟩,⟨⟨Z1283,(R (R Z7696 u30 30) u94 94),Z1283,Z1283⟩,(R u49 Z2719 49),Z3756,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5092 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1371 92),Z7764,(R u92 Z1371 92),(R u92 Z1371 92)⟩,Z2781,Z3823⟩,⟨⟨(R u88 Z382 88),(R Z5387 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1799,(R u63 Z3031 63),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z648 79),Z5579,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2024 u104 104) u111 111),(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4733⟩,⟨⟨Z1038,(R (R Z6990 u30 30) u94 94),Z1038,Z1038⟩,Z2356,Z3538,(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5139,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u92 (R u84 Z1438 84) 92),(R u63 Z2815 63),Z3878⟩,⟨⟨Z455,Z5463,Z455,Z455⟩,Z1871,(R u92 Z3110 92),Z4326⟩,⟨⟨Z708,(R Z5716 u36 36),Z708,Z708⟩,(R u106 Z2169 106),(R u127 Z3297 127),Z4754⟩,⟨⟨Z1129,(R (R Z7124 u30 30) u94 94),Z1129,Z1129⟩,Z2394,Z3615,Z4973⟩⟩,⟨⟨⟨Z263,Z5164,Z263,Z263⟩,(R (R Z1496 u94 94) u95 95),(R u88 Z2900 88),Z4002⟩,⟨⟨(R u15 Z513 15),Z5519,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1924,Z3177,Z4450⟩,⟨⟨(R u79 Z742 79),(R Z5766 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2192 44),Z3392,(R Z4849 u36 36)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z7578 u30 30) u94 94),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R u113 Z2572 113),Z3680,(R Z5012 u36 36)⟩⟩,⟨⟨⟨Z300,(R Z5337 u86 86),Z300,Z300⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2986 u42 42) u50 50),Z4086⟩,⟨⟨(R u4 Z567 4),(R Z5548 u36 36),(R u4 Z567 4),(R u4 Z567 4)⟩,Z1958,(R Z3225 u94 94),Z4550⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5805,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2304,Z3488,(R Z4911 u36 36)⟩,⟨⟨Z1288,(R (R Z7708 u30 30) u94 94),Z1288,Z1288⟩,(R u113 Z2733 113),Z3761,Z5050⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5104,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1426 92),(R (R Z7828 u40 40) u104 104),(R u92 Z1426 92),(R u92 Z1426 92)⟩,Z2791,Z3830⟩,⟨⟨(R u1 Z414 1),(R Z5406 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1809,(R u127 Z3049 127),(R (R Z4276 u36 36) u86 86)⟩,⟨⟨(R u79 Z659 79),Z5586,(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2029 u111 111),(R u63 (R u48 Z3267 48) 63),Z4738⟩,⟨⟨Z1065,Z6997,Z1065,Z1065⟩,(R u48 Z2363 48),Z3563,Z4957⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5148 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1447,(R u127 Z2837 127),Z3884⟩,⟨⟨(R (R Z483 u2 2) u42 42),(R Z5472 u36 36),(R (R Z483 u2 2) u42 42),(R (R Z483 u2 2) u42 42)⟩,Z1897,(R u63 Z3128 63),Z4350⟩,⟨⟨(R Z718 u94 94),Z5723,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u106 Z2179 106),Z3324,(R Z4785 u86 86)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7156 u40 40) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2525 113),Z3619,Z4982⟩⟩,⟨⟨⟨Z275,Z5186,Z275,Z275⟩,(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),(R u49 Z2932 49),Z4030⟩,⟨⟨(R u15 Z531 15),(R Z5532 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1932,(R Z3199 u30 30),Z4478⟩,⟨⟨(R u79 Z748 79),(R Z5777 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2230,Z3417,(R Z4866 u36 36)⟩,⟨⟨Z1235,(R (R Z7586 u30 30) u94 94),Z1235,Z1235⟩,(R u113 Z2632 113),Z3688,(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5363 u36 36) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),Z2998,(R Z4126 u86 86)⟩,⟨⟨(R u92 Z594 92),Z5554,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1969,(R Z3229 u94 94),(R Z4568 u36 36)⟩,⟨⟨(R u79 Z789 79),Z5816,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2328,Z3495,Z4918⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u113 Z2744 113),Z3765,(R Z5073 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19764 ok19764)
