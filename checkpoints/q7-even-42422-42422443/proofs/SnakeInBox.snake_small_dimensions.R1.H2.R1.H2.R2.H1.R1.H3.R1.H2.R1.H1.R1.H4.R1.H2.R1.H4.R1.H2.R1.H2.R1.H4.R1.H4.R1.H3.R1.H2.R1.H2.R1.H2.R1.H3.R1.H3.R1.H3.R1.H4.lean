import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s32193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 972885283060613162) (lf 155653)) (node (lf 26940786663461) (lf 7822176171160722800656) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761551708356) (lf 8855419045659984740416) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712130791) (lf 127558315049064) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885787659) (lf 136352529055768) (lf 8560199086184591867974) (lf 2885787659)) (node (lf 62125695688721) (lf 864791188308672536) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103322218715) (lf 1062924286098661384) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 8560199052099731406856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 963865988708352046) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 105014500835364) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 945832895347048460) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 981897981551394894) (lf 221207) (lf 221207)) (node (lf 1613965) (lf 7084387489496965791790) (lf 1613965) (lf 1613965)) (node (lf 7584194661) (lf 12818743344) (lf 7584194661) (lf 7584194661)) (node (lf 3342667) (lf 1062942977795899428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 119857706909763) (lf 945863679390810160) (lf 1597587)) (node (lf 3959808043) (lf 7084387473004291375120) (lf 3959808043) (lf 3959808043)) (node (lf 135804116164759) (lf 9298167932724164952142) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693423836756607080) (lf 882780298318872584) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1946296333) (lf 963859940924637212) (lf 990902976481296458) (lf 1946296333)) (node (lf 1499191) (lf 1008922871206674456) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 76972189679628) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 76969035464716) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 9297942731852075089960) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14967046180) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 91262686642196) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 1008923975214694486) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 8265096203806836424750) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343)) (node (lf 3539287) (lf 990899676335603748) (lf 3539287) (lf 3539287)))) (node (node (node (lf 107761535877253) (lf 927831143100301328) (lf 115456506216496) (lf 107761535877253)) (node (lf 7315218445) (lf 8855401004873196158992) (lf 7315218445) (lf 7315218445)) (node (lf 136354476007636) (lf 8855446079352376918102) (lf 136354476007636) (lf 136354476007636)) (node (lf 16980599019) (lf 747672308155727880) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239495) (lf 878301994170105896) (lf 3154239495) (lf 3154239495)) (node (lf 16711688375) (lf 7084306414808068325404) (lf 16711688375) (lf 16711688375)) (node (lf 1585337444088922144) (lf 1044957718492545036) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018049) (lf 7231889365801174908940) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959644171) (lf 963872585778118714) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575865442498) (lf 7896071247040891846696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 1004413778718703654) (lf 8121032805) (lf 8121032805)) (node (lf 3359031) (lf 7785021460) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 1117015863829921888) (lf 12953329809) (lf 12953329809)) (node (lf 63228026183699) (lf 8855274924974350483510) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323209264) (lf 1044957722384859206) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539297) (lf 1062970465587003428) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1677795335) (lf 107213658325016) (lf 8560181070686570725444) (lf 1677795335)) (node (lf 131403384971407) (lf 1116978477548142616) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 1004379691844468744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553884) (lf 118756382998536) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035244966473436872716) (lf 1080956280485314600) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980123835) (lf 7600923335263932383260) (lf 16980123835) (lf 16980123835)) (node (lf 1876131) (lf 111063492804628) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 882782497342373900) (lf 3375377) (lf 3375377))) (node (node (lf 51129505521685) (lf 981890282822516800) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175256455500754599946) (lf 8855401018067335692328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117020816129425576) (lf 1062954526829281322) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506497) (lf 14496464916) (lf 3506497) (lf 3506497))) (node (node (lf 30239321546759) (lf 1080943082922508304) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132995625029) (lf 9150593969139103825978) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 127558315868264) (lf 16846315731) (lf 16846315731)) (node (lf 3277173) (lf 8707755006783841157158) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 8560181056392919564330) (lf 1138821)) (node (lf 57727649128487) (lf 9150341744470226436112) (lf 57727649128487) (lf 57727649128487)) (node (lf 65426781003847) (lf 9150666030031676768320) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 630578717038575624) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033385995) (lf 878294296783290396) (lf 1044953874094161990) (lf 5033385995)) (node (lf 4362477585) (lf 1008908577555300376) (lf 4362477585) (lf 4362477585)) (node (lf 121510733455517) (lf 105012755857420) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 1062968268442927112) (lf 2105567) (lf 2105567))) (node (node (lf 15944596496389) (lf 1008901984982138926) (lf 15944596496389) (lf 15944596496389)) (node (lf 1441222253865320496) (lf 9150593952646429409308) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 7852564549) (lf 4228251684) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 990868891620835340) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906611397) (lf 7822284274044454305838) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 122608700391474) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 108856349163556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 1062957271447273520) (lf 1409359877)) (node (lf 102816082649227) (lf 7822284257551779889168) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571222) (lf 8265105231896812109908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 1044909887320129544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 118761349611602) (lf 86321394720901)) (node (lf 65424633159703) (lf 1080981565829988376) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 122604942147596) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 945832893064970252) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 981891933365026870) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 7896026211044618059816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 127558314950692) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 93461709930516) (lf 3391789) (lf 3391789))) (node (node (lf 2214830097) (lf 1117010368419266646) (lf 2214830097) (lf 2214830097)) (node (lf 1974479) (lf 8043744282121173909550) (lf 1974479) (lf 1974479)) (node (lf 16040943791) (lf 990899682979577924) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 118760543928356) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 14496464944) (lf 4765048839)) (node (lf 7315169293) (lf 8855446040869469945872) (lf 7315169293) (lf 7315169293)) (node (lf 67626072694859) (lf 9298167939321234718810) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 8560036922513145774088) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 864783498371137576) (lf 9731956871) (lf 9731956871)) (node (lf 2039977) (lf 8264898035527627112476) (lf 2039977) (lf 2039977)) (node (lf 17248821465) (lf 105012756643852) (lf 17248821465) (lf 17248821465)) (node (lf 9482761497348356702400) (lf 8707628891700623392780) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 9150449844055423057960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 1044957720237375526) (lf 8121032745) (lf 8121032745)) (node (lf 3522871) (lf 990899676335603732) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 120410953392339) (lf 9150449851752004452406) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 990902975072010314) (lf 16175194345) (lf 16175194345)) (node (lf 3342691) (lf 129750157590564) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751668233) (lf 102265520603160) (lf 8117513256112264724548) (lf 2751668233)) (node (lf 1071961176664260750) (lf 837761893560287256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 74771018940424) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050861) (lf 74774575710216) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731956873) (lf 1135014319756378152) (lf 9731956873) (lf 9731956873)) (node (lf 1581213) (lf 8855301932278463594524) (lf 1581213) (lf 1581213)) (node (lf 1892515) (lf 122609640030228) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 972885281047347212) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875817996) (lf 1080969471201902627) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14698504331) (lf 9298140890235679752232) (lf 14698504331) (lf 14698504331)) (node (lf 7449976939) (lf 12818202672) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 91262686642212) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 8265069192104676802624) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 14497079412) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375481) (lf 8707908129171172032550) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 89619861889040) (lf 8707908131370195288106) (lf 1138823)) (node (lf 57727112224777) (lf 8043564121643404345360) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248573974) (lf 8265096221399022469198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 7305541231908302716936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 8707854103567829532742) (lf 11476770955)) (node (lf 62126769446953) (lf 981890277923356696) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305045) (lf 76972189581324) (lf 15101305045) (lf 15101305045)) (node (lf 2056415) (lf 76968230027276) (lf 2056415) (lf 2056415))) (node (node (lf 10182981044251920580612) (lf 1116988376039227438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581217) (lf 9298275991627431346204) (lf 1581217) (lf 1581217)) (node (lf 15638241477) (lf 12818202660) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 3221520404) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 963886881576763476) (lf 1564833) (lf 1564833)) (node (lf 1062970471896088716) (lf 8855301942174068244526) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 14497079346) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293523) (lf 120952453464100) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 990900775847247920) (lf 2483134469)) (node (lf 1053937981793255562) (lf 8855301925681393827856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136903762043093) (lf 9298140914424935563348) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315186392) (lf 74770146426888) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 702640716170477700) (lf 1080971123422527516) (lf 1044956074325377116) (lf 702640716170477700)) (node (lf 16577388711) (lf 1117015860944044056) (lf 16577388711) (lf 16577388711)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 76973598867468) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143619751945) (lf 1116999922186387510) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 7084387486198430908456) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 12818743332) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 107756703318036) (lf 3440943) (lf 3440943))) (node (node (lf 4362346521) (lf 1008926176385433690) (lf 4362346521) (lf 4362346521)) (node (lf 16174932113) (lf 8855446057362144362542) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 1062957277017636932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277149) (lf 990907372917112868) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 1062977062656868400) (lf 13355786375)) (node (lf 26941189349415) (lf 9298239956233342550032) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 9298240000213807661152) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 7305676339897124077576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 927848736896958504) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 6715398554930970476572) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 105014769303572) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 891789696731316236) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 14698111123) (lf 14698111123)) (node (lf 7046995977) (lf 8855364989270316662824) (lf 7046995977) (lf 7046995977)) (node (lf 136904835915945) (lf 122606687518758) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 990900775847247892) (lf 3473723) (lf 3473723))) (node (node (lf 1368227) (lf 702640708586242064) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 8855446061760190873654) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 122609103437898) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3375473) (lf 891803990382477350) (lf 3375473) (lf 3375473)))) (node (node (node (lf 756683911430455428) (lf 113262784528408) (lf 1062968272469459012) (lf 756683911430455428)) (node (lf 4362477615) (lf 1008898681950502936) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057749) (lf 882780300131205128) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 8560172030501967134728) (lf 1056891) (lf 1056891))) (node (node (lf 10805715081) (lf 878304193596047406) (lf 10805715081) (lf 10805715081)) (node (lf 138551351525532) (lf 8043708243428550230044) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990851) (lf 120959097602068) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 882782500563746828) (lf 3293461) (lf 3293461))) (node (node (lf 14832345243) (lf 1116998271643877440) (lf 14832345243) (lf 14832345243)) (node (lf 1941707) (lf 9150666016837537234984) (lf 1941707) (lf 1941707)) (node (lf 16040960235) (lf 122608700391472) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 1044926379994693668) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 8264843985735028801552) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 8043735284817523802176) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 1062972122370768988) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3539321) (lf 909820588183650346) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204363) (lf 102265520676922) (lf 14495924272) (lf 1204363)) (node (lf 128104447402121) (lf 9297942718657935556624) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804250415303) (lf 8265123242996786741326) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515496) (lf 8707493781512778776584) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624500363) (lf 878307490923020316) (lf 1062958371496099910) (lf 13624500363)) (node (lf 32439284424723) (lf 1135012667535654936) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101304989) (lf 860280996711710732) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 1044912086343385100) (lf 1958111) (lf 1958111))) (node (node (lf 1677910035) (lf 878304194132918326) (lf 1677910035) (lf 1677910035)) (node (lf 581699) (lf 7822203205952626606120) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 108864469516324) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 120952453365780) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 1117009268907638868) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 8265069182209072152622) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960495) (lf 129757338239026) (lf 7449960495) (lf 7449960495)) (node (lf 3408215) (lf 14495924260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 118760812396592) (lf 4630814725)) (node (lf 3288686605) (lf 8043735258429244735504) (lf 3288686605) (lf 3288686605)) (node (lf 123159866687700) (lf 9150666041026793046100) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255332411) (lf 990866690986508296) (lf 8255332411) (lf 8255332411))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 129756868542572) (lf 3154255887)) (node (lf 1581239) (lf 1135043453861691416) (lf 1581239) (lf 1581239)) (node (lf 1585337444088922204) (lf 122610043158540) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050849) (lf 8560036924712169029644) (lf 17249050849) (lf 17249050849))) (node (node (lf 1261025489527668744) (lf 878307492936286266) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6912860231) (lf 8855274917277769089064) (lf 6912860231) (lf 6912860231)) (node (lf 7584161895) (lf 122606686961702) (lf 7584161895) (lf 7584161895)) (node (lf 3244337) (lf 14495907860) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 6510092321) (lf 6510092321)) (node (lf 16175079569) (lf 9298239972726016966702) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 122608700784708) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440993) (lf 127557845188644) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 7453376426261984362564) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 954848888546885656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675210) (lf 12818571314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 882780298319101960) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 26939175837705) (lf 981891932425502760) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845856939) (lf 8264925057125391384604) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 107758515421204) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 990868890009862156) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 927848738507571264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 8855392010868080934952) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 891817740988891178) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 115456506216468) (lf 3375425) (lf 3375425))) (node (node (lf 10773348921001831055364) (lf 837748699420622864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929188018558074372242) (lf 8855301948771138011194) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 1062964968028889170) (lf 7986896979) (lf 7986896979)) (node (lf 3482023) (lf 1062940778772693030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92368641532038) (lf 119859854393368) (lf 990899677946413124) (lf 92368641532038)) (node (lf 26941189333009) (lf 864786790262095896) (lf 26941189333009) (lf 26941189333009)) (node (lf 12839492374438441861204) (lf 1004413776705437704) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 972886380290555912) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 927848737299611694) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 8855392004271011168284) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 129749620613140) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 8707754992490189996044) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 954876381639639118) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832722061) (lf 7822239238048180518958) (lf 14832722061) (lf 14832722061)) (node (lf 16846250155) (lf 127556167467056) (lf 16846250155) (lf 16846250155)) (node (lf 3490121) (lf 891806189405683748) (lf 3490121) (lf 3490121))) (node (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311307530437) (lf 9298113881832055013440) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 1062977062656868447) (lf 8121147479) (lf 8121147479)) (node (lf 3391869) (lf 1044928579018031146) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 8560172049193664806954) (lf 286739)) (node (lf 22542605918217) (lf 7895963147455695224848) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960574963908) (lf 8855446067257749012544) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130775) (lf 129755190820972) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033271307) (lf 138549404860440) (lf 972892981521170502) (lf 5033271307)) (node (lf 4362477609) (lf 954863182198259736) (lf 4362477609) (lf 4362477609)) (node (lf 123709890977949) (lf 1062972116733624328) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 8117513223126915891208) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 122606686879780) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1044953870201847820) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 1008919577168183374) (lf 221199) (lf 221199)) (node (lf 1941725) (lf 7822257252446690033710) (lf 1941725) (lf 1941725)) (node (lf 8389533805) (lf 7785406512) (lf 8389533805) (lf 8389533805)) (node (lf 3359055) (lf 93466273333284) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860483) (lf 118760409694256) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 8264979093723850162192) (lf 7181033515) (lf 7181033515)) (node (lf 135804116066455) (lf 9298239990318203011150) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 891787497707831304) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946263557) (lf 963877533110681628) (lf 1044946172009840714) (lf 1946263557)) (node (lf 30239992635415) (lf 1080980466318344216) (lf 30239992635415) (lf 30239992635415)) (node (lf 9298167940976811344028) (lf 122604942131212) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 76969169682444) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 954863187500105782) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 6863008542915004121128) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 120952655151140) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 882796790993436692) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714383) (lf 8855392014166615818286) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 1044942872669356068) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 927848735286345744) (lf 120960775323696) (lf 1006706695)) (node (lf 3288637453) (lf 8265123208911926280208) (lf 3288637453) (lf 3288637453)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7231871349203642138632) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723143) (lf 837761900606865448) (lf 5301723143) (lf 5301723143)) (node (lf 16711606441) (lf 7600815248872875294748) (lf 16711606441) (lf 16711606441)) (node (lf 15101305049) (lf 1062926485121654796) (lf 15101305049) (lf 15101305049)) (node (lf 17248952545) (lf 7305676342096147333132) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107127819) (lf 963877535123947578) (lf 6107127819) (lf 6107127819)) (node (lf 963883583311200390) (lf 8043645199630836695080) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 1004418176765280294) (lf 8121098345) (lf 8121098345)) (node (lf 3408183) (lf 891820483057057812) (lf 3408183) (lf 3408183))) (node (node (lf 15100813457) (lf 1117015865977405536) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020456222141603906) (lf 7822284278442500816950) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991536) (lf 1062958370959122502) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3162467) (lf 120954064437284) (lf 3162467) (lf 3162467)))) (node (node (node (lf 22541666230281) (lf 95668450738200) (lf 8707755023276515573828) (lf 22541666230281)) (node (lf 131403384938639) (lf 1134992876326060056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 122604673466376) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 990866690986606600) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10035244966473436872712) (lf 1080956277062393896) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1532061) (lf 7822284264148849655836) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 111057050353684) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 1062926485121548300) (lf 3408145) (lf 3408145))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 9298122875837170237480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465768) (lf 1062972119015325738) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522881) (lf 1044956066809085972) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 1116971880478343184) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327672045651) (lf 9150666026733141884986) (lf 64327672045651) (lf 64327672045651)) (node (lf 137455464243410) (lf 129756868477023) (lf 137455464243410) (lf 137455464243410)) (node (lf 3309941) (lf 945847188998209574) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 8707755008982864412714) (lf 1204357)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672326) (lf 9298239982621621616704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 783715955829489692) (lf 1062968272603676742) (lf 5033517067)) (node (lf 7583834161) (lf 1080966172666970136) (lf 7583834161) (lf 7583834161)) (node (lf 16980353243) (lf 76972189450252) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 8560280116893024223240) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441222253865320480) (lf 9298167905236374257692) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 12818186276) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 8707908114877520871436) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 14832672909) (lf 7896071250339426730030) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 108864469516338) (lf 16175177957) (lf 16175177957)) (node (lf 3539279) (lf 111055640854564) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483101701) (lf 878287698908119056) (lf 107759924707376) (lf 2483101701)) (node (lf 129205167055019) (lf 7896071233846752313360) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061472918) (lf 8855401042256591503444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018089) (lf 747672307484622856) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731940485) (lf 1008895937198424092) (lf 8560280157574954451026) (lf 9731940485)) (node (lf 11437512784544503578646) (lf 1008926169741606936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778327) (lf 882810539720867852) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 118756651335692) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 15369674949) (lf 8264961092519480180776) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 129755190755364) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 1062942977795899412) (lf 3457325) (lf 3457325))) (node (node (lf 4362346525) (lf 1135024762163740739) (lf 4362346525) (lf 4362346525)) (node (lf 1695889) (lf 8265105211006091182126) (lf 1695889) (lf 1695889)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 1044943972181000228) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 981874338628845584) (lf 1044956066809086000) (lf 9597689991)) (node (lf 1351139265060618252) (lf 9150593946049359642640) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 104576584825608357357961242) (lf 9298239996915272777818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 8707610875103090622472) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 864783491928686632) (lf 11745239183) (lf 11745239183)) (node (lf 16711688361) (lf 8855193845887406506012) (lf 16711688361) (lf 16711688361)) (node (lf 15101272225) (lf 122604942688268) (lf 15101272225) (lf 15101272225)) (node (lf 3162371) (lf 765688910251900940) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 12550643867) (lf 12550643867)) (node (lf 7047012421) (lf 9298023796645367906344) (lf 7047012421) (lf 7047012421)) (node (lf 108807751488355205487820840) (lf 1062954526560845862) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 1044942872669356052) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 133605092925651) (lf 9298023804341949300790) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177961) (lf 1044957722653294666) (lf 16175177961) (lf 16175177961)) (node (lf 3211625) (lf 765703199339659302) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79790579942186610048679940) (lf 107214866432024) (lf 945863681672626244) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 864783491727163416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605909) (lf 105012487651336) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 7748515291257270468616) (lf 17249050845) (lf 17249050845))) (node (node (lf 88520417976457) (lf 819750800632234030) (lf 88520417976457) (lf 88520417976457)) (node (lf 2072769) (lf 9150449837458353291292) (lf 2072769) (lf 2072769)) (node (lf 1990891) (lf 14497079316) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8117450174931155845132) (lf 3522833) (lf 3522833))) (node (node (lf 10478164980977407000588) (lf 1080969474624847936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634058124478159274122) (lf 8855446054063609479208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 14965686320) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 882796790993436708) (lf 3260741) (lf 3260741))) (node (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158293) (lf 8855365002464456196160) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 14967046260) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3424633) (lf 93461844197418) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 107212852977692) (lf 107756703334448) (lf 1204359)) (node (lf 57727649128457) (lf 8264925050528321617936) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311441748167) (lf 8855392031758801862734) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 972854494452875272) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 990900777458040902) (lf 11476787339)) (node (lf 62125695639569) (lf 1008911876090232856) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103322218709) (lf 122604942032908) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 76969035333644) (lf 2056383) (lf 2056383))) (node (node (lf 10182981046450943836164) (lf 1116999921649516590) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2105537) (lf 6715398561528040243240) (lf 2105537) (lf 2105537)) (node (lf 15906676933) (lf 14965686308) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 107756703219732) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 981901280086278228) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 9150449847353957941294) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 14967046194) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 127550328537124) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 878297594512916496) (lf 1044943972181000240) (lf 4630618117)) (node (lf 1053944578863022218) (lf 9150449830861283524624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930391) (lf 8855446078252865290324) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 882780298319003656) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 1116982328255512604) (lf 120960775520348) (lf 1171471)) (node (lf 16577388695) (lf 1135030259721961496) (lf 16577388695) (lf 16577388695)) (node (lf 1827031) (lf 909804096918732812) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 6272640659568023879692) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330320810210796666888) (lf 1135007172595253302) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 7822257249148155150376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 14966226980) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 108856349163540) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 1974497) (lf 9150593962542034059310) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 1062957271447494724) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 1062964968028782628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 127551134302256) (lf 11208351879)) (node (lf 61026049777679) (lf 9298275985030361579536) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407855819) (lf 9298276029010826690656) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8560054936911655288840) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 954870334661230632) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 6862972507520915324956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942183) (lf 12818186260) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 909804095509233676) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 180326886850628) (lf 9150512894450206359592) (lf 180326886850628) (lf 180326886850628)) (node (lf 136905372803301) (lf 105014769352746) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 1044943972181000212) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 756683904919994384) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 9298167919530025418806) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 990907373118521426) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 118758396264486) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79174032212100) (lf 116561319460888) (lf 118760410087492) (lf 79174032212100)) (node (lf 3288719377) (lf 1080956277062172696) (lf 3288719377) (lf 3288719377)) (node (lf 53332555767837) (lf 1004410478170505224) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 8707745983091911983112) (lf 1056887) (lf 1056887))) (node (node (lf 720655664502898824) (lf 864786796906020910) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1564735) (lf 8265069172313467502620) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 120952655151124) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 972886380558991372) (lf 3326229) (lf 3326229))) (node (node (lf 10805813389) (lf 1116999922857476160) (lf 10805813389) (lf 10805813389)) (node (lf 1663117) (lf 9298239969427482083368) (lf 1663117) (lf 1663117)) (node (lf 16846266603) (lf 108864469516336) (lf 16846266603) (lf 16846266603)) (node (lf 3375433) (lf 1062940778772611108) (lf 3375433) (lf 3375433))) (node (node (lf 127005875364007) (lf 8855139796094808195088) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 120954064437311) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 945849385739485226) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 107215269134371) (lf 127550328553520) (lf 1335435)) (node (lf 15637749897) (lf 7084369458605781860368) (lf 15637749897) (lf 15637749897)) (node (lf 119311441649815) (lf 9298140911126400680014) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693423836756623476) (lf 630578722407284744) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7453250302387237781643) (lf 927831143905607708) (lf 8117513259410799607882) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 954876376337989656) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218653) (lf 765688908842614796) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 1062926485121302540) (lf 1958079) (lf 1958079))) (node (node (lf 1677910023) (lf 864791194952532022) (lf 1677910023) (lf 1677910023)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 122608834625572) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 127550328438804) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 1135023667417153620) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 9298086850338686091310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927759) (lf 12818743346) (lf 7449927759) (lf 7449927759)) (node (lf 3424599) (lf 127550328553508) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 1062960569982206000) (lf 9463472261)) (node (lf 7315267627) (lf 8265096187314162008080) (lf 7315267627) (lf 7315267627)) (node (lf 1117015867454570708) (lf 9298239993616737894484) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255266875) (lf 1044909887320260616) (lf 8255266875) (lf 8255266875))) (node (node (lf 5301739535) (lf 783718705078321192) (lf 8707908158857985982556) (lf 5301739535)) (node (lf 1499305) (lf 6420223628153316507676) (lf 1499305) (lf 1499305)) (node (lf 1585320401457348640) (lf 990868890211549196) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050817) (lf 8707610877302113878028) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 5302181895) (lf 9150422822457658785832) (lf 5302181895) (lf 5302181895)) (node (lf 8121032807) (lf 122606686978086) (lf 8121032807) (lf 8121032807)) (node (lf 3162419) (lf 120952453464084) (lf 3162419) (lf 3162419))) (node (node (lf 10805813393) (lf 1135026965952036954) (lf 10805813393) (lf 10805813393)) (node (lf 131956429406352) (lf 9298276001523035996206) (lf 131956429406352) (lf 131956429406352)) (node (lf 111225898279995991999184944) (lf 1004418178912763974) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3473761) (lf 129756868476964) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 7748524331441874059332) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 981870486713761816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191345281055680184474) (lf 122608834625599) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 891787497708060680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82208726765350394861289480) (lf 1008898686447255592) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1126004372998013082) (lf 8855220867485170778140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 122608700391444) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1044912086343614476) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 9150539916047970631720) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 1004413778987139114) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 120960775323668) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 864770297587499024) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 8043735281518988918842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 1062972121699680338) (lf 8255332403) (lf 8255332403)) (node (lf 3506545) (lf 7748515307749944885286) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92368641532036) (lf 123158389325848) (lf 8707908145663846449220) (lf 92368641532036)) (node (lf 62125695688745) (lf 954858784151683096) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839366271999406669852) (lf 1004418174752014344) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 8117459179931387346952) (lf 1007711) (lf 1007711))) (node (node (lf 5570207763) (lf 954858789453594670) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 9298113862040845713436) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 129757338238996) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 891789699818504204) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 954876383787122766) (lf 270363) (lf 270363)) (node (lf 15906463885) (lf 8264961095818015064110) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 129755190755376) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 118758664650788) (lf 3162443) (lf 3162443))) (node (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510599237829) (lf 8855401031261475225664) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 1062977070374420584) (lf 8121147447) (lf 8121147447)) (node (lf 3416479) (lf 1062942977795948586) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 8707746001783609655338) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960776315076) (lf 9150593972437638709312) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712130743) (lf 129757338304620) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885804043) (lf 138551552344088) (lf 8117513257211776352326) (lf 2885804043)) (node (lf 3288670225) (lf 1080963973643681816) (lf 3288670225) (lf 3288670225)) (node (lf 14832853205) (lf 105012488208392) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 8560235080896750436360) (lf 2105591) (lf 2105591))) (node (node (lf 115459056910483) (lf 981880387217866798) (lf 115459056910483) (lf 115459056910483)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 105014769303588) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1062968268711362572) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 1810573) (lf 8264979110216524578862) (lf 1810573) (lf 1810573)) (node (lf 13429788193594314408036) (lf 14966226992) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440975) (lf 3355836452) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1089541) (lf 89619861536784) (lf 990899676335603760) (lf 1089541)) (node (lf 3959775243) (lf 8855274904083629555728) (lf 3959775243) (lf 3959775243)) (node (lf 9076798002144061571270) (lf 9298276019115222040654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130793) (lf 945830694041583624) (lf 16712130793) (lf 16712130793))) (node (node (lf 9887580933094851559428) (lf 981870486713819164) (lf 1062960570519355466) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 1117009263874179096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 105012756103180) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 882782497342259212) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 954870335600754742) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 7084369471799921393704) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 122610311200804) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 945847186716147732) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1080981569252753494) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 9150539919346505515054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 118760409915460) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 1062957271447273508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 954870333050617872) (lf 127557845188656) (lf 2617319431)) (node (lf 7315267621) (lf 8855419019271705673744) (lf 7315267621) (lf 7315267621)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 972868788104249352) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 878304193193394216) (lf 5301985295) (lf 5301985295)) (node (lf 1581225) (lf 7822176177757792567324) (lf 1581225) (lf 1581225)) (node (lf 123709890961569) (lf 1062926485121916940) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952513) (lf 972870987395973132) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 8265006128515753967656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 122610043371558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 945863679390810132) (lf 3424567) (lf 3424567))) (node (node (lf 15101075617) (lf 1135030262339436640) (lf 15101075617) (lf 15101075617)) (node (lf 102158438002440724053245970) (lf 8265006136212335362102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 122608835002438) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260771) (lf 1062977062656868388) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1677860873) (lf 107214061027352) (lf 8117477227315245695044) (lf 1677860873)) (node (lf 855780147877691534) (lf 783718697226534936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555817045) (lf 1004393985495842824) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599021) (lf 1044909887320358920) (lf 16980599021) (lf 16980599021))) (node (node (lf 10035244966473436856328) (lf 1080971124227833896) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 2072763) (lf 8043645193033766928412) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 122609103093780) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 7305793435686459179020) (lf 3440913) (lf 3440913))) (node (node (lf 10477894764999764770828) (lf 1008911880586788928) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 8265123222106065813544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621449384) (lf 105014769909802) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3547567) (lf 120954064437268) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1134986279256260624) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995624981) (lf 9298239979323086733370) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 129757339123820) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342709) (lf 1044953871946678310) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 945849388021465130) (lf 1335429)) (node (lf 26940786647049) (lf 7084333429808762830864) (lf 26940786647049) (lf 26940786647049)) (node (lf 12617996332616565440534) (lf 9298276011418640646208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 630578717843881992) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 118760544305222) (lf 9597722763)) (node (lf 7583703057) (lf 1116994970222805016) (lf 7583703057) (lf 7583703057)) (node (lf 14832853149) (lf 122604941901836) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 1080959579020197934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705503264) (lf 9150666010240467468316) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6778560549) (lf 6375735332) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 1062926485658894348) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 1135020368882270286) (lf 1319063) (lf 1319063)) (node (lf 15906414733) (lf 8043645202929371578414) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 122608834625586) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 115454224236580) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 756694357259911184) (lf 945864778902454320) (lf 4630585349)) (node (lf 837765199679471754) (lf 8043645186436697161744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 8265123246295321624660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018073) (lf 765686706262540296) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537279629) (lf 1008913529384468508) (lf 990907374527807570) (lf 10537279629)) (node (lf 11437512784544503480342) (lf 1135026961187029016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 882782499154460684) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 1044912086343516172) (lf 8658034753) (lf 8658034753))) (node (node (lf 963870385950048390) (lf 1008913531129298998) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295801989) (lf 8855256902879259574312) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 129749620613156) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 93466273333268) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 1135024766928781398) (lf 6509830173) (lf 6509830173)) (node (lf 16175079631) (lf 8855419035764380090414) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 1044942872669577284) (lf 16040911023) (lf 16040911023)) (node (lf 3178845) (lf 1062958370958917668) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10134560903) (lf 981891930814890000) (lf 1062970465587003440) (lf 10134560903)) (node (lf 1351139264657915916) (lf 9298167898639304491024) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 104576584825608357357895706) (lf 9298276025712291807322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 765686706665242632) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 878307491728326696) (lf 13892722831) (lf 13892722831)) (node (lf 136352328237224) (lf 9150341751067296202780) (lf 136352328237224) (lf 136352328237224)) (node (lf 9445746397716005191840) (lf 12818087956) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 76969169780748) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 14698127515) (lf 14698127515)) (node (lf 4765294601) (lf 7822347321140702724136) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803303) (lf 1062940778773078054) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 107759924707348) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 118211795902611) (lf 8855392018564662329398) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248952557) (lf 1062972121162809418) (lf 17248952557) (lf 17248952557)) (node (lf 3244397) (lf 91262820941862) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92918464454791) (lf 105564055535640) (lf 990910678431400004) (lf 92918464454791)) (node (lf 8781505959233624260750) (lf 927833887449874456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398294557) (lf 74773166424072) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 972885280778911752) (lf 16980484317) (lf 16980484317))) (node (node (lf 9731940489) (lf 878301994572759086) (lf 9731940489) (lf 9731940489)) (node (lf 16980123805) (lf 9298023790048298139676) (lf 16980123805) (lf 16980123805)) (node (lf 1925315) (lf 14496292884) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8560172032700990390284) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875768844) (lf 1080969471201927232) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663173) (lf 9150593959243499175976) (lf 1663173) (lf 1663173)) (node (lf 7315742763) (lf 107764957872176) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 118758396182564) (lf 3293509) (lf 3293509))) (node (node (lf 96218610196615) (lf 7822122127965194256400) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045637) (lf 9150512907644345892928) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1044957723861254236) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3449251) (lf 882798990016774186) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 89620667195420) (lf 108856349179952) (lf 1335431)) (node (lf 11342766217) (lf 8855220860888101011472) (lf 11342766217) (lf 11342766217)) (node (lf 135804250415315) (lf 9298113889528636407886) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 8117197971152999383048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 8707908146763358076998) (lf 11476885643)) (node (lf 62126769446929) (lf 1080969471201902616) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709890928797) (lf 860278797688422412) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 945832893064839180) (lf 2023663) (lf 2023663))) (node (node (lf 10182981046451145187332) (lf 1135002774548742190) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1597507) (lf 7084333443002902364200) (lf 1597507) (lf 1597507)) (node (lf 129757943210180) (lf 107764957872164) (lf 129757943210180) (lf 129757943210180)) (node (lf 3195173) (lf 115454224138260) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 1008922877850550356) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 9298023799943902789678) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 127556167467058) (lf 7584211023) (lf 7584211023)) (node (lf 3424597) (lf 129749620228132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 1062958370958917680) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930389) (lf 9150593983432754987092) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615707) (lf 891787497707962376) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973579) (lf 1116999920441557020) (lf 1062977069904658536) (lf 1140973579)) (node (lf 135801968320663) (lf 1117024657037197336) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 1004413776973873164) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 747674507178983436) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261025489527685140) (lf 1135014320695902262) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630279) (lf 8043618178033072422952) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 860280998456541222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 111055640854548) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 1843345) (lf 9298167915131978907694) (lf 1843345) (lf 1843345)) (node (lf 62129856913457) (lf 1062972120760156228) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375457) (lf 115456506216484) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 129750157590576) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 756690501989793816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410684874907) (lf 9298276037806919712880) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 8707628889501600137224) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7600842263877932630150) (lf 963862690173468712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 7084333436405832597532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942187) (lf 12818202644) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 945832893065068556) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 14698111115) (lf 14698111115)) (node (lf 180326886850568) (lf 9298086847040151207976) (lf 180326886850568) (lf 180326886850568)) (node (lf 132506789388457) (lf 105014769369130) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 118761349333012) (lf 3522875) (lf 3522875))) (node (node (lf 2751766533) (lf 783705503086870544) (lf 2751766533) (lf 2751766533)) (node (lf 8929206034056162730178) (lf 9150666024534118629430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 1004423677276291154) (lf 7852679251) (lf 7852679251)) (node (lf 3441009) (lf 990883183661023270) (lf 3441009) (lf 3441009)))) (node (node (node (lf 756683911430455428) (lf 117658683621400) (lf 8560280149878373056580) (lf 756683911430455428)) (node (lf 7583703087) (lf 1116985074618007576) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057693) (lf 1004411577682149384) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 7453376393276635529224) (lf 1056879) (lf 1056879))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 8043735265026314502172) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 122610311200788) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 8117459182130410602508) (lf 3375385) (lf 3375385))) (node (node (lf 14832378013) (lf 1135012670153392192) (lf 14832378013) (lf 14832378013)) (node (lf 15906463941) (lf 9298275998224501112872) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 122608834625584) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 93461709930532) (lf 3424585) (lf 3424585))) (node (node (lf 6715398561535624495238) (lf 9297861653864642740240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262509879316) (lf 8855392024062220468288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147507) (lf 120959097798748) (lf 8121147507) (lf 8121147507)) (node (lf 3219847) (lf 118758664699946) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 105564055560256) (lf 129749620244528) (lf 1597579)) (node (lf 127554691580040) (lf 8855256889685120040976) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804250415255) (lf 8855446074954330406990) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264583272) (lf 74769206771720) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155085) (lf 927848736091652124) (lf 118760812740682) (lf 1155085)) (node (lf 11289920813158002606098) (lf 1135020364117164056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353237) (lf 1004396184787566604) (lf 16980353237) (lf 16980353237)) (node (lf 9445859000902036996286) (lf 747674506507878412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691192343) (lf 878307492667850806) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 8855220874082240544808) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 122609103093796) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 129749620129812) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 981902377450422358) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 7896161322331974303790) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119)) (node (lf 3473751) (lf 891820483057057828) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 990907372917112880) (lf 13221568645)) (node (lf 2885984269) (lf 8855391997673941401616) (lf 2885984269) (lf 2885984269)) (node (lf 136354006221012) (lf 8265123247394833252438) (lf 136354006221012) (lf 136354006221012)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154239499) (lf 878297596123529256) (lf 1044956067614490716) (lf 3154239499)) (node (lf 2039991) (lf 6715371533333206204444) (lf 2039991) (lf 2039991)) (node (lf 12987084341976450695200) (lf 1004423672578670604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 765688905688498188) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 7600923341861002149928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 1004410480183771174) (lf 7047274537) (lf 7047274537)) (node (lf 3309875) (lf 127550328537108) (lf 3309875) (lf 3309875))) (node (node (lf 12953329821) (lf 1080987066810892384) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 7822257256844736544822) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 122610043633734) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3490145) (lf 14496464932) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7305658333200028598407) (lf 107212852920344) (lf 972886384317087812) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1008892084880637976) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 122609103093823) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 909801896485978120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035172900632860393480) (lf 1008913530189774888) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1581243) (lf 9297942725255005323292) (lf 1581243) (lf 1581243)) (node (lf 1990885) (lf 108864469516308) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1062926485121531916) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 963875884313002048) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081278475) (lf 9298113868637915480104) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063144) (lf 1044940128319766570) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440961) (lf 127557845188628) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 954842291477086224) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 8265096210403906191418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 122609640308818) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 8707745999584586399782) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 131952334995480) (lf 1062957271984472132) (lf 1138699)) (node (lf 35737416622097) (lf 1008901980485435416) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709890978005) (lf 122610043125768) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 8560181037701221892104) (lf 974959) (lf 974959))) (node (node (lf 3422773267) (lf 954858784151855150) (lf 3422773267) (lf 3422773267)) (node (lf 1581247) (lf 8043744272225569259548) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 12818743316) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8117513225325939146764) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 1810629) (lf 8855256906177794457646) (lf 1810629) (lf 1810629)) (node (lf 9224444023324234301610) (lf 129749620613168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260747) (lf 990885382684229668) (lf 3260747) (lf 3260747))) (node (node (lf 8486322024707295297670) (lf 7084306408210998558736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990910679573217476) (lf 9150548936441364922432) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 127551134302271) (lf 7986667575) (lf 7986667575)) (node (lf 3441021) (lf 93466273382442) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 882798993238163498) (lf 1106053)) (node (lf 26940786663433) (lf 8855193839290336739344) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 630578715964833800) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033287691) (lf 756694358065217564) (lf 8560235114981610897478) (lf 5033287691)) (node (lf 7583703081) (lf 954865381221548056) (lf 7583703081) (lf 7583703081)) (node (lf 139103053766869) (lf 122604674252808) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 1044953869933412360) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496403) (lf 981891932828155950) (lf 15944596496403) (lf 15944596496403)) (node (lf 1441187619047604256) (lf 8855446047466539712540) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315693605) (lf 122606955348004) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8560280119092047478796) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 1080977171206242382) (lf 778263) (lf 778263)) (node (lf 1941645) (lf 7600923345159537033262) (lf 1941645) (lf 1941645)) (node (lf 16175177963) (lf 107764957872178) (lf 16175177963) (lf 16175177963)) (node (lf 3457359) (lf 107756703318052) (lf 3457359) (lf 3457359)))) (node (node (node (lf 872488965) (lf 107212047581200) (lf 1044942872669356080) (lf 872488965)) (node (lf 7181131819) (lf 7600923328666862616592) (lf 7181131819) (lf 7181131819)) (node (lf 8191327264458147414166) (lf 8043744303011894837332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 990866690986377224) (lf 16712130777) (lf 16712130777))) (node (node (lf 9731940491) (lf 981874339434151964) (lf 1044953874899468370) (lf 9731940491)) (node (lf 65424633258007) (lf 1135023662652096536) (lf 65424633258007) (lf 65424633258007)) (node (lf 794719) (lf 76972189696012) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 891789696731217932) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 981884785264377910) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 7822239234749645635624) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 127556167467044) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 91267250044948) (lf 3375405) (lf 3375405))) (node (node (lf 2214830105) (lf 1080981571400237142) (lf 2214830105) (lf 2214830105)) (node (lf 1843407) (lf 9298113871936450363438) (lf 1843407) (lf 1843407)) (node (lf 16040943823) (lf 990899676335603775) (lf 16040943823) (lf 16040943823)) (node (lf 3440987) (lf 107759924707364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617368583) (lf 963859940119330832) (lf 129756868476976) (lf 2617368583)) (node (lf 7315267597) (lf 9298140877041540218896) (lf 7315267597) (lf 7315267597)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 8117315064743311228936) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 864783491727163427) (lf 9731956875) (lf 9731956875)) (node (lf 2040001) (lf 7895963154052764991516) (lf 2040001) (lf 2040001)) (node (lf 15101304993) (lf 1062972117002059788) (lf 15101304993) (lf 15101304993)) (node (lf 17248821441) (lf 8560054939110678544396) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575395639430) (lf 8855301938875533361192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 1004423674323501094) (lf 7584161833) (lf 7584161833)) (node (lf 3506487) (lf 118760409694228) (lf 3506487) (lf 3506487))) (node (node (lf 1008911880453062800) (lf 1135030264486920288) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020455122562727954) (lf 8855301946572114755638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 118760812568650) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 127551134302244) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751602697) (lf 107214597963800) (lf 972892981386952772) (lf 2751602697)) (node (lf 1071961176664260774) (lf 819747494782369816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 860280996443275272) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599005) (lf 1062924286098276360) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956877) (lf 1134999476013858856) (lf 9731956877) (lf 9731956877)) (node (lf 16980074653) (lf 8265006121918684200988) (lf 16980074653) (lf 16980074653)) (node (lf 1892547) (lf 115461539381268) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7748515293456293724172) (lf 3457297) (lf 3457297))) (node (node (lf 10478164982626875818004) (lf 1008913531800387648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14698537163) (lf 8855419032465845207080) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 122606955954218) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 765703198936973348) (lf 3178821) (lf 3178821))) (node (node (lf 56628540137479) (lf 6198808649475800924176) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158341) (lf 7822347334334842257472) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867109) (lf 14496464959) (lf 68727597867109) (lf 68727597867109)) (node (lf 3252619) (lf 8707854085975643488294) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1062968270724628522) (lf 1597573)) (node (lf 57727649128485) (lf 7822203192758487072784) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248672278) (lf 8043735292514105196622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 8560280150977884684358) (lf 10403029131)) (node (lf 35737416572945) (lf 954868679756480536) (lf 35737416572945) (lf 35737416572945)) (node (lf 139103053766813) (lf 105012755988492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1044909888126124040) (lf 2056431) (lf 2056431))) (node (node (lf 10182981046451145187346) (lf 1080971124630487086) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11806492703664705503264) (lf 9298239962830412316700) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906709733) (lf 14965669924) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 93461307228180) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 963886879429279828) (lf 1319055) (lf 1319055)) (node (lf 15906611341) (lf 8265006131814288850990) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 115461539381298) (lf 16980484325) (lf 16980484325)) (node (lf 3277139) (lf 14495907876) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 878294295977984016) (lf 118760543928368) (lf 1409392645)) (node (lf 1053944579064422562) (lf 8265006115321614434320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123709622509781) (lf 8855419056655101018196) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712016089) (lf 74770012209160) (lf 16712016089) (lf 16712016089))) (node (node (lf 10537246853) (lf 1080953531236483100) (lf 1044950570056351826) (lf 10537246853)) (node (lf 12282290327) (lf 1080987063388209176) (lf 12282290327) (lf 12282290327)) (node (lf 1843423) (lf 1004410478438940684) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 1062926485121433612) (lf 8657969249) (lf 8657969249))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543813) (lf 9297978760649094119464) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 129757338239012) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 3355836436) (lf 3408175) (lf 3408175))) (node (node (lf 2214797329) (lf 1008926174237950042) (lf 2214797329) (lf 2214797329)) (node (lf 15101190289) (lf 9298140893534214635566) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 1044957722250641476) (lf 16040714415) (lf 16040714415)) (node (lf 3244381) (lf 118761349333028) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 120954064437296) (lf 11208302727)) (node (lf 1433647) (lf 9150666003643397701648) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 9150666047623862812768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 7231889363602151653384) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 927833893154439208) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 6375637012) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 882782497342357516) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 12550627475) (lf 12550627475)) (node (lf 7047012361) (lf 8265069178910537269288) (lf 7047012361) (lf 7047012361)) (node (lf 132506789404841) (lf 1062972118746890278) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440955) (lf 945864778902454292) (lf 3440955) (lf 3440955))) (node (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 8855401025763917086774) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952553) (lf 111063493148746) (lf 17248952553) (lf 17248952553)) (node (lf 3285391) (lf 882796790993518630) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454789) (lf 107215269134360) (lf 1044953873959944260) (lf 92918464454789)) (node (lf 3288719401) (lf 954855485616750616) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605853) (lf 105012487667720) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 8117450172732132589576) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 10805715085) (lf 10805715085)) (node (lf 2072733) (lf 7822347314543632957468) (lf 2072733) (lf 2072733)) (node (lf 1925283) (lf 14967046164) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 8707745985290935238668) (lf 3277077) (lf 3277077))) (node (node (lf 10537361549) (lf 1080971125838446656) (lf 10537361549) (lf 10537361549)) (node (lf 1810635) (lf 9298167911833444024360) (lf 1810635) (lf 1810635)) (node (lf 7181262891) (lf 107758515421232) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 990883183660941348) (lf 3342661) (lf 3342661))) (node (node (lf 127005338443943) (lf 8043483056850111528976) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995510293) (lf 9298086860234290741312) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1062970465587028060) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3506553) (lf 891806189405732906) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 107214597963811) (lf 115454224252976) (lf 1597575)) (node (lf 15637749927) (lf 9150368766067990708240) (lf 15637749927) (lf 15637749927)) (node (lf 119311441748119) (lf 8265105228598277226574) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122665) (lf 8559919828922833928200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 864780749122306076) (lf 1044943972986585158) (lf 13624369291)) (node (lf 91882494649641645491159056) (lf 1116998268757737496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16980386013) (lf 1004393985764278284) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 990868890009632780) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 7600842277067709333544) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 14495809556) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 1080980471888609364) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 7822347324439237607470) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 127558314950706) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 7785021476) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 108859436351536) (lf 4630683653)) (node (lf 3288686629) (lf 8855364976076177129488) (lf 3288686629) (lf 3288686629)) (node (lf 1117015867454570708) (lf 9298167936022699835476) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8389615675) (lf 118756382900232) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 1134996726765027356) (lf 127557845287016) (lf 1140973575)) (node (lf 1107989974220062870) (lf 1135039055815114776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 1004418175020449804) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 7231871351402665394188) (lf 17249050865) (lf 17249050865))) (node (node (lf 1261025489527685128) (lf 864793393975787578) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5839118407) (lf 8264979106917989695528) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 105014500917286) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 115454224236564) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 6509830161) (lf 6509830161)) (node (lf 1974417) (lf 9150666020136072118318) (lf 1974417) (lf 1974417)) (node (lf 62129722695729) (lf 107764958265412) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408225) (lf 120960775323684) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 129756868476978) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 864776894657298456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003407855771) (lf 122606687084582) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 74770146525192) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1187857) (lf 963877533915988008) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 7600842270470639566876) (lf 12550758555) (lf 12550758555)) (node (lf 106994141370981130044981282) (lf 107764957872148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 118756651433996) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 14698373275) (lf 14698373275)) (node (lf 180326886834184) (lf 8265096200508301541416) (lf 180326886834184) (lf 180326886834184)) (node (lf 136904835899561) (lf 882810541734133802) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 990907372917112852) (lf 3350935) (lf 3350935))) (node (node (lf 6778331173) (lf 819734300642705424) (lf 6778331173) (lf 6778331173)) (node (lf 8043744303020015894674) (lf 9298239977124063477814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 1044957723190165586) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 1044926379994775590) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92368171745412) (lf 117660831105048) (lf 8707854102468317904964) (lf 92368171745412)) (node (lf 35737416622121) (lf 1134999473395925016) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718556701) (lf 909801897895477256) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 7748524298456525225992) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 927837191689322542) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 8265096193911231774748) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 127558314950676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 8560181039900245147660) (lf 3408153) (lf 3408153))) (node (node (lf 14832345229) (lf 1135014321366990912) (lf 14832345229) (lf 14832345229)) (node (lf 13624713357) (lf 7084369475098456277038) (lf 13624713357) (lf 13624713357)) (node (lf 16040943787) (lf 122610311200816) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 882798990016725028) (lf 3457353) (lf 3457353))) (node (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510599237843) (lf 9150539929242110165056) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 122610311397468) (lf 8121147495) (lf 8121147495)) (node (lf 3375485) (lf 990885382684278826) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335443) (lf 116561319460899) (lf 891820483057057840) (lf 1335443)) (node (lf 1400875) (lf 9297978747454954586128) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 9150593980134220103758) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756623464) (lf 74770012078088) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1140957189) (lf 954870333855924252) (lf 8560280153176907939914) (lf 1140957189)) (node (lf 11289920815357025861650) (lf 981901273039798296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832803997) (lf 105012756086796) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 765688905285795852) (lf 2105473) (lf 2105473))) (node (node (lf 5838675991) (lf 927841589735833654) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 9150368779262130241576) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7784923156) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 8043735274921919152174) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 118760409694244) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 878307490117713936) (lf 1062964968028782640) (lf 13221601413)) (node (lf 7315218469) (lf 9298113855443775946768) (lf 7315218469) (lf 7315218469)) (node (lf 136354476007638) (lf 9298140915524447191126) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599027) (lf 74774575611912) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723147) (lf 819747502097350696) (lf 1062970466124005468) (lf 5301723147)) (node (lf 12953510057) (lf 6862945485923151052828) (lf 12953510057) (lf 12953510057)) (node (lf 12987084341976450695200) (lf 1044912086343999500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 765688905822715916) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107144219) (lf 954870335869190202) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 7822284270745919422504) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161893) (lf 1004411579695415334) (lf 7584161893) (lf 7584161893)) (node (lf 3326259) (lf 129749620228116) (lf 3326259) (lf 3326259))) (node (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 8264979114614571089974) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242032) (lf 990900776048754758) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3514795) (lf 1044956066809085988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 92369915805720) (lf 8117459212916736180292) (lf 1122313)) (node (lf 131403384971431) (lf 1080949679992307736) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 127558314950719) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 945830694041813000) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035244958226898321416) (lf 1080956277062172707) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953542813) (lf 8855256896282189807644) (lf 12953542813) (lf 12953542813)) (node (lf 1876163) (lf 122608834625556) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 76973598965772) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069845) (lf 963877535526600768) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175328519692063694914) (lf 8265105207707556298792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 1044957720505810986) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473729) (lf 129756868476948) (lf 3473729) (lf 3473729))) (node (node (lf 56628003282983) (lf 1008885487810838544) (lf 56628003282983) (lf 56628003282983)) (node (lf 1744981) (lf 8855446063959214129210) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 120960775348316) (lf 16577880275) (lf 16577880275)) (node (lf 3178869) (lf 882796794214907942) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1006739467) (lf 131954482479128) (lf 8117477228414757322822) (lf 1006739467)) (node (lf 62126769446959) (lf 1080959575597105176) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101305051) (lf 1044957718224109576) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 8707754990291166740488) (lf 909407) (lf 909407))) (node (node (lf 5570453523) (lf 954870335063883822) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 8265123215508996046876) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 14966226964) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8707809035685718540300) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 981897979403911246) (lf 270351) (lf 270351)) (node (lf 1941701) (lf 9297978763947629002798) (lf 1941701) (lf 1941701)) (node (lf 1941613) (lf 129757338239024) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 1044928579017981988) (lf 3293515) (lf 3293515))) (node (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 120960776315090) (lf 8265123235300205346880) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712130803) (lf 127556167565416) (lf 16712130803) (lf 16712130803)) (node (lf 3506557) (lf 7305793452179133595690) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p32193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a3a5c8050e951d0640287408f9f1f3c3f047b18f9e1ec23d7c7e70f5d1ce63f387388f871fcc3e146cb8fe61b2a3c6c7f30f191a064058680900f203c3404803900e1a023e4c80d0d011f1e40486808f8b200c34044d78f8a135a3e1c7c309ad1c463e484d68e1f1f1c26b41898e1e0622386c70d03111c2e38881888e131c2c0c446db8e120622002c6db00091b5e36b80048da71b4c00246cf8d9e0012365c6cb00090b4e17b82d285ab0bdc16a444f8952113a225c4a90895102e255840a881f12ac207440d89561032208c4ab08210e6e256839a86c30c6c1b0436386360d8a1afc31b06bd0f1e18e83c6a343129c25e44b9894e12e225dc4a70975467e0dc8fda86670c7c19950ed896243b28b4c1d122d145262889148a31f06dc25f430f8d660c3a882c3172209449e0df9126a2270144889512d896244b2878c30321e1099e181826684db0c0c13643a5896a0e92116c1d3045908c60e98230845f074c1174459896211621b5c32306d50ade18082b685b70bfc16d41fb83a207ea0fbc1d103ed07f60e881fc8467074c11943dd864a0f721ebc32507ad07d60e881f4868f0c841a3442d896610b2215c4b3085510a62598428846b074c11a434986420d221a2c32106890d06190834086870c841a143db864a0f6a212c4b30849109e2598426899b12bc26644618962118222ec4b108b9116e258845a88bf12c422f516f8642463a1eac32507a9458e0e9916289eb13d48b750e783a2439a380c4a7097a1edc3fd870105ee04f4880816901660274079519d826a466e3dc86f98fda1be28ccc2211ee909a60fa81fb0a5a09a23cfc7bf0f3d1d163f68744a32f3c9c2f651958b4a1742793c76d0fc53c8e7918f26a3271bc43f151918d3a098c0d1518f80b614cc1a4506781a2033c0114fdb894e1acc25e4f55850a0a1c5184f259e4a0fac1f38f469e4b3d541f990669e473c8c79283f31fb53c8e1f583e71e4546362399172a3170c0c06590f0a3131aac2559181077e1e8c3d288050ff61ed43cc84bd02fa103a8c3c6ab08e645ec8c2c1ad23071f040b387078eca1c1a8b9c1b922e546060a2863d077e112a260c4a709810cce01e8332a2ff14a42b04f5da0de3d741f790b08b4316842cf84f6a2fb1ee43f5c7ed0fd545ee25381ad08e612f28bcc5290ab942b67b2907907d242b27f1c6850d1a19ba7efc325063e1002793cf271fc60fa47ef517799fe37741f48db8a2eb40ac7a083e9208145ce25386b3097a44ac186517195622db40318a4aa2df139c00b81faa2db003c00b8070a2d7459c8b4c04f03f50f5625884b307a9459e298852d0d390a760e7829c87b30c941ec51658642149c1a2478f83a214a40fb472d8f1e1cb212cc0b904b1458e2bd8099046509ae181826aa2c3099c8afc5ad0b5213da844d08920de0d3c82e508986a20d34844515d8426081c75c515b8066456628283288edb1ecc3b646f18f661bc28abc31702c6441489191558ede1bce3ab86f2a2a7138c2728650a1ab14cc86a51518b2e0bec14080b904ad1f4e3fc87fb0fa5453e352830ea29b165c2c185bea2971a9c18544bf894e1abc25f51498a1e3e928a3d1350d6a1a72315c6250c561a7239dc7f30e7545168a2850b0a0e41f28a2cfa50a063e9a7b5c20d040e3daa8a1cf8704063f3a155c2f905550c3e17a830ea2830c8402a80d3069144fe25981270046051c0d1513d900a1cb2790cf1104063c8289dc7b722731fec38051378f1e1e0a89ac6410c7e13da0fcc1d103f143560e890d4a267060c0705131827e1132897c59704f61702896c647079e1172895c7610f7b1efc3de430f83720c3a894c2ff0c9a167c34e5127895e1254266512581960704079512387e603e408951218a0207623fac09509d2139c2718235029e008a36ec7150fea1b7288fc0ed00e944760e5871303b1446e35b866ea233072c10881d8a22f1e5c40286f4a22b19b4178511389be13641a251118cb60fc42f7510f85ae068a886c7690f9b1f9c3e6510b82e603ac05846d58daa1f842f7477b8ef61fcc3b3510980220024039510781da01ca882c509006e0fcc194510387d603ec0895101835a062425e8709100a1ed287fc7f90ff61b8a87ec11321f71c64377c7cf0ddd43e608f85f9026e43de30f90f58dfa1efc3f750f38aea13dc00e8232a1e3169413550ef85f204742fd82ad0c3e1d0440287e8a1db190c22e50eba1d609141218e18a1d738241238e3c80f70244058407980f6001c03c50e98c4618a434e50e78a52085c157805703f543961c39028a1c71cec3f987dea1c30c0c13450df896a16bc1d250dd80b2008a3e5c6810b82200c3c7c8050fa11dc63f9877a8d9b1b343b8477f8daa1e3a368c6d10f951c863fa872084cb0c0c13246d98db21dfa38fc7f30e3d436e18f8332a1b31eec373c7d90dcd049e09281290045048e09381230045435e05c827d01c5435602d81faa1a71d2c40287f6861b0bd418650d180da01bc01150cf8142036a866cec91d7a09247fd4ec9848a090c11b8ec8a1973a847ca82411ee943267dd8f8f048e3aaa863cfc91f2e091c7584e7986960d4473c50c5a18a25bc41f828111e94316862890f04fa2152862c27f052a20ca861c05300ae068a703d0c31c0e009c0158e909c0f430c70e80311c0d430e014802f006a3822860c1b90615) (ReplayFast.packedGroup 6 0x1a1c34c868f0b4a313c17582b9050e314c86a90c10b060e1c1c090e5183f399c1a69034871f0ba41c74ab1835e455a1c7cb0915620e3c95f4ab1a366307c05d8b6d050a4af4870438f96da07540eb80d716120a1404680b1253600fc55891711c3e393472c810b047e0ca4733876705ba0bac1c7837b0ee22f846298e631cba0894113846f06c54afe06b8b0916da0a148d992bf21c2023494d91711c5d4afe60f80bb257b164c2d28c4f24d60bac62952bba32a085c2b052b980ca492a0a3c47122e502be24f80af028e008a95bc6af0b064ad631a84670cc147760dc875923b94ace11e8d0aa56308848f952ad85aa4ab418652af85aa4ab63a6875aa5570244954c57504611c9e2cb822104961c9c395913d0ebe095c0bf91e2a54f1d2c16a52a5850a028475052a38c7a499a934c13d0c7a11a416a8565a4d205a22b1c56309b21592899c1a90dd21c1489952a1817606a494fd123253b436407041f181a207c4135470d8e1a038294dc03b01614a66253811f23121302937c5af24dd4a5e1329295833a0ada949c065026d4a462bc8232a51f060416a528d8c6a1982945c2810b7d4a2609b86fd0e8d4a1e132822902454a168b58072a5070e64940c7870f75051e0a38178a4ff11c40d9927aa4fb04ac215527ba342469c32f5279865a010293bc3dd080549d610f91b2a3571a948d55273a0ce09aa938c3250646116a937c0d304d5499e110915124ce0b52936c36902aa117a935c6a30352160c911c0a122ad1e1691187848f171c2c3c54801900205a2934c7050ea5499e3a6872ea3eb04f431b91f502d1499637c8708a4c704fc22552618a66016c1a351b381a646ca92fc5af0775482e905830ca4bb469c8d0525b8df21d7418652598a5e0d1a8f3c64323cd04e60d6810b027245ea92bc7a50f6d495618681690e0a1d82929c0bb01c149463cb87b5098105260a3814921a102a6054913ea49f1cb42df524d828e0524011524b823a04da386c6e70e1946c62a38067236149262608139a33604e2920c59701721ed43dd913d0dce1f5c8a8924101c1491e303869ca48b16741cc52438b3a095a920c2410b7d1b463688714a47f1d8491ec7bd098148ee0288072a47315e411a52378172165c8ab52358d4e0c3213ec0b904fa0382919c13d246318dc16a522f8aea08ba916c6a724570c3433092298fc21d6a3bbc7770f75489e11082d4a44b1f1c911c79b0821488603280e2a43f471c2df521d836e019490dc4c1233604da057c0af02f148660509210a3f31ac48fc521780be076c10e521584ca09ac2d48232a427019407290d90981484614680b9044203848a8920fa27a1b82906c30b2417471409b5209818a0e6a903c47523b148163278460a3b306b414680a1231e47643dd81830dce0382901c3370bfa48060908410a3a716548e951ff81760e6c1a785c0a3fb09f405c91e1861a478407051fb8b2e09fc8fcd1e523ef47242df51f58cc220063838800a3e7051431e82d4a3e3013c0fc5133a26605a28f7c52903f147b68f0830ca3d7053422f51e980ce038a8f3c36708bd47660d691d8a38318dc7aa859704421f4489e874b2382095a33ac1570c9e117a2e1c10b02cd16f62e186750b7947960d591e38d620c328f0c6e90ec1477e06590e0a3bb1acc18651db8b1e19ba8ecd18f23af44ec0b451d5819646d28e9c0bb073147463eb85c0a39f04f40b451cd8b2a0cdc1cd51cb8ce20c328e4c7630fb9471e8db84c0a38b1bf43b051c3866e0d528e0c18305a946fe8b58074a37b04fc31a83bf089546ee2ca85c0a37346848dbc7bd0fb546d62d290e0a36716bc87051b181c645342e047038dce1c0a8d7c7cf0da546b631a844a8fa71f4c33051aba34246a633091a78fc21eda8d2c20b1f25468e0568178a3231f143da51898db61ed28c0c063014203928b5c04b009a068a36bc6d70e1d4586287855ca2b306243e4515781c216fc8a6c6eb0fb9135e3e784d6a29718d43f651438176038a898cf870a123e5a891c6a508ea4682890c3e71e61447e08f90f2a2231694133510b8eaa1f02380c1ad0e0144061819190a1e7129c880426983a209a286bc5f92311433e1819160a18307448b54f6b9ed6450a25ec6ab09793d56351914c901f074c879480d8a064442405c1a9219d20261418f54900b12a48c0425985f609623fdc2f522951fe618b91588fe700dc8ab47ed895244c23f3c1cb22411f6601d910a8f7f00dc89147b38076447a12bc2fb04ad0d9618d83648f5306d486b42ad85f20ab20f4c1cd03d1095617d825484b70bec12d41d98396076214fc1cf053d1d9617a90c086170bd4185430985ea0c22183c2f5060d0ca618b8328878b0c741e2433d86320cf21e1c31d07851136254844c873312b41cc470b8eca1c2a3b1c7650ec51d563b287548e931d943a447378eca1cda37fc7650dfd1bae3b286ea83131efc0c447058f7e1c123c4c7bf0f111de63df87a88dd31efc37447578f7e1de237ec7bf0df900163ab80048e3b1d5c38e46df8eae1b7a39fc7570e7d1b5e3d986d68f231ecc3c847d78fb21f5a3c3c7d90f0d1dde3ec87768e671f64399472b8fb21caa3cac7ed0f291e6e3f6879a8eeb1fb43ba47e18ff61fe23d2c7fb0f491d363fd874c8e531fec39447c5900a1f1236dc8050db51e8e40287a28f2f20143cb4783900a)) (q (ReplayFast.packedGroup 6 0x1cae35f8701892213322b2c1b724a50e3e0db84c0849b0884919417d83820bf406582eb17a60b1c12690e104ca1cac34c868f0b4a074417482dd058a0ae41c3826909ea004400980570ac6068c1c0838506e604ec0ac851508b2457c1de83d3079e0e3c2b287010d561d0c55b8aa9154617a40be47438d56076c04e81b325aa1d24260913b25cd1c0655a8b0d18aa2f545f184750d4a04743804565871e0704065824d21c20b1413282fd057209a40088bd305d20ed416382dd00261a6402b81a302b21a3c1b9838508b213d40e882eb0b4a0e1c2b183810a2a457c1e9843f079e0ef40ed809d0d5e15943a18ab914c2160c0d6847515191d0e17581c1058e032c12690e10b4a09940ed82e9058a0ae45e982fd04d200442b18381070a0dcc34782dd00261a6402b81a302b211641de84f503a20e1c28a915f07a60f3c1da843f071e1594357813b0b5a02740d992d509821edc89c92e50b064baa2b2c6af0e8606cc3a484c10f721e6c52585651651292e08f85f9081d1d0e2b28a6f0a863d722b2c545050e41121c7c1c101960934870872b058a099417e82b904d200445e982e9076a0b1c16e80130d32015c0d181590d1e0dcc1c2845909ea074417585a5070e158c1c0851522be0f4c21f90d5071e15943a190891d1115965b58c51160e2abc62086a1034e01a42a490f887a31d143a7424d8382032c1758bd3058e292c2b283b5049a02ac05683d101224b8415c874383b6160c54543d181224b8412f81db058e027417e8c4f18a22c1c55782dd034e087c1198bdf0af248cc09e874f0ea61d1438292dd02d22f4423781f1188a12c4969424d87a215941638a4b058a0ed45b58bd3058e292c2b283d10196024497081db058a313c55782b917a24b743a1872905ba024410f809d04662a24125820f04990f461da856517a60b1c53483d09513138c26d857525c529a60658bd301224b841628b230d460ae486a8565058e292c12f81db043e0ba416e856322c608cc1d284e30aea45a45448adf0c6e0bdc3518ac916562d3c91985fb14d12cee3a6880296470ae42b282c71496032c5e9809125c2076c1758a8a95bf15149534a8b876a314c3548bbe94d31d342568ade8acb0b1c5258bd3058a02741758565167606b45458a7714e61a9423a858323ea0b745344a8b81962f4c04892e1058a0ae4163856514960bac5458b230ac60b7486a80910466138c8b483810b062ae42a282871cca40ce819834d204d2c8e1638a4b0aca0bac55b8b3b043e0b745914a8b967606b4163856514962f4c04e82eb25be2ad455b86ab08ea47d416e8a8a951b2ae48fa8a8ca5c745a48bc92a6a5bf0ae41638a4b01962f4c04892e1058a0b7411984e309b615d48b491790a8e4a9a59dc2c70aca292c0658bd301224b8416282eb16760ba416e8a6114c6297c11985450b06136c2ba828722f24142953d0511d1a08347e24b3b858e15945e982c5015a2952591c1ad2246160c3da92a715152b7e2ca88028acb292c56f92df0366032c5e9809125c20b1410f809d16764b8c16e823309c6136c2ba917916464ba42b252eb961a2b34974c2871f2a414415c821122d2399a918d1390f6e468259dcbd3015a292c56f92df03662f4c10f809d05ba160c2b2cb0d17c611d4919813d0ac92c8e3528b3b159a2dc423a858323e92b7e3098a4b25c64b7c35281b301962f4c04892e104be076c162821f05fa0ae43a482dd04660c4c27184db0af22b7c8b4917909821ee43da87eb0e962c8c2a2861f0be61a740348c7e96472c8c55e813d2461292e5e9809114951d260d9874897831ee43dd87eb0fae4ba430f4adf8d4a2b7c5e084752466442c8d052e98cfa16e2973cadf25cb11d40b45231a4622c8a971c0ad17a54b7e97192de8e93130496e87490f814b8e5e9809105d61abc35582c71496315296fc0cb17a6024497081db05724b7a970c2dd24294b56076856325a94b7e1628bd301220bac06582dd242a08cc27184db22d20edc2af82c725ab4b7c5ba8c55050e151c96a52df836613043dc874525ba2cbc5eb82870a924b560348e64a5a708cc27681d300464afc969526988de11b461b51d7835a04fc23491d7234145c60d6926897a70b148b84bbf98a22acc96a8bd295132f7c54492d5177d4b7608e85fb05594b6e96d8249048e3e4a96dcedb048a3ab296ccfc520a2090c78552d78a862daa953c13d0c6e4a9a96ac54321dd498e31a926282fb17e496187ef0f7a1e7c260817d081d4b4e8b181d308c202540a8823309da008a968c54316e94b3e21f90c9a1924b3c12482451dad4b3e82382431e094b362c18662a59704ac21652c988ce298a963c63523554b160d98136a58717e430d52c1823a30d295fc1030202068a95ec03d00ed4aee20b8402a2e3032c892872b05ba0ae48b8826b2437013c8b484e30466002403b51718196097c90a90e58012004403b4c358d562f860d9921a8e57438413285ad058a0ae48b443d187a20b141c743d1813a0bac62982dd17c218dc1748b09027a032c4e089c3043e02448b1823305aa292c90a872b0af21d2c62782870fee160c3518b6d0cc207b4231846f08ee02ac6238c3500460f4422c4a4b81961b1487882dd0466138c26d857525751cae10f8be1027a18dc16a87510e56092c2c183b7189d0e3e5b682fd071e292c06590e104ca) (ReplayFast.packedGroup 6 0x32ac6604cd1996245bc64b4cc980a20d0a655c4b3096a0d2c65883510686014463046638d4a198a24dc6b909361d0a652cafb15eb119c57a4c898d4e18d491545db8bb618dc14f4c85894e11c42f484bd22fa186a52dca5b25922972637c4cb01e20eea635c2cf0465319e02481e898b313541e347918f221cf25dec64308b123f617282328f1f08c427181f8844f089c14f473984263e5a391c4410e2a1af434e4721829a118238ac4410c0610e2367c34f2115134639086ce88a31bcc08842f38c1e4b2a128c7390e4508963908714810f1c6c3b680390a1a0ca2042c085010e0f7c1128ca5191233242eb80f90afa4bdc1284225810a08942868039010e0f7c2be82f308a21344202878f1a2236546b68c6f040635ca3c7d2e90f1e4c446b2478f81f24ba42be85d704a2080410282031af235b463344d185fe0bf49774451a5d24c2c66842f385e64ba469b8d6085e74ba46354225810e0f7c0428d8719ae03e42be8db70bae0bcc1284087810e089466b44438a16175c0ec829d044f1cec3894225810a08946558db725d2355c1f88da902ee0fc46d482ff05fa0bc4336823f1b61089665584d11b0e32ac22192e91aae03e417f830317060a6c6db850b060623f417f8b83006a15f41288227044a1142268d2e91aae1e3c2be4251806a142c12881d888874ba46ab857d06020c0c3c78b78810f02140438c890886143401c857d191e4bdc0ec4451839a07840f186d688870fcc6644087810e110c66a83f31b35110e043844307de3552221c087177a316422183f31bea0fcc07c8bbd0a1a00e418b857d039a11440ec87131bfe37a46b68c85008a1b2c04583791b9d11462be82011b01110e2be8cf119fa110c1008cd2888733ac1f38ce70a1a00e42be81d91ad21c4c26885170a421dc466e841306820d1c1c9801307ae110c2288ce101160d9262cc57d040a147c62c8d5519e233f46b4c50d00720c5c2be81cd0bae076438987c30ade0de46704d5587da33f262cc3ef07e631640bb8df49a6b06ac92a4c5985fa0bfc1788df50cda08fc7014bbda5d233441f98d64810f4ba40438cd125d2355407c850d007215f46b285d704a207641008d5284a30bfc17e871b0e321bc43e781131a6a17ba043cbbd0afa34446ca931318de080c66a8d9b18b2143401c8303069a36446c58d6904a22c641648087087a104c6c753139ad215f4181820104a2086c58c4d1186a20d2c6378d111b152ef69858bbd262308dc6c04bbd81f2143401c83170afa073417f83030bae323c0ec8bbd03c2078c0ee8b83044a089c36b530b846e334a5dec2ff06020c0c5de822116f134de11b8d7a8bbb03fc2ee83c69a634be43e44d158ec61fc2688c03b1a6d333614f873f0e21021668a8d1126160bfc17e8ccd1a6203e401b85d726221f8c378811302b6021417853118a1200dc17f82fd0bde194c178815b25db044c377876b0651021669885d70a1200dc32985ef25da1f8a023c1cd010a011c002530b999a0fcc6985309a5da1cf2983c5ed2326044a97bc201193d441e01c8d72810f021c0ec4d6d84360c0417e862f05991136287930685e708046b640878baa0fac07d831d0afa073417987130e361c643c686f10f9e0f141e39103022217b42f785f9023e18d4237813f034e1a8430f90f90fde01143bc81890d96021c2264d73991e07626aec0ed00f135662e985ec992b0fa41944c8fa5da1c6a3c7c2511ad90d8e041844506c515f62be878e98d7091411f8d528afb0c9c6478c951ab215f46354d59992a4bcc6478243047a354a3c7cc8f0f1e325497b92f32616357411b834b1ab135763c78c9525ee32661a58d7298d732549798c8f193208fc635457d871a0ddc2be8c6a9a4f00ec883478f8f1e32546bc8c8f046e4bcc6ae4c8f991e349c984530f84e60a245c84c8fa61e323c695931104823412988d2f319294c3e693837f1a29349e3c78c9525ee349c1a58d188f1f32541808303042e1e3a984c3811a2931ae64a92f318d635b46bd8d53071a08f464f4c6b992a4bcc1218237261232641c68d6098cf31ac11b8c66a61b0dfc1c090c8a617325468a8d6d261308dc9798d56a60f172c2ad52f385fe0c0418186d1845e4bcc1164693a1ea04d22a5c6d10a9515f634982ff0d360c04181930709c615f40fe801104594c1e17f8303048a08fc1178d52a60b1dbc38e87e6a2af0a348ab53038f3e1f22980c02b0fcd4bfe6a5880ca5fb1f7c40652fb81f617541e252f9895a03140c452f786020c0c97ac53300b607f2979c4e3002207f2978c4c308714bbe336817705e14bb63b683289a6f01448834d3582b6194c1784d018c260b3264acd011a6a340497492e7192934d669a82371a6d4bae1c385d0a5d30bfc18192e2a5cf0bfc181922ea5bf4b7c0ec52e3812208b2970c5dd01fe0f1296fc5ed1a971f3c38c4c959a96092464a52d58bae17b2969c30106064a2e02781f4a507165c945527b85ee18dc3e252538e821d62922c6b1036a0a548f051f58ec6201a86ecf7706963de27aec1d303a2099a5f1c6bd0ab217425efc6370cc12f4e2fc8618977f03149224b298d0a1a542e84b23836e02ec94184c08dbb1b740ec4adf83464afc86e4ab982ae193c22e4aa98d4a49ea546c0c70192008a545c49515131afc3a14a698c1a0ada530c6a508ce46823a1c1bf0999))) (q (q (ReplayFast.packedGroup 6 0x13da680c28101724a748c74cf5835a1acc92a4cd18b061a8c2df4cc185164792652c1c50d8e133264bc091046531d6343868f0cdd31ce35a863098d704fc62f4805900a495c25d4c65835a059a62fc1ad02d1316e35592c2853b175c14e4c598d5606cc9288a4a987b1e341e24c198526038a452c03521fa076229ecca515ed0f5e35591d681eb146c1eb853701ea318c1c08c9681eb146c07a83d686c7111462c836281eb14f46a180f51a8a133c45283fb1aa2351c27e85d50702325c1b6837f1a82353c57ec56b000522966888d448a7b351428d8cf707af0d2c69e43d586960d3c63940f5914a00d429e83df0a3612cc2588afd1a7a36e41f58da307ae0f546c480f509ca0d3c6398d29054230642214afd8696146a452c53d1a2e0fcc699453d914a0f7c26e83d506fa14f2452c3df0666146c1ef834f1a2231f229ec53d1bee0fac6ea453d87e20f946ee451b8a3612cc25a8cf48a37317c28d8c75114a175462d8c650056084428084af09660f7c57e81d90e321f3c6ca451b914a12cc258851b0a7a31ac1ef83f307ae0f546c08c3c98d7316c632821126021c643e78afd0bae14046cd4c3d896612d461e4c5f9a222bf262dcd731a36316c0768cd1048635d262dc4af096a0eec6b98d1b0d321a2429b8d750ba20e1c1218cd098af091469c4af18e76073c3e1829f0ace31aa29dc0ed2535146e25984b51a75133e28e851f0a2e14dc29d8c5f1b3a34fc2698c65099e3232269c03d15e1133e28e851f114a2bf429d8c5f18ae146c28c84cf09a612cc25284b10052340488c87130e361c643c686f10f9e316c6608c7498b703ec1f583c502220f1c2f685ef023e185c31a92248a77147428f853d0a760fcc452453b8a3a147c452853d006e14ec6804c57896612d462d916f18ad14f629b8c8c8a77133c269853b0a7a4b7a6d7cd4b03b136a601a81109b1b1f342c24d3b9b1a45bc69d4c75896612d46a1916f1b75319625984b518ea45bc6324d9d896612d41a04d9784224c02668c4b3096a3342694c21522d1340625984b51a0132be0488230995732ac6574c8d808e318c6468d290702336a64ecc9d1aca32d26c3cdcd088a376a625cc4b161d32f61c38cbc98c7318c1b88cfb1b0e318c6b28d8b8482341a694cd290696337a6c3cc630486011c6c38ab31ae9361e1b6834b1ae1312e625846918a1358e124823d1ac5357e1248d7e810301f469b808081ff03fc14f4081810602046ad4d378aea08ca680c51f0a3a33d6681916f1a35318e67a8c6306fa336c1a5804687831b2c1e087c298c7318c67a4cfd8b660eea631c04719be35cc631837d06a2336a67ac04719ea339467e8cdb1a02337c694cd7306a2318a680c34b19b533f667f804719de13f467b8ce90baa0f8c6808cdf0a3a33f2680c4b3096a0d0428b8cfd80060dfc2b58cfa99ef12cc2588cc187f2361a63fc00b21b51e2e3c583988eff1bfc40346d98dea1e5c2084003888a0c6c1b1877d0db21dfc3878003078d317e25984b50a3e147461ecd3d22de367260cc20f1ae12bf625984b51a8a45bc6de4af1842a3352452c4b3096a35448b78dc48f7f12bc259843e8f4f144c86d46ef8aea1642369d1b70b7d177622285dc8bb7186405fc7eb0f8d011e05f8047070236ba05fc0471b5e02fc6f08d731b82330425784b30326066c25884b508720fec1fc8ded1bae33dc0bc81630bb6372c2228af1066e2bf22edcd6506ea357c1208dfa817f02fc6e5804706da36ba05fccc118fe009c0238daf017e38043778193033612c418d80830bb637b46f08d1107f2375c67b81790baa111407d8163114a0f1c030877f0da5176e0238d00817f0f7c69b40479c02362c02380391a51011e700850906521dac3e780470baa02fc2f6415fa2fa187a05fc4af0966184c67e4047817e380428483290ed61f3c3b3873b0ede1bbc62f84a51b2e33dc2eb86f30a120c5c3df80f90bde17b40d3813f0bb60a7c14e846f089604743d387ab0e8a1d5438592dd008e48ca05fce010a120ca43b587cf0ede1bcc3b3873b062e1bbc62f8da91bae365c0e785d71b6e37b467b87bf01f217b40d3815f053a02fc23a85ee817f12bc25984a5096212d461e8c190242292c05f879b0e1136de700876b0f9e1dbc37985091b6e194c6e783f71bc1373e2588d97095e128c67b815b0f7d36de7008d971b63175c2f74da99c02142419487670f1a17746cb4d9b895e12cc6cac5ed0c2610fa6c8c77b0ff1363e02286ca9b170fcc67b4d8787ae0f546c0c00b09ba436a6b9c4b3096a332236ac6d50ed535b61fc83329ad313ac1ee4afb895e12c457d8c3108d230da6b2c4b1096a355e04c857b06d51bbe3778de11a6e0f7c1fd83f719ee36bc6eb8e0101f6114601b84512209355600880b09a6f3784688c4af096610e2680c37d1b5d02fe05f80c30d952ab63f5861e8ddf33dc7008ded095e12c45568a5b02b60fc41748d971a5203e42eb80350a16043437686ef0de21cec38c87e3053a07642f682a103fe3402559c4b3096212d41a0834309c600441b54aad9bda194c6cb8e0119ee34a407c85d707e2142c01a81111557464c2f74a5b94b62acc555847515592ace234846f156533f621f8de088a311443b74cf1818a490a675c58d0775339e2c685d099c3335c1864cdda36e170266bd1d10ebd335602780769957) (ReplayFast.packedGroup 6 0x13646a885af269245941a48007266e43229c4c5110746452426c9141142a0c442b19349058243541a4515da2ba0b148ae821d074635442d781ed04be35d49c2515d8746457291acfbb04763dea1d1c275051a0a2c8a484db09b248d41d18511042e4e2418893910b620d249a45391873e4d229c4ca0d0b5e3eec1dd8583266628d291ac28704ea0a34145914913fa27dc2d783bb1f76329424b85831415452691a862f0ac60b1491a862f22924e2452785630a6e28c49bfc6ad057628749bf89e09a2b34541855389a46a18bc2b1914927120b146a85389a46a18bc2b191490b5e0eec99982c50512158c29b8c092697302c35082bb178e2a5487bc5fb21ee45f291ad14909b24d2c10e934f2712087426d84d91aa20afc9c2923503f94e3e9a7938984be4e129a5d14922bb13648a08a1506224e1c1a4934b048e4e24503915d27170e0428a515da2ba43aa9afc2c726be293a86ed0dd1efd4e26142851514e60e0403290eaa70f136491b934f270b4e149a5823b1efe0d3c7bc514985160a3413a828722910e8e13a828d09b6136434d869927160c449c382cb057e08749a793890b6207f450b83a32696001c00880570a864b6c97c81a2a71b47442db8f819f0208e4757538789b24e2c1438275051a136c4fb938706924d2c2db823b0b064b6c7bf8a0b05c2325a9c3c4d9246e4d3c9c3538b850e09d4146828b13fa283410e934f2713097c9c3d34b0b6e08ec7bf5149a2920b1416382eb1412158c50585430b063f128a4c4d913fa283416482bb0b5e28cc50d89db07761aa42a184cb266643bc51a81db0b0608741a49148a677033c99d53859c7a4e0e11d8e2ca703091c11d8e9ea6bf4d7c4f052538d5a06c4929537f8bf64df60d8937b8616345430f5379a66230ca5e7c11f023a2f3a9bbc5fb190939e67438e791cd94d0e0cb934304c928569bb8a0704de28529bbc273050a2c729bac05908360d1a943d357033a4a1a9abc695056d4d565fa8c0108d6302a987cc0304e22ec26a8d30f146209c450a43499aa24d541a45329850609bc5c8531196d64ca45a35141a622202450343498b5e1a6c34c8349228200449ab53338d1e1a1c9994d518b5e35429aac5af0d361a6420d8d75002203449aa53739c0611029b8c1bb015a4c629b7c43907b610b29b6d0e504614dae2fd811d22b14da67dc82091ed94d9e87381a2a6cb013c02682b6a6c71aac9b0c1b3098135560038d54a6bf01a42a48e3aa58f3f149638faca5f305bc0585149a2924be471e535d876a4d6e21f80ab024d4d6693d87e8817f18d405f535780b24d5690a910f04c935466ba8341002203446a8921505ae09929a9c077269b1a6c34c801122d64d3496f5351855e07ea9a7c39f00b60d129a6c2d724294d2e7e292511c794d2671b8f9f069a3ea23b9c337238610443cb8772a4a74b74929830aa68f11041fc82f28eef1ddc2605345805238ca9a1c2d7012a48529a0c1fb04c94cfe16b8232a67b06c4994533b8122099299cc49f08094cde0c7817300f6099299ac33708214cce24b866ea66306e49945319a6324cbe0ce80f2a65b0d3c1a89062a657467c8958764a6531acc91f8764a64f10d41dd5325870a19ba991c4c307754c8631e9190a63f0064058531d893a19ba98dd2bf07b9057e0af84c0a633136c26c869b031603cc69e80cb0b614c5e3de84b8a62b17ec30f4aad8bf62ab2989c05122c94c461448285168d4c2e1638562a60306ec05680f2a5f30d347d652ef8d524bba97bc5fb017f02fc30f52ef8bf616e430f92e58fd61f5296fc0cb04c94b663dd87d70b714b366048271176d4b2e145827517254b265b8828b16914b1e1a58fa4a587097c2d8418b8316065c07952b9823e2f8294ec05106894a662eb80f9053d49fe77783511c3149f62d78d74a4d30eac2d85255873e35d2928c34f1f5949261cf9112a46f136c26c9236a48706ec079524181f20a7291bc25f03f248d60088230a457097c1175225851a27f2395c4350e55484e0d99248a3ff06cc94c51fd850248da8fdc28d2481479e0d79212a3c306d48f0518183524602402c4651009325601b8c94990b1a8464251db88ce4b1a8e8d2db25b146f635192cca36f06b497251938d4a49fa8bec1af25711c9e13f8726a2df1ac48fd515b836a47f2860d2d3218137a61398de89b2b148c6ca4877835a21da680c1b71a0131ae2348c6aa24700d40ec511980660ca287ec2fb25f13d5623492689c0712748ed427d836a09f2700c46d237912f625384bc9bff09d47aa4dfb835648d26fbc1ad224537d624591e69a930c5c8ad47658d661d92545c435151503d607a8d489bdb0b141784de984de20b26f0c14b05b5377690a822c9baf183c93e4dd58a46149434e4dcb8912372a6e7c5fb05550236048808d21c137368d092810735372e1e48dc5829a11726e0c03d00e536f603492c49b771a5434785e30b4136de27384df0ab5366e3238d9a9b4701641a14d9d832a06340bc4d9b829a0f4c246845c9b2b15c428784f69b13086c03c4d81893e12341ed4d758a560d126a8c69b0d2a12cc094842b1a8f01540d14d45837603240d14d43857a0b240fb4d4181f2229269fc51f03d134f625a80cd034521de23491a090eb21d443b84f69a7706ac0da81b113a134e62ca80bb0ec21d7c37487890fae47fc07145a78b4e)) (q (ReplayFast.packedGroup 6 0x4dc87a861a98df02fc80284db18de16bc764927f1aa131be05f82a5200a07fc26d84f909b216c412782451d92090c12f8ebb18de1444777803927864a7477c822586f208940ec53c389b231bc2888eef0776136c2d890eb069a432477c84cb069131be26d84d90b62087494e8ee3007a432463780729c17382c761834f1d8d4f061cf834d1df14efe35490eea77b00e40ec53b5802601ca3abc7570fb53b8e7858ee31ddd4e2601580311c314dfe7858e19069e3be2802c2a5058a40129a5ce5504be392a8a0c39f27694256746907b069a4252802c2a5017e4e248a08237048a35442d783bb0702401410e85370aae4ccc963934b05124dfa9a5d34b14614e266a880bf046e0914152828b051a45041c08593200a087429b855714661aa49a9c5b90faa1fac9a6c61f0bf60aec50d5005842e097c8088e5506a2401286cc1b70982319e86c80dc86f3148463342a5854a4ee41bc527f85ba08ba91bc1ab0ff50de61bc80bf26a602fc994824506f20a9405f92372711492699e8b6aa46f3b2491b93430486032c145927f0b5e2cf475d80cb049e13e492480f11df24d3419d852103d21c7c3898077004a076293fc68f0b2603cc0d281bb03862b045a286af0982475c3dd8b430fae16e493f836d06fa117a9ddc3370a8642521bcc379054a4ee626d84d902fa49a29dbc13f10024a321bcc2a5076a0de29d9ce891fc341c41a6908a9fbb3f747f08e4aa50f402c1a7901086f302fc11b8245054a0de4100820d01da395491b8e4a86f302fc152932927660de45a38b6b03724c421bcc237048a0a2c1438b4515821abc07781ad0196027426f869b0d1e1a6405380ab276e076c9a19215250e068c5928117024e2d042fe91d709822d0c3dc879b081e0ef4230837915714ede07684d907024edc72583491fba3f861a68fe0a76f136491b934f276b3954802834d2015089e2eb8226a76702b415253af8c5e158a0b5c16b02f605b29a0c6350f8d0a9605f9341054a4d4e10082451d92090c91b8ebaa24f10bc8934ee386963be274cce990b6e3a6a661c18102cd0a969d78a150b5e0e8c2c982c705720b7417582a516a22b2c5b98b71165a2ce411b84ad0d4248cc17c85fb16750a962c99353048a08dc7648243051a4e6c6628cc3246e3b8c50589fb13f21aa475d82a524662cee31b8b3aa76304f431b936aa75f0ba41d153ad885e32929d5c63708ea46aa9a0c3a3057228549a0803f058e158c28a5353850e0a344f3534189b613641749353016200440679340a7530d140688264a4fb4e4c02d927ca74f110421f83f708594e96145828d14514e8e145828d14654e860a790d0a73f1ab4906539b94120a345b84d519aa20a2c146827514194e066018ae907ae3002985c05703f545767e2915d1c793e069648283050e30221a9c28b050e160c5a540eba7023e0205fc0eb017e0d4c10d930a81d702fc1a980eb04364e362b182978c5e4322075c0bf06a6086c99483a3043603aa128cd3f04a20a5a97cc3b5087d48360d8920c86a74e3486480bf271a0d4c92492f9244a4e5e1da832b27230b24220538d817e03b497c535d8656145297cc0bf06a6492410a84db058a4504912803d219244240398c6f04624e346a84c6f8d361a642d7934318de45aa047c08f25f14d4e64b82df00f54b1e527828918114a168fa8fa4a283442401d92f922121a6c34c803b0fb24a121a9c0bf06a6450407690c9058e492426d84d90d2a05f42d883af088210fc28a92bd07f201342165225a29247441a592c723eb091c75251499d4e3eb61238faca28302fc1a980e901e24ca428a803d09a64d4a50aca15051a09d414389f687474504404828b244903ae06580eb007633549a9435380f202fe26d84d9074649a48a483a32722085c2ab84df0d361a64065934325be4e5c05f8311224a068c048935c817f0e8c8a49391272e085c2ab85110a6e0aec05f83b525be4d0c06585af09be1a6c34786990d0e4dc4220843f1c060bc411483530b261a540d2818d01de01049cd8413080612149ce82f5266230746288bd1189e311425686a70ff617ec31a91f4a73b30245e38c0326b717ec751c6ab02bd02fe9cb85110a6e0ed496f9343019616bc26f869b0d1e1a643439371088210fc70182f1045202fc1a9d31926b6068a05fc4070d1e1a1c70183df0516137c27c85930d2a06940c680ef218e381c020939b066a104c201848506a62fa45e28c0517fe301c25682f90bf61aa405f435385161abc26087b90f761dd43eb83530b720ca412385830ece3a447518ea915da2a643c681070bae0f129cdc05d085a0f340115399891619ba994d329051609d41438b14a723144426d84d90ac618bc9cc93910b614e662b1862f272f144426c9349269e0d249c7c0ef219145261d1914909b613649c79268a72b0d3c753538f89b24e3c10e538782ae0b6a8a4d1490746136c26c938706224c649ca85b1195e0e7c9c25395874645240be9386a6534ca45a3827116394e4e02d81f8a70f4e1c9c48283152a01a4715ce2b041238ea9c4cb4726a34cc41da8b6aa66f015c9a8515d86a23e928a4c3a322920c449c59318a29314541da828b050e4dc45a28ac107020cac1be91d1167e16dc2398fc087470e8c8ae51018d1e1a64343869521ce44027b6ce37040e3db21d1c3a322924e2410b82c50a22) (q (ReplayFast.packedGroup 6 0x30d42609213273a4c3c2fa85f717f6061408c811b0f6a00dc1798dd70f0611041cc83c918020d6c1ae86d6813f027c1a480fd06770cec54a43798f0a0e6a07ec349013e0ed407e433b8512278207eca9526622aba04fc2c9013e0a241a481a500be03f4963939f023a0aec50e40fd876a06941a4809f00be0aec07e8c4f17aa047490640fda67a2f4408e939e813f0d240d280bf0a1e1a1c34a9371272e354451885af17d6027c96382c30c6210cc5e38bcf0db22fea04fcd510b5e2fac12781ff00be164c15d8089946202ec25681af12da25a45e390f505f204748be86f50df61d043c186db0dce373c1cc839b01fa022406e833b06f2027c2685397876a4dc61649370a7171a942c78c0aa5734ae45fd53718692300c60481a500be0aec9a9d2c1178d1b668be83370bfa1b629a5c11f21221e7688b81368f0f11d4995434985160d241d181a5017e0a1c3c38a6a8eaf1aa42a185b90eae470a3c3c28700be1e1c7c0879d0d5e2f8408e82bd16491e1e143857f0b26150c3c3879d876a2d123c3c1b3278d0d26145879d1aa216bc1a481a500be02fc28786870d2a4d2c161863108660a3451389db14361e1c515534b8f3a02fc2bf8593051a4e8c3d0c6a90a864d4a3cec3b50691049609283da8f0f047419b85fd08221e743d087870dfe47340bf8136a61f3e8c07682431dd90d2605f828b06920b242bf8593180a44762a182bb279d0d260d280bf05921abc145857f0b260d2454b85430b721f543f5861f0bf60aec54043498d5e0a2c02f857f279a4f445f040cd819a0d220d2c1a507460ed488e5091823e424288ed30f223a06941d180bf05062dac0dc857f0d1e163c1c3837107062dcc0c5845f23b62d9a987c1a507460ed488e81a5074602fc601857f0d1e4dc4574858f070e0dc41c181ad0316117c60591db18014a2608e8dcea23b0a2c0d283a3076a44728a0c1ad239d44760d283a3017e15fc3479371050e2d1456081ad0b1e0e1c1b883831696062c8ed845f16853efe50e8289178d31be355874884c73efc5e341a5859231bc05f850f043a06940f581db04c64b1c87a8289143a494c4f050f594622f1c54a8065023a4b740d7928884c731bc05f83b504c5424619b8fdd8bf21042131c50f043a07b4131825f0b5e35d4289850f0d2a0e1c1b893190316026c0c68fdd26923f8611b82431c153f7628984e109be10fc220842d079a01040114fbf950a4cf45e841a598de02fc287821d03d60a2c14681a514360a2c146850f043a076c7df82c927453efe70c89da9f3b1abc2604ee38d5e12e20d2c2c9017e143c637821d0b5e07b41458d751dc6069454b811d076a0a2c289857f26e23014575858f07064f349e28c0d06a20d3c23a905e834b143c10e81db076a069226bc4d70bdd06962bf8593070e4c640d28e1915263c162a193c69dc731bc05f850f043a07ac145857f0b262a045e48543279a3f7275dc185073539e68448e789c33150c9df4c6fa1ea354236ecfbf06a23e82152c351069e3e72066c27505164f249e68b8e817f386427080bf0486091415284d9019a31bc84885af253a1b747714e19819a13840768c6e8dbb0334270821b05490896112834984ea0a2c53c4225952a09c453f40cd89c20a9416284e1017e0a9412280cd1fc2090c63784f91e0a08941a44557a686068a1a4c0d703fe3aec70c9389008a01ae36e806a844b138415280bf18de03347f08f05043a1444122824f03fe13642ab80ef069213e454a9331044a2aba2abcfe109c231bc05f82a5019a3c1410e85570a2214dc12281ff05164b7c26d8c9709b203bc1a4824f09f2164c54b86a90b721f6c3de82e305ca089452b8a991bee2a4a782c245046e085c88e40cd89c20a9416280cc9d3300e419440cd89b203342d784e1017e0a946378245046e090c74c9141253a086c0768ee39dc64e5c7825141a282087488ec25f223945062ab853722820ed46018c4f03624c3a8a0c5570a6e12dc0d99140a61f1ab4185875d0fd6187c943c5fb05762f428a0d33105764e72066c4e1054a0b1427082a51fc2017c63784db09b216c40668e99017e1a6c34c80ed1d9208bc118815301e20ebc0d1930f022e30d490682c918113f8627080bf048608dc12282a509b613647f0821d223a32bc9a7937ea23b13649438e549fc3136c26c85b109c202fc1218237048a144426d9141195e38649e08eee9d33138415282c909c20a94162938b051609d427080bf0486091415281ff18de13e426c8fe1269608749e585af253a03b475d8ef906f23a6438f803522394f2e145827509c24f2c637534b851609d427080bf046e091463782a509b2076c10a93cb04be4d2c943d34f250d3f8629b859305763f761da93ce844b3f747f08e731cfe00e41124fe180560764389871b0e3e1db47f053cf980a4bbc5e2538b89c20a9416484e1017e0a949e782c503661abc1458245279a13049e487b90df24e2c10e805f258a4f4608e82bb0a862f229c5c25f27163b229e7c4e1017e091429b93cd8366164c9e353cb89b613642d883af171d4f2614582750a862e4a9e3c6af25b213029e2c6af17c14836359920ca78711041e4843e9d6f3adc1bc8ee4a1eb136c26c9268a123136c26c84e124d231ba831c407087d0cf6290833c9fc33f841bc90629fc30d347f084c3065242441f69098a00b) (ReplayFast.packedGroup 6 0x4ffc06b8287051629ac15d8a810bf6150c3558593034a057c2c181ad15320bbc52b40d78b4a035c1288353267a3022128c5a501ae03f4145825106a625c49fe93a30852457a3a4d3c1085910a62d781b30d5e13043dc879b17da0aec5e4920317fa04740658be100be4c04575919d27ae2fda1a9c0d7058a09462d284d102fa3e0206bcfe503fe4ffc1a9925f01ae12dc2d2824f26a6098c0d9913b0f721fac35592c10e924c54030842904a14d4e15d8fe5a7fe0d4c92f93690196169407e929722be50047f2930100be4cf49a9540181fa4da42d2929722be032c2d486951fca4c0417180ad26ca01dc004823301d60bbc2c84fe58d563f9499e8b4717f62ba403493d702722fd21a9c4b70b4a06cc9ff913b0f721fac14586ab01fa4f6c2c983530a863c1498a857f0b06091ca008bca86a703f49ff82bb036616949ed84b70b26150c782857f06a6500e123940198ea0e1424e84411e054ffe0be925f8b4a12dc92f4f2b848a08dc7954181a33a06048c34dc5891237127f2c68f0d2a3f9462c51878216461a9fec973051627229fdd3fb10a60a244b553fb85160a3441e53f9a7f225bc1448854a7f30a2c146883ea52f4a5c4b7828311c94a5e143828b119917de0e981d1252d13462fb84d0a7ef1a54192915f03a20ada3c2c785050e0a34505534f8a564d3a940c337250213029fac5230abd4a069409208a7e700541a253f1a6564f9e23193e69c8b083472253ef89ca13ac2d84cc3834e0c2c3ae87610df21c1466153ed9aea10b2349c11d0bf61a4a9f5c4a10b1a31d298ec68f0d0e163498e53c1a78210aa9a0d08126814fa608b842ca7cf163433753e5823a46729f1c4ed0b614f861e7836708b132160d98c84a7bf15c42c853dd8aee32ba661ccc302694f6e291855a8b4f16ac2d3525d835e4972212c42f08494f6635085e90c35466e239810b0976466c0994dc5879e37129e4d3c921214f5e34786950796178a9eac54326294f4e1e785e2885306c43e08763061510961e58129885210940948344a7a30c941908424a79b1e248e653cb88fe1162840c5fd02421a3c34a879b210146760d9810b233a45ea7d5cfab069a3e8a9e4c5f90f2e1fa430f53c1879611029b4c1d303a24b7a310d369041e1882840c40f1fcb0ef42f1462184023f9230ec6210ce6187282cc49d18e939d673a908106a241629dfd2ef04e62e3a9dcc5fb14354ec6245845ea73b4e74142826f142d4e7658f82731411046608c84ba962f06b42398b16824b10ac0928424a46b024c118500fa01e48d26dec11d1b794e6e062837982420de28c2c2fb169e2db425686a105d20ae416e8ac91656461459b53598bf64d6498a4379866e17f41bc500f846e091480753978462024c0794e49841e0804724538b8d4a2f829b8c3f9085903f607e83b7013d4d7e31b877f0f8d461606281a727613dc61098207041a3dc2764c2371ca903f604f83b301f903ae76480ea97171d7418540fda30a027c2d28b8b25de027c2d291851716436404f85a50b4603f42aa91851716162c99e8593144e28344ed80c503660b24519913b0f721ed43cd878321220e6c515833526ba11048648dd70702286c84492c0a61f06cc64285e90cee464a977ca2f244b09c450950d993aa09c44ed4b8ba30a027c07e85550b4616942c9828904e629e45c78b87035e02ec1648b9322761ed43c1839b066a0a241398b8f14f206bc5c9913b0f721e6c35580bb0b16019484890d925822e2c04e824316ee0bcc6eb922507f21102247c48f23d54976032934a8d271a4c30d52138bf649ea8c2c2c501f943fe87f80dca3071ba43a9513b8d56130258bd183097503f604f85a501fa279e4f38b17050609bc5064b1793ce27dc13889fc93cf0a141448273162903f604f85a5058e2c5c07e826f13aa285c0348549013e16941638a1705d6286417489e913ce43d61d98a1293cf1a840d38df708ea30d40af87b7030219dc89c91ab048e46da07ecb1713a6027c2d189ff0b4a27dc1638a0905d2279c2c982eb01fa0ecc50290f5258243ba87ac6a1018a069c6fb84750f7237343f5834f262a43be15c89f8962f027c17485a30b4a09cc1428a65162e2aec0d780650176028406e86e70f7616941748abb05d603f46fb83b316353e0e09582b681fb2c841398a0a817f069c350847524ba198a04fc0fd017e027c758817d058a29fe53f826f14e53ac64f08285058a29ca62fc2c518bd373e143827514c9317e143828d13a52f3e99d92148f0b2dcc1428a508eff047437c87eb026e084c98a47418b1e37b236cd18523411b5e7c182391d6117de143939a8beb1aac5b84119a276317a05fc09f058a027c08c80fd017e143c2c98a150b5e163c163807905ba0d24268cb71050a293a1a4c2b906920a145a88b73165a2ce425686a105f245f42fd86370efd0d2615c8a07143a29449af85490d420804877411b84723a9207ec09f017e15fc2c980fd0232046c143828d13f206941638a08834b150c977411b8572027a08cd3b9013d03f6162809f8232027c07e8349050629ca08cc0fd06922a5207ec09f07460d2407e8283076a492207ec09f07460ed41a4809f265216bc5f58c03017e143c27c8513034a0e8c26c929d01fa017c15e8bc7023a4e2c5f040fd968e164c7c08549076a25b44b4805f180606cc355815f2696))))) (q (q (q (ReplayFast.packedGroup 6 0x35443478687141a1f1c9f892ee8c73022417584d71aa209cc1388639145e1f1e2c693328c7309c41398d5105ca288431c93eb13d518e609e9187263a28a226bc4d7142e0a245c944d784e609c451943cf830202241d9825083030bac0c0425b894e4c8443b41e58bf60bec06290fd0e6a1fbc3e4825b262a186c31c863b03ca13f426b4181884a09bc2c98181079e168c162918516dd0f3e0c0842504de03341628b6a8303109413782fb019a03f42c984a703661aac0c082e9079e0b7415c82c5157a2b3c4438889157e17ec9bb85a10c6e1f1c56293d721022b1a1e7c2e9058a2b2a0c0c6ab0366109413782fb019a03f42c982b9058a0b740c088090b46231447488e716aa2cbc5ae85a11b76031408e83cf0f422da2462c6ab04de11d48d087b50f6e1d2c3f0824d0f0a2ccc46188c5166a16841e78dba90131aac25382fb16e62cb459c85fb167609320afc15702bd1e86234813f21e51e562428ab88f0b11d435583d7048e4a32212c2eb08491dfe787823b1e3910960448593084a0ba416e82b9058a2b4456e8ad915762b4c17c85fb0d42129c0d9935e884b033404480fd0b2610942d182b905ba0b143bf890912162ed45cc8b7b170a16846dd86a1095a0be42fd83530c6e0ef45d087c727ae1e6c5258baa8eff069c35581810f0a2dfc48b8915174e2c842d08dbb0efe0f3c3dc8877175d1e1635581a70b2611d48d087b90f6a1e6c3d187850f421e5445d877f11d51e8635584a711e2484c47647958b4236ec9eb83bd079e292c9318ba88f0b2c643bf8b78884b069c5d88bb90d5611d48d082b9058a1ee45be877f16390f4e23a9231236d09461628a1483031aac0c040cd811209441da828b011209d42128b9307a62e3c066828b04ea1e141778ad48f0b461c09e82e5170103365c4849d18ea15fc066442585d60f4e0448275050e0f4c58f82c525950fd62bb822e87a70f4c04483b504a10f4e044827505160f4c5ca858301990f4e13a828707a60b1458d43d3858a06cc13a82870b262c842c18f0484a316cc50a80d7858a3542044c5a501ae094404483d3152a2abc14483b513c10f4e044825101ae0a2c1468a93076a276a044c089076a02243c283f504a2035c2d285af01fa313c60181b10d5a10941e987951715109635681b1183a27cc62043d38b4a313c2208c330d5a4da44df915f0b5a16bc34a812907a6311457582ef160d02261fa825101ae16942d685af01fa1a5496393f927f6457c3d08089051206c43568a371012109452089f3861642443cf8760901316941fa8251258e1e1406b87a1011203f49ed93fb27f2457c1d185a50b5a16bc347859326660a2451e8a37095a06c496389f3148a202421e8a4106824d2c1bf908893e71ab40d8828905ea2bac4f982e7144a18f4185875914561f12575c10b08da330a404c49707a60dc422c40898b4a1a541d188090b5e093c2c98beb1462019492e808917f607ac7c14a498022034490a47a198060a2452447858f0a0ed43c280fd0b4a0fd412885ad0b5e1a5496383a327f24fec8af87a1051206c451b8a510ff61d743cd87eb212229042128a3d27b228ae2fd82bb1f7d1e8634a85a504a20fd496380fd27f64fe48af87850b5a16bc5f58a310f42109492e8bfa8f4316bc2d283f504a203f49fd93f922be1e149ef86870f4206fc9638c0b17ea17a45f58a31017606bc3508499099a019421e8d9b18024d5431a90bf048e43fc32f47a18b4a0fd41288bf518160e8c9638ae905760d4c5e3478587ea094406b85a501fa313c6288c030d420a0c0d88b6b06161d743f587850f2b1e6c2d289bd137e457c2d78c1d189e42449eb8c408f0b30cc94393d887eb1e141da83f50f42416414580d704a230143d080fd07ea16949ed87950a86500a3d0c28b04a2035c6028287168a164c2bf911c8f0b0944145828d2746035c51783f526660a2c14685a50746164c2bf87a087eb0a2c12880d701fa0fd43c283b50b4a4f7c60280ad27b6150c8e84795980a4f6c220854321691e161fa80fd0b4a4f7c146828b04a2035c2d685af0d0e4e8c5138a2f146a160c3c2912727b628ac1a093ba8f0b0944145828d07ea28d407e85a527f64fe48af80d7145e4f7c145828d1452160c9d1868709324f6c3a18543087a42ec6cd846b14590fd6145828704a2035c07e878526d20fd41da85af0d1e1a546028ae712ce2d145f48c070d52457c256858305762f1457586350f292bae2fd82f90d1e164c34a87c50fee19842378795a7a62ffa1fac0d704a20a2c3c283b50d1e30145738c0717e6069c08585e908ee46f43fe87ff0f2a1c141fa8167077a04ec09f8bff08c20dbc22e478581fa1694146828b04a2035c2d7868f0b261a549d183a327f24fec5138a2f146a27ac354915f095a1e149d282bb14360be42fd85e327ae0f3c515934114591e160d3810b0bd211dc8de87fd0ffe1e5438283f502ce0ef409e813f144228b423f8ab884a305f412885a51d62317c128c5a504a205f416284d086934c0c848425182fa03f42d293db04a216bc2c982eb05ba0b1403c83488d27130c63a43538d420d4a214c24504863a6a128c17d04a10d4e0d3810b0bd21a4a128c5a5051a0a1c2c982b9058a0bac4fc87850b0606920afc4852259035e2d280d727fe057c55a828b152d057e9ff80d70b4a057c9988a9482bf) (ReplayFast.packedGroup 6 0x411c72aced71b9f09247c74dcb847a40426e2c25f069121de6ba887700260f6a6cdcf8904923b4266bc16d20b20ed49c84cc39f0e3b3c11e8fec98cf05b462fc68f0d0e4c92620cea5069a3a9a61ac3ab27dd307e01a8e20980b14148a24bfd983e40a25f6cf931ff208fc8284beb9fda08fc7c34bc59f1208fc7f74b87882610e24e8cb8713a12ebe3578cdc97571ac466b91e49753110450bd371087d1d463a8873319e1274650b89d09503088467849699f3a150c66e48c58a86170243bc6950a5604a44ef474985ca48520b6c2c902d916ee7ab83e71e9105b60b6858d05de1d2407883b50afe022415d805f058a164c10a92df0aae045c43b89690b7630d45404877970e0c1c3af87d7152e4cc443b474982da032c1c3837106fe4da42c683b5031627643a482c91189275609f846918c91d262d7858f0d2a0b2410e825f13aa026c3a4915f064a10b421f8e788e930b9404485af0ae21a54119921513aa1d2421f8b9482db0bbc0b64b8ba08a40bc1a5902282db163c2c683b5058a15fc1d5838310120b2404482bb171605b25caced71f1e08f47fa4b9181f2110a54bc6b10b7d28ae8908f3690ef313c5e88aaf14560474905416d8b2625a415d88771502285c355921f02d925b61a68ef692d32a5c6048c0503660796357921e82db1aac0d984a705ca194c347859317222f1c4b5896d12d22ba45ca8bd905f617ec08e816d027a088412d81e518022ea45f545bb98062f1435485430b7521de2c98876972b2f1c57493e517e92a0654a81a5150116ee98a92e50b752e2e5c38bab170e2e2c5ca87610d6648f25d5c6ad175e1d8491e8baa97c306e45e4c6b3176b1304895830e975f1ab41864bab8b262e54356830d0eba1d843af86f90f121f5c2df8bd1155e2ec460e85fb023a4824512834f026d2ea69f085a697331ac42dd91c923c52e565d98c4f22de2c225c5cb87061e478c627440b8bf2102a5c3ca17036206ac52e4b8588820f3421f4b818c6a04fc237844a96ff37dc8859232890f121c3374b7d8bd211c45544b7b882e04b25b4c0730439170e23b85c28ee701942a185f9023e1dca59dc4ab0bf2456259ac47d2759289e2fd8a270a6e04749cf921724a52cbe24191ea964742e426190be93d706c40d389ea963f06e42604ad398ce4682568c173038d0cf6240866e8093012419e4abf807601ca55ec1b71d4529fe1c28ca481ff175c07f4a4b82a64e823bbcbe1273e300a1aac77706a9291627484ef0b6128de356830a94571aac3568c02944f1ab49bd40c981920172512c6ad26f9285e0dc8a169433300c9298bd0942f06b40d98a56942315dc11a49f388da2ffa4f4c51127b5277e295834093b3063499749d580b635d24e8ca93034e2b9a462c50f27b521de6018543279d202627393e2817f1a6c34786990d0e02fa3c2d079217a0d2c84946398a863a2c847834d20e9155e34d869904be09842ab46158d361a641fa9235221d015602a8344882317e419b8ebb082110967648e3c869315dc1184181840e3dcc11d8f6682bf4e1411b82452022402c1a78e54819b02540d140bfa2ce07f2044c089017e18e40668dcf14fd033604480bf0c720b1411240bf82be0224066842504de18e405f932903022dc205fc0bf05de057c05f8639084a09c406682c518120bec60586a10c2a0b8c5ec86370692300c110827110110d263438593224e2fec1d784ab0bf20d245f54615858a30246058bf50bd20ed4601861505c62f6205fc639084a09c4343815f058a03346048ae901120ed43c28c0b180602fc5fa868f093a19bc2c482e517b204f40d383ab094e0bec5f585b1018a14b489d87b50db6045c08e8a69178d1e161388c03017e2fd435581a708ea05ac8d08bd90f721edc3cd87e10f0a30043ca83bd0792292c5fd40bf817e302c0b6c2e5230e04f45ec40bf8d5645ec3db913908e6042c0d385e9017e091c0b6480983661aac347859307562fac940913b17f61ed46e5874b23e630023e3c3511c25198e0e98961270e24da212c639019a02245db815f076a10945d8933d172106061da81808c730edc0af46158c6e464a0afc08902be0f3c175861502be09cc13a89e101120f3c4f282e913a218e41d989de8c73057c30a827313c61a8404483cf02d60b744ec416b88ea09340b58753048e1c148a046158112057c1e789d5050a0b1453243cfa1b209cc1448a7882d709348698bde82bf022431c815f079e0b149ce415f9aa2135c3e3827304e2057c1d98a2e82bf03f41398271107a354441f85a1146a0bec0d9815f13d605ac51484710bd22aa431b82e3144105ae34780fd107a354441f85a10d42168c51384ad13ce164c6e28a2d0c6a119c55491a10f721ed43f587c50c2a4d320afc1b30d4209c4139847523421ed43db874b22721f841268785144228b40af8a29021617a40b582470cc51f1e6a884d701fa1a3c3e38833141a20c450c85a121ea1e1c987932b13d2283c2338dc514211f1e6a882890f8e0ecc5c747c789ae164c6a885a305122e1c5ca86a1071e1ed43db913916460d6425689e70d1e1f1c56a82e3170249ec2fd82bb16ed1f1e0d780a108ea46dc8eb816d02762e34085845f090a2e2231cc08905d6354426b863910120a243e393bf0d560e3c3db913905ca2e042c693eb18ea2b5423180a12281202631c808905d6)) (q (ReplayFast.packedGroup 6 0x47ae357838ea3030a148c051c58d6a19ba8e0c67d0b81358611e8d60883f107c02c8346a37b398482283512045277e1a089df237714bc34e51b99baa156a8dbc34d20554696930826b0b5e277a8c9cf5d0046419c027826aa30b07441365175836a2a5a896c323063e0e4285ec1b5061942be0da86b11a720c32851d0a3217a111485748c58d5223123cdc3bf066e4212208c5950d52150c2e087d50fb61e6c20850fb806a076487d810c88231e242085127a25a0a24893512da25a28a2898c289149d44b61458a3ca24f4e945fa5121a74630227ebcfd72045447627493f28eaf16543ab510fa3da0392885c4e500a9432e8659025209e0fcc79d50ff89b2138c2c850fd88d617a485650f5a04a0d447314d7996b6150c5ac4c99993235e286ec1a901424eda86cc5730b210a4614891baa1af1a3c34185d092d31aa44b4449389264eb2866c5530a9a44d20bdc27104421ac42cb817b04ae05fc0c192ac82f71cbc89e874d0eb20b540bd91e2a17733c45df87890e6904562a785552269043e35891f70611000608a8001021d4046293855e9ff3085c9d741f984be07e27b8c6af0d4a302a572c47308ca2b925ffcc0708de2ffa622cc4518a211bc5834b1388e61194580427b84f62c4a782c5470b79333676d823d1ff1317e13a91c0980b119486b45eb8aee17aa27fc50d09fd2ebe2bf8c0493d706bc4f54adf8b3a4822247c643091d0f062999392863b0c741e0480f86422b7a3c5c4ad0f151ebe0e78ccc8d272ebc7ce452d8a5a49f22e2c5c51e0905b6005801300ed027e1db83ab013e3f3c349816d1e36027c01e880f05d631d434a80770026013c0268c5f0f5e31ca78dc5230a22157a3d7c3fb06660ed424584dd26dd1a4e349880f1e360bac0b6932921763dc2349c16d013e1a3c343880f05ca032c80885a90d324394119921501d6430415e85630a2a1a4c7fd90468d2705b404f82eb101e1a4c3d75011807633545e74dcb9f8a372c7854fd3801a005403b480f87560bac4074fcf80a235d2407c695101e05b47828c73059a027c044936500ee35d401e8b8a9e333e3c82282051fa5396e5f98ae308d22fc2564d3c5241a2d1a407c37f0ae20b940b6809f21ca08cc17582ef0cda3c1485d857f0b26396c9948f19076a27440fc8ac9101e43348089027040a3f3a869c137238a0c1a0fcc04f03f1404611e8fef9fde0d2c7fc4e5b8ae20b940b6809f21ca08cc17583b50b1e4b7c3d7c5ad0b5e4a7434786990d0e430499b82bd1cb6110421f93d727ed1da63d78768945740445159174a19b3b6c1028eb4a197432c7a083ed1e61432e1f883ef205542ee076809ea063412c818834b2049317e9ab82cc813f027c2d28c5f0b8e3c6c84bc0eb1ee33fec7b846d38d5e1b4c7715059819603ca7f0c1b310dd3da629681f684f709ec13b829117613b2635791b90b7d38ae7158f689d4b042c5604b139d922d1243bca7314d609fc53246dd964a2c4c13f8b2c8bd714b4961409f82da317c36e8c750bd63f84752862f0a46157c04f851109ba41641d5848b10ee4d241248ed69d4b1b7417285eb18ea317c84b85771e3608cc2d780111aea0df47528cd6a12f1b742f58c5f01d63fea7f0c2eb18be2764044816d0bd61b7434a8ffb1e36097c15b82cc8bd70bac36e8c5f0bd63f8414190eb050e42460348a949fc317ac36e90911fc218bc82345eb98be1b748488e0705ca0bbc3098c7502da194c34a90970bd6070c261931927ea31ca2f5c9d1217603f499480eb21d64a5c12785a90b5a16bc9b482330abe457c00891d106fa174c6ba82a50a0217aa85dc593101d425e2968d4304be03ac7b850918dba31d40b685630112399c828837d06a240a27fdd0cb047e43327f0c6dd1d6e4a9a7b8cedd1f2a08f47fd4ea5a1d609141238ea49e370b941fa4eb79cce08447ca4ac98a560e7c2d84a97952e478a36ecfe102da317c32982e50cda0bac2c786dc901f2b2498846dd9e0a15c41bf83ab0dba4ca42d8852b19ad1b7634a89d9056e381c12785ad0196485496f8011101e35d42e982cd19ae184c75b8f710db93ade71882431c1e3846708834b1c2d38c67188e388dbb1b7412185eb0a02143477646dd98821b741528f1a8bd7090c0ec87130e321c7c3e78eb70bd60d441a69096a11315242a38c38a103022466b4fe198be0dfc2b8816d05ca48ac296927d1e0a3f0e66b8f9b9fc2437411c8c411c112a5e8e48a969d4b3a941a88eac95933e6c0f28ac89f3707948fc8b449c6338fc7198e091c3a1fcc7184f1b9f8e3e8c78d87f31f353ec676d9053204e3cf480d87f320953c667508f871f0a3c447cb87f31f2139267d88f1907d63f0a715cf711c9238aa83dc50b20a913fe28284ff1f8941e628085070a1a41ea0fcc52d03f140ce82a83f31e7d40be898850b0a1a40aa805cff5047e411a7ebd04907e63ce27b4cf691cca402c7174f699fae46947b44fd78422080c7eb501f820e0012808d17507d60fcc810500b842208147204fe58baa17ba7dfce671f0338bc11f8e4c9eaf39847e982031f1d317e1c38c5e9e1f40bc730834f20893c162918ef78a1e157a13dcc0304f62e3a764cb6b04fe2c6a72dc2cd05e610fa66bccd71cca396c1a58e5899af40cc1a78351203d319e7c182cc82db319c0b68cd7059202247584ebb9cc2408c1a6902e9d63) (ReplayFast.packedGroup 6 0x4eee301843327a14ede3238962a75b06bc43753a5888a3a12323c323064a190c32353a3891a4dda9c2c5af27094e8649c86350efa258a9c9c96326ee22629c2c3210646034c1d2537d863e0c947b190aba0d20fac7a44f6386420c947b1834b210a0fa47a84f63a1560fa47b1537b84424d7a741c6b326a539ae42e8017063e003c415807300ca38947358e6f07d2389a735c3e507c23882712c31f064a389474183ef1cd54dde0a69270a6e30c7c19090751cde0d3c82f536f907e09cc47a536786420c8c2c98595074a25ea9afc565241e33c2989c321064602e405d9312a6ab0c84192811d023e4c8286fc0d321bd4d4e91e876126971ef41c75321924a0bcc4c8531392f6437c47f4f7389b213942a685a09a7b4d2c5024bb38752016a564c49d080521de9378d7504d51ece34e845304f51cc61d5805a84df09bc02d83ab00f109be137805124de35d413580cb00f109be137807884f7177c1ed426f878209ec13788768a5f104c201426f84f6022417e826f0e6214bc74e426f83820bf413784b704f6014487287b3212e4324118822d087e106c271929d05ae34f243bc3b726811cc66b988770e62136474e487789c63a72398c731076e1642398c6bb0e6109be02890e50f662b2413d83c11ee621dc1d5834509c608c41da826f048608e45d985491efd3dce98983af07623dca989d313076e3dca989d0e500a20d14271823109b209ec3d983c107724d0417591ab8b22425a7b9cb6b04ea2c6a1aac6af0a860d527b3c54906a92b2613d856307624c4a13dc27b07564c4a13dc2c704f51b7623a81ad235509ee56483b700be0ed436e827a9d7343fc74ec3ab25392b2607683c110ee090c11c82471ee643949548f6704123dfa43bc87704024c8243bceb9041e3a7236ec8771592047415e86dc8ae715c42b9869ca6834d04994534d823a4b129a5c28916894d061d18089263148068af84f70aea4382898ca330506282283cc5710aea477a7d2c28305162daa7d1d29106261a723cec5fd023e1e7490044ffa0f213fc7d284fb1f454486046929aa22f44849d19130881b047c09b911708193fa67af83f321713dce7f48209041e3dca7f4cfc504023fa2999c49d08094cbe13590f1264b03f49ef531d8aea4c72990c2091d592a3e2eb829e84ab0954547531d9a6e08bc049826a9fbb047c3ce8fdca633032c13553118aea325a957c58d0d6e46527c1c60f1f054a3e1ce805aa21f06d4050910ea4db0fb488c5247876a01ca0f3c73b039a175c07c87c30d96079c14e51e58966491a8e0c2b903f544ee27284dd0ac11e561e4879482ff0a5454b40e58b063b2206fc0df02fe0392553c6a90eba1d7c3f587d7154b470430f4a9b85f204743854a878d4e04fc2378d3494b302ec92243d1a3ca04f495742d38cee0b4a12ac255058e2a9212ac25513ba2a1c55182e914b22a6c550920707a12a6e12a89dd150e2a8c14682e914b202840d483a7153602ec2ca80e1229a2312543c25513ba0ba452c81a907662a8489d87b7227209544ee82e914b20bac16e8aa7150e11d409e925ea45309cc05c80e0950743fc8b0425585720952398c6650d39095612a83d185d62a9a12ac2c507a22a0c53782c705ba05f45528a8714f617ec0ee825487a305f41628a7b04de29ba12ac637044209540c1818505aa0f4415640cd845a024c0664255844218dc12a87310e5e1d143a6928f0559337614085970d5e33748f552198d5e47ec8f55205835248628c2c59506f144ae27484e10ab5157627184db0ab91e963d2905ca187138c846c4db0ab5420e0e991849fcb0c0c36185a50d3916862d085d09be316749cd4d25880610e265eccbd1a4935de25984b5200532f66f88d77048632f26d7c50b1b5e3f926f8cdf1048a35da554c6990d120dfc2e847a5a11a0f9c84143c781f60fac2ea83c68f331b142e8467388ea06b4554444ba3d644ac901440f8ce619c41df840f08961e943cc50038a4e0d020aac48b24d905460aa81509003200432f4fff8cbe48a451b415182a2008a7d5c64308c11df60ab92048c8f122c22c46078c8e192c27b45258a4a181c27b456f82c61df423dc7b108f5022e25684a9011615bc1b24f19848635f2302c7ad0c0a3bca783c6bd0c0618c2041c4ad0952020a779c4a9094e3bca1e1c4a9095617541e14ef38cb611e23d6c4ad095215ac1af408381060d82302c7710f5914ce18086050d39016e02d85329dd7154c2a684f68daf1b5c12182371d95393e86181fc9c773ffc801834f1c9d38d67748ef306963c0a70acf071dea0d3c1a58e151b823baa152ce35054a3eaa299c533068938d671d8e33069638d2310c6211e314c3e305842aa6070c941e69066a5230b6494852ef8b4a43c494bd29704cd4b2e27184db0ac14b1e9b390f0a587099c87080d103f54ab600880cf03f643c22f0c3371835177e2f085df0d394a5e0678232a5274594293805500b643c2943c52903f549f610a8078a4c7085c8bf525f835202840b4525b8c8e4f8232ec63508d61972911c1a9244547a614781b523d148f60da8289061948c62ce81dd04b148ae287855aa43f1ac45dac1b9176917fe30085ff09ed485e18681850eba1be48fb5213836a496c8be520b8b2a16fa8f6c1b523d9482630184310c6147b68f680e2a4070a548f14fdd823e3f728fbc1af2525))) (q (q (ReplayFast.packedGroup 6 0x59c27a817d12ee030c49c863715a625bc44c85830dba0ed44b34133834e21ba061c02102ce13d40be897715a625bc351832506461df44b1889908de160c94687ff0f7a0ed46fb8966804313d40b380c30c8e0b8400e84ed0466477c34c80cb242a07041818021063e139c19081590346440499b82cb042a4202061d3b7097e0e0c27a889923ae259c25f938512b204fc23481ad0afe12b418f8321064a12ec3da87c10fda16344b785950d5e4f1c29c853f018641a46d3905f08920e5c19b87c50e16257c2f993e881871fb41ad835d08d206b425d87b90df2206c190832506a20d2c8428dcd070e06140618ef510de04cc0518c95063a1d9a3f6c469035a12ec3da87a30afe0c7c190832320ca41fc3f6834b0cf2427c9e385cb12dd475e1da8166897f059c1da84be98cb12045de44bf863e0c9425f8ac912b512fe25f84f51132059c06593ad013a259c1918325076e0e144b784590d5e475c4b144bf92ce13d444c8473035a059c89683b7091625bc4b184bf027e1edc89c886f02163192369c46309321b4c4b34ad3876e059a383c31f064602b4250839089eb007427684f505c608ca27ac16723be475426f84ed013e1644056909682cf1c1c27a8ad302ce4f4a458c0b1212d059e0b3846305d622c41d982e9117222b40db86a523421ee437c82c5111236f442e48b185d6059c9c293fd05d2227445c88b10d460b149fb8888983306bc60c53fd85d221729e9cad30e0e0ae49e953f7835e46c614980bb0b2a46c29e9c2e911214d6e15881fa95a71c1c27a93f715a530660318c1897bf12b44384ad382ce06a4231938501422f7c1d9935b15a623744c282850176038416e86e3129244e48e74ad38142056c00e800f016206a4231801700ea4f4c05d8ad300ce01944304ad39c1a2b4c14286a511d14f4e9e988d0a6b72f7c1d98167014206a4231938527fa4d6c4c688710d4a01941e9818315a54ff64c2887b279e02ec03280dd0dca1be409b535b83524d6c05d80a108c60c8c19286a51bee2b4c3db9139239e31ac03293f990f21df4435535b857e1b141d98935138e0e0c2d2919517c614dc9ad89ce97bf056c00e800f0162137c2768bdea7ef0bac38347038e0631aa9e7c321064a047408f916d925a42c617989a282cf059c42883b32162126441550b1a1620074007815b0162137c276865317bf164416e801d09da08cc84b416782ce21541748017003a13b4273800f01620b749778233212e19b46f691c082cf0ba441581ad08c61abc8d087b722721f845ef883b064a0c8c3be884d027e06b42318167256e45b25efc6af035a118c09e816717be45b642d849d108a042c4134bdf8b062f7a41bc83705e6212273ec6ab097113d638393cf057239f416e84ed058a13d497750b185d6216a837c31f064a42c485383e120dd39f69c2884310aa39f442b8db70d52150c84788450776329421788492792209a847c8550a86210c2ca84ad06420c94830833710920bcc41b85fb05f2150c3548017063e003c1908323064a01cc0d293150c721fa43e286330cae116442d82e1109a18f441d5061863e0c84192908f20c20f848434e7d90aa4e1442184df09ce0c841dd8ca508660b2c424916d104e20bc2af833700d2151c73e53cf8e0e0ba49e753f3a7e6270c35789c8a7e71aa435589bea7e327344c689cf110a1dcc4d653eb88624e4a9e7c707003a003c05893ce91b3236423488dc87fb0c7c19283fca7c7224417988a2a79f005c26f84ed063e003c19082c5225a0bac9e788890b22172c142807519ad4f3e175912d058a06a49e788e90afe137c2768323064a16441d988dd23b61b7446c863308b14f3e89682c5002e003c9e785cb00ea0a1418f832119ad4f4605092a0a79f0bac89684df09da16429d6c01d09da1a3c322823321c12ef619183251779470e2ca81e49fd73fac766823d1f0939ae735847708ea2652735c89f08e222b23d5ce6b113d1c1e41f91c30b4a4eb22e1c7ab0e0e170a9c9c60327a14ad619083250bf617e448e82f312bd46262998603123a257c09091890975470e9e783b312ce0c8c18f91c3107e4ad41c8801d001e02c49c982ef12ed4e4e9bb8963013a4e144ac81b701760c7c19286a508ce18d45698067119a2f8c4b98b7d0806256a95ac1b70afe16344bb86a527261edc3f093e311324ddc95a8962a7c711d49f153939bee29849c953e5a6ee258a8e1c38323854f8e0db86a523421edc89c8323064a497c86e86dd0276258c3198460a7af123424f896312b617a432e51c3907e4f3c1d98967036e4f5c250848d093e25dc4b1895b14c218d43dc86f90eea4f949f191c327d54f969eb93cf107e4f9403393eb97c623329f2c4a112ee0ecc4b3883f036e12344b18635093e256c9f1cb7d12e54f5e23193d6a3874e144ac8321064a1af48ca85372386257c179891d1b7a21ba9f0c46309754f5e44c883f279e0ecc4b381b7003a003c1918325016202849eb8be312e61aac8d087b72272450449c877d18d6258a9ebc83f002e003c466807527a7019c1428e0ca79f20fc9d6c96f051a4eb22e1c5c310dd120e241937692d325a44b953ad907e4eb4032886ea75b20fc9d6896ea78347344af53ada70a256405d93ad12ce06dc07186e70f7647aa9d6d38512b2165405d93ad01c61b8437487830fb64734462895f12e6) (ReplayFast.packedGroup 6 0x316e3558321064a186c62d8c958bf6059a58bc543125d23b6190832511da0bcc4814adf86420c942fc85fb27c52b4e2ce8d3092ef0ba40614973933e0bcc494496f85da030a4b4c6bf099905fe2ca817e92cf0bd417d80211215258e19b8ade92bf26c43be894892b708c484b427f8d6209fc2e049598b2a165c49cc985270a242a48ec0bb1089244e4cc8495116923d624f849d117123369c288fe9133165c4c4486f8406080472b483f8512028469a481ba01e402c7c747ff8ffe3b141218ff48fff08dc11e8ed68fdb066c34e47a18a1a4ef2369c6d31f3d1e0601088fe8e1b008445e46d39f520d2c7dc44f5863e0c8419287a50696429c1f390b686cb0c947d783e71f790016002878106c9113603984498da60c7c27a844909ce1c347cf844d048a41c2386c31f064239e2369c321063e39e436984f50892137c18f85591f3e091411b824320e24004774931105ca1bba369c31f09ea39b422486d3041a3e7a369c31f064213d482e84df09ce39e42af856107524e4c29f45c38d4a0f4a29fc8d7066e234227ac321063e11249a484f5069a091412193b3070e384a27ac31f064213d49a44539848a4eca27ac44906420c7c73c84df09ce13d42af82c91b6d13d62e582452115112618f83211d750ff67b682011c890e662cb859513164e14489435d863e0c940f2cf2520e63d841f490a882cf24d417989ac82670a248874119848e027406ec57f1ff5030e0618977276e008447a816712b203142ce811912ce04cc44c81ad094e037417d8321064a04fc23484bb0f6a1e0c56f86db066e045c4af83b7085a25bc301827512d1059e1d580dc826703741fe80c312ee059c01088f5018a167406189770232259c06e83b70e0e25bc2bf86af044209d4927825682330ed406ec0c312ee008447a82fb107e02e406e896f218a046404e81e5177a258c254835d12ce04cc44c81a9027e0e9c070870d12b21b8429f8783278104ce1ae89670232027406e896f107e030c4bb802111ea0b9c099921112710d76061897703ca2ef44b18119013a008406e90c512de23d441f80b9036e340407084690dc2226489e91510442059a0f2c119013a03744b7883f004223d423181e51a02259a08cc11900420374862883f018625dc47a8017003a13b4007823101422264437807305ce019449c82211c99046606189770232259c6328963004203748628323064a0d7476984451da90d7608c896703ca008406e90c51db10796061849712ed046608c883f004203744b781b711ea118c35791fb231d059e1738938823320fc0db802111ea03744b78597218a44b42bf81e481bb008447a883f0172030c4bb82fb06420c9435b81670232118c250848b092e22644b18967035204fc254835d075225649f087b50f761ef43c186db0dce0e6c1cc8117066e257c259842d0be61a3434a918912e61aac3e4844901420c7c19280dd069a3b9a1aec385023313d44ad80c312ee163441f8bbd225a0ecc4b1809d12ce0ea40db846512b20d7444c813f023113d606189770b1a20fc24e8bbd225a0ecc4b1809d12ce0ea40db895906ba226409f846902310d7604e883f018625dc01088f526de0b9c9af822112710c7619183251f55030e1ae84f5076e030c18e89670d4a14e2061c31d12ce030c44c846308ce4f9229cc83f036e46843dc86f90a720c744b3883f036e008447a86a506420c940b383a912b24a044af82f3123a45f4437453986ba13d62c1896e89734c5c3e4435d863a259c061889906ba4ddc4b184670d4a14e48d484b886bb059c18e89670d4a129c06188990a72008447a82fb06420c9427a93d712e60d743dc87b50df21f142e1895f05e624744378dbd059223322e1c5fd057a24721aec463063a259c352835d12de46840db83b7107d13d6231831d12ce1a9425fd3170ffd0d761ae802111ea165c061889904ea1b4a1aec31d12ce3f8418e8967018622649bb896308ce008447a859704ea3b2218ec02111ea04cc25f83b310de25bc351831d0afe0ed441f90c525061f6c3749220863b030c44c83b312de1a8c24c8133004223d489683b5013a20fc2c191fc826721bc0d7835c81870c744b380c303520d72061c133018625cc350853902ce008447a82fb256a0c744b385c3100e04f427a45c3895a0e9c4ac4133826614e4192832312721df44b1813f018625cc35092b5004223d417d81670952201c27ac4bf0e1614fc27a895e8a7f0c8419282f3123a0474437453986460c9431b93a0863b059c06189730d424ad401088f505f60c8c19284a7035a11d48d087b50f7a1f2493d93a082cf008447a85970b3a25bc1d48958818712fc06189670d4a059c18e896327d6257c01088f505f61e8427ac11f10dd12fe01088f50172031441f83fd8756256218ec16727d6257c061896708ea1a9401088f505f60c8419183250efa121449c845924e204f43478197074a2564062911f10dd059e061896712b6059c19283230efa24e409e886f02162c5a0b3c95b0186259c23a81ad02b6194c18f8321064a258c251816712be0bcc48e886f023a042c7a88f49069a466a0b3c475035a1a9470092572341030e9dd895f02ce256c23b831d12c6030c1aec3b5107d0c760b3895b2776257c19083a708fe2564437810b066e3d420b3c43509220ff2061c13f0352170c70040218042)) (q (ReplayFast.packedGroup 6 0x26049c283ab120e1c9442643bf894e0bdc1908325077e22a40d6813d22f61f043b18cc10042241c062887923fe2a6c4b943bf92de0a2c5da425ba7e60bdc1cc804306420c94254863d04b6050c4ca89590f8a1f243e8879f089626142da892d05e6268c1df8337081516d625493f312b20e640a187c50fd24f52225c3ab10a24e14485828112b2231212dd3f30732010c225870b0756096c2ca859712f623e460284650042073c8cf91730f7216d4556425ba7e60e640218321064a20cc12d85f98bf217ec990425b8c7a12a417b87c504b61ed444f8b1f12dd20ce9f9844b0e1620161cc80431b6e110422480ed2192150c1c1906e8e1718f425482f70732010c4228c0508ca05042fd870b0f8a1ed473e470b8b2a165c42193851065112e0a2863d09520bdc1cc8043036e47ac3da844b0bf22014385444b88960e62385c7c50b2a165c466897a889747ac3da84a90e16112c2fd87c50b2a165c4be93851205112e0db844b0e4a0084476470ba3d61f043da81b706420c9443288750f8a17cc21681170e1602e405d886690eb16542cb8867839e4e144764865a3d61ed40db85fb0f8a164c2ca859710ca112c0104865a3d61f040db8321064623e41d280b31536219242bc5950b3a243a424c321064a17e42fd8972906f0a342df478b8d4a467c8d3928c8733010c4cc835d07320f4e021844087330ecc02189991b6e0e644e783d3136e120c45a847708fe0c7c190878a87a70e644e780431b6e266418f832108d60f4c3c5d37d0f090f4e00b800f0986491c2244399874e262c24b8c651b6e27241cc8017001e0c8419283b50f1601cc49882f307a51e2e4408017063e003c19083b510ae01cc032878b1cde39ec1a58e8a8f170ed442b81af0176047417c8c65136e010c4cc846d116a0b9c4a881450f161114712482b813e4c6240bc5491579187630d861d0bf62c5a021c043063e0c94564481386420c942fc8c948e4b06dc90c471f86460c943e2927b0c6a257a26fc4f109be13b42738321064a17e42fd887505e6219a36cc6a526a517660dc86a5247e453a2ccc59d250115062a3912e8a33050c4b389590a86176a0f4c9c3028621ec9e783b710a206bc032900482870c8419285f90bf645b2021c0430a3207a4456831f064a050a28cc3b503d2005c0078073089210bc28c854110ba20ac451925d074e22722a0c31f064a1254201451983d20f7c18f83251226100a244c54321ed0f4e18f8321064a0f4c24483370a3215042ec806510aa166442b45d9863e0c84192888110fe16662a18639088a421a2a0c321064a39ec2228e768a3321344da88790ee626da244c4f109be13b418f84e706420c9443a89a91092269c4cf80650a864e9431c43d389e2137c27684e706460f4c19b8875135221244d380650a863a021e9c31f06420c8c73a4253876627320f4c04303d2271c1da885b07660e9c129842f27e107a602181e910f6270c1e988510a32242c1d58985018a1674244451987a62144350832106460c949c28021130a48dc25687590eb61f841db89bf12b214644d8877d090a11644a492710d1a49ec0ca842d0bf2268a28cc46f0b064a321e9d3cf07a612244ac89bf075226142ce890b004201949cf44898d42069c9e7896706420c8c1928489136212149388459027606543468633085a2cec4d144898d42069c9e7896706420c942548635027e06249b587c9125a17e485843d3817602e449c42538892005c26f84ed001e01cc1dc8591041703b486441e982b6007400781e9076a02c20f4c4df09da07a41d9859083d30c7c1918491072104d6191832527f1010e2a0804303d21e1c01080c308ea1a940d691a10f6a1d2c09a890705ba09344a241e988ea1a940d691a10f821d8c3db87e10c6a04fc0f480c31bf60f4c123866083d304fc23a86a5035a46843db913905ba497c23a86a5035a46843db87e10c6a198409f83d30f6a1d2c95b8241246620ec1db894c839f0c84192892105e625f20a0c321064a20da09ac31f064a12142014043863e0c94021814310b9010e18f83250086050c45a404380861be43dc93628087150418f8321064a010c1798143096e228c08f92c500be10fc224404383661a9418f83250806118c8d087b90fd6010c9a6849f1121010e0d986a5094e0c5418f83250e8a010c0a08253023a17ec944931525ba04d430d81cf01f213f4105851f008a00a488184030dda118c38f873b0f86468469f81e90f6a166493d4253863e0c944488143893e100a0a0c5d90bca186a021c745063e0c84192804301ef3d141a68f4e808706cc35284a707be0c5418f83250052100c23191a10f6a1f0402180f702261bb439d81410db205140a181e9102e018436541e98bf64a24547861a82830c5419183250efa122444a8813112205046c792dc80871e8c231802907be0c8c19291ad0db21df4244889515be224493d861f25122a6c96e82530a3203e4021820b03d2044c37887248db30c7c190832512524c541a7835120b5150668088f506460c942a0813f027a26ec3be89548a8322140d989cf0d56340423191a10f721fac3a286f907be0c7c19083250db2041c7ef8d31080e0bcc49a9289269a4c542a08c5b0bae0d3c1a885ef20b630f43ef4d31896e10fa36cc1b30d56118c36c4d01863e0c94201416786420c9408f811d02cd) (q (ReplayFast.packedGroup 6 0x216c1ae82f3126a45f4442435d84b6094c021831f06420c944d68437066e1e921adc253096e096c1c989cd100a0eea12dc2530732096c1ad85e9131a0d744e3435b86b6096c129831f07520f4c6db83bf89ea41ca1aed3850732245c1d583a910b627342a18cdc86b7096c129801d07320c8c192898d127a2614350877d08e239f44c083158f6e18d42da425b84a600741cc8323064a0ecc1d389891b6e263449e85430bd21df485b89810986428a129c01d0732010c1918325081624fc4cd877d0d42264c254863504b6094c4bd938507560ea447f8845132e0a042cb85430f95094e1cc804313361a841928323003a24fc3be89930c6a094c021825b064a0c8c00e893f0efa264c254840b07320ecc1da8997108a16542a187cb052a0a043c042538086007449f825305c6227a129c043064a0c8c00e893f0efa264c254839913361a844ca84671cfa1ed431a840b04b61f143db91390f46056c8a584a304a5096e17a82fb0f01094e02183250646007449f877d13260d6c233881f07320c5418f83210b360e5482f90930bce17943e189d5046b1d9c88241e98bf632120c3c31f06460c94832909b07ce42820b3c3232142130c84e414186420c944a182f31231008614582750042030c17088f0803b00740218321064a073c1d982f3076a050425c88728283050400e816709320ed41908325039e0bcc1d984f109da0b3c2418651095e0e6412986a10c6e0bdc2f481e90042030c17e86c7074e36dc847851910121a742f9861d0fde1fa437e87c5030e47dc5ef41e98c6e07a40da81b1104d07a62f486a106163ffc3ae846b0fd621249ec41678732094c35081670086227c56f81e9018621740d88d1527b107a60b3830500422234021889f002e0c7c273832503d222440fe8f2303ba0b1444441e982ce010c44f835d06420c94179843c803b07a40b3839904a622b4021889f077e008400e82cf09da08d42f4831f064a096c806900707d23cb212dc1670732094c4568043113e0efc0108221111907a6021825b26ee109c0f48994884f096c9bb82530086109c4c98467265625da213c39904a61a8431b85e908e2109a12dc4630732094c350863705ee010c25f840b132a129c12d44bf891a0e6412984bf03d116d63f0865e8a33215c44c88f8897f118c31b85e90d42109e25f865e877f18dc0dc8b7c83d3094c1cc85e90d4218dc4d884a9077e07a44df43bf8bd21a8428c425b84b625ec98b87610f9216742da88fe84b74e141d583a911fe21144cb91eb0b2e46420e7c3b5039d094e0a0816711724e8c0a0816711720e641df89c71376109c129891704b616742cb898d075a273212dc1450952096c40982f7100e1d54913425390264e14010898d04a61d6418581b11109094e254825b05ee1f142ca8252877f05044dd84a902ce22e412d83991026010c4cd82f70d56119473e87b50f821f141df87630b6b1d9401043bf877e245a12dc323064a18cc31e87211375059e0218141073204f412d899b02ce271c8c38884877f16742cb898d075227320b3c3990282096c1df8167084f1aa412943bf86460c94319863d279626ea0b3c14104b6059c1d3898c82cf050412d82530282096c0b383b510b5059e25683990282096c40982f70b2a04f40d480bb22b2059c442425b82b60bdc1cc804306420c8c19286370d42096c2318e6b08de11dc1da83b31326102c422899724e211641d38195032e1a344bd931326ce10b425687c9279a264212dc25b008621cc12d840b07321a8431b813d05ee010c0d39355077e23fc213897b0b6a0eac05c88448b6b43cc1d38994884f12b456943bf80864d540d39385004225ec9959237095a26543b08189076a247212dc3990d4218dc0ad84f102820b3c276831f064a17a432f86730ffa1fdc3f5874b04b645dc17882fd060a00841df847f0d8e194430d8a2b0be6022434e43bf849a242a12dc31f064a42b20a0c64704b60ed40a081cf8086005c007843d0899050612d82f7077e18f40e783b31b6e125c0a284a907320c84192840705e6109c0a084b98732010c4228997124a122635484888283005c007807307260bdc25c8855211e05042a180c309bf17ec51244b9817606bc032844b125e126e08e926522f9112e18f8321064a150c31c8e7107c23a12213c4a9073221fc26f88270d5216542a1828d0f95073e12d83b5084e0e9c1cc8043113a210c24d83b3087a21c44c484070d52150c87b81ce884f0efc12d839900860c7c213897b08da125c1d989891b6e150c7b19074884f0e9c12d440b8732010c19083250bf10efe1cc83bf136a1aa4021899304b60c8419283b5092e0e9c4268db71302150c8308337133e0bcc49490f710f10efe1d9825b8732096c1df89b10d560ea44c0840b076e2132205c38f0f6a1f0489e8763247a0084483822104e633c21dfc25b059e010c00e84ed0b1a109c1df8145076e0bbc42883990d5a010c4ca88ad08da20fa1dfc58d00860efc2058043113e11a4167932b008600742768427804208d4220881a88171634383884505da3a0c06143bf88ca0bac99580c284b70e64021832106460c949f9825b132e26fc4da8c0508ca269c1df859326560084487859d13120e940ce8441084d0efe1908325180a269c179892f0bf618f4253846505ee12e212dd3f30086096c4c989b1077e) (ReplayFast.packedGroup 6 0x74c14580eb0b1a2432190c2d311e60c84144828b06b620c2190c321121224541b2890505a60d74246814d11e61a9c192830d0ec21ef418f817903760e3c4184321922a0d4c190436586ba245418f84e109de13a40e9836508ce11ac48488fb07662a2c48685911222156c2c185431b950d9648a82d311e60c946448583121a0ecc8b9890886bb2454169888b05e203141ae890905a623cc3538905027e11bc41f832086bb0b4c479888b122a0bc4062890508de0d742bf878a86bb0c7c0e9909686b70edc486431f801a006c1ad80b105a60c7c479435b85de0b4c47980ad10620a2404e89150d4e48f43b086e906a624242b288f707520b4c47986a7106248f43b087bd23d624321a9c32505a623cc1d983a7121a23dc2c1817e864b0b4c47981b110c50c861da883085a70b1c48882b911d6218c17582e9122a222c1a9832111f50aae16982aa86432444190847508de242448283b507660e9c59a8831121a23dc3b9890086430c8416288ba86470ecc484432186420ae4475432185ba23bc48886a1034e0c84034924a864318dc09e86f50dee1d2c89c87e1246605a41208660818b055c062431f876a242499e8862863b06fc24a8178862b0cdc3c18797073619f499a425b88264982129c579195d082e34a86870c61073e300853480eb00f403a4187801e19243268eea826b11b423b8473189103160e9864f05b5030e0d581a91079010e5ab8ac5167e1e1c5ae401d8256183c9d38dd6802f1ac4670400f803a005c007401d8592007200bc01704ea0a1c145870c802f00741648043001e0a0c061801c801f007400b831f001e0c8403b84490c5e335a061c2c70185010e0218017030e139c0fd88e511820314417801d10c204748fb81af0df21ee409a88dd27760eb446b853f0f3904d625b938b241a12ec47480c308c60bb45de88d9111103168c588bd0772003c00b80770892218408e83b111a203142ce84ad05f2007446e92c503664e6c9c586f50df2483446b88e90db61ee4061843105da04ec25d88d3063a04d2021c043076e21fc03488e4830f0af400e40438086061c430404380d2010a0d2c75f060d061e033882682cf14dc66b414380e6335a0a0c28b19c104e614581b1179103de05082211d79010e032882e80430d44804401d864a0c8c00e877d027200840d281b307321aac07b8043063e059c44f8adf026a12f43dc87eb0c361104792401d8272050c00e82ef112904e61cc81a50d56008400e8043027224fc8ce8021003a047408f814082730c94191877d030e04e40d28043132611a4995413987320694355802101ee010c09c805f088211220c3c1870285069607b81430c8e26c4010801d1292010c4ca839905ce22b40d286ad15d5069607b8143003a25240c3c2e1018504d609a846508e622a209ac8ad08da26c2010c13502ce03dc43d8143030e16346db81a5089203b40a1858d0c8e0074021831f064238d41c18b8b0042090c4cb8b1306ca3e820d2c0f707a5061e07b80430882082c2244167826a03dc0a1801d0732010c191848f07560b9c38383b7127e25244a2894d127a15fc9f984651dc6150c2ca92d8826b03dc0218017001e110422640f7828600740218017001e03dc439886b026a0b9c1da8497076621746db846d00e63d8c9b840f7876a050c24b83b3039e005c007807301ee0c8419282f3028631941cc80431b6e12e40b382e70f56042c0c389b510aa11b40328e26830f0c7c19085430c720f847a54167803a0e644a68167107503de0a1801d0732010c00b800f076a125c1d98db700e603dc173893f129a20ec435816780ca112a07bc1cf002e003c0a183b500e60ecc6db849706420c94179801d0732010c18f87ab01ee21cc09a887f08da18e207bc4b9063e0c841928e25021603da0a1c3150286271c1cc8321064a073c1d982f3110a0ed44e689350912216a0a1c253003a050c1df8477086e059c0a183b30906096c1cc8321064a26d40e7859505e6069449441678732096c25686a10c6a094c2f4814308d6102c241865d0fee0f9c0b383950f8a17ec0c390b306ba109a0c3c39904a617a40a1846b09060e0c59141438906094c1cc85e90d420c5412d84ad003a0c8419183251292259c0a1877d136211ac32e835b0fee1c7c1ca818707064292241c31504a600741918325077e11ac4af83bf04a611ac32b8477073217a4350825b095a00741d98db7086e21244da85950a8637f42ed443786460c943be848311290efe12983990bd20efc00b831f001e0c841d983b51b6e01cc3c284c30891109e1cc8323064a0ecc2618db7162e428a205cde7098637ca1f3c31f06420c943d284c321250efe12983990bd21a8418a801d06460c944a481430efa26c431a865f0ffa1fac9ec435d86420c94179804308790d6e849838321310c561cc86ab06b60d7412984711cfa1edc3f083150cee197a18ac321064a0c54179839904a60d742388e7d0f721fac1ad86ab096e010c18f86190a6e10ec1df43158732094c1ae801d062a24640f4886a862b0e64129835d08e239f43dc87eb062a17ec9ec4315864a0c8c3be892906b60e64355835d04a611c418a8e7c86bb0d6c1cc8253064a0c8c00e89550efa26ec2328e7d0f721fac62d435b8732094c2f48325064600744aa877d1376119473e87b90df212dc190835b076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ba12cc01f12ae25d41738937044242ec67883590e5e123c3a692b112c1077600f81d103ba09640db86a517c2255c48d8f830b32257212cc01f03a225944c1892b0d4e3e0c85e89a10ec21e244b141dd803e0bec0ee896513061a9c256859d22b642f43b087590eb61ba43c4913d0fc21ea45df8cf10972017c46d82a7128e0c840628633135e09043e2928d088e0962153c1d124f617ec4e08559043907765f081b7003e255c0ee8937018a258453091db0f6a1eec89e86e719e209042b241dd803e167415486a5036e129c05c82fb03a2074c3998971059223240ee84b91f963f3416882a68e67007c2ce82a90d4a129c17d85fb100e1cdc540472585d20efa385c27f003e214c38588af04e61c94174896a8e4b2f844de470b90a609fc4de89870e164f444e5872517c225aa392c01f05c2252c390c0a126f51c2e429848d84e6007a13fc01f04fe0ecc429848d04e6272c42988af0352007c38589b3018a252c31b813d0142489c8c192288e17214c457801f017204fc31a846f0e1625ac35386808e17007c16e894b0142489c8998752891b0ecc429827f115e06a44c3801f04e6028491486e1227a33c411082e5129509fe1d98853130e0ba44b5848d013a09fa246c01f0766214c139887d002a138427781d3001a425c2c882e7129601cc11080651c99050e04e801f0286214c4c3827304fe25ac16f894b044233c439a86e910fa06bc914427f803e02e413991e104fa1a9c37089cb227a0b9c67882211295050e04e801f04ea1c2c0a182e7091a09fc35887d122b644f44208a8110711236173801f04ea255c49b848d0442123c1ac90ba8287007c04e870b04ea1c8405c924512ae25d435181428e43007c2cb827510b2043e41e8583021d1c2e00f82df05da1c2c42c871f98be20e2385c2ed05be1c1c0d7870a8e1b317c4a3470b803e220c62f88688e0f007c91492110dd2254c3ed8dfe891b007c41e8961028a24da0a6c48d029a19ca380c50f0b211bde02c8d468deb11bc86e46db85162a5a340c0a10512478233bc0990af608c2339c1bb23451986258848b1fc61a7232fc0c9004514ae29591ba801f003c900465d801e3dca32bc00f24e5181e00786068a4b003c29245a1801e16820a8c00f02a1191e00791928153003c0544639801e493208ac00f0229187600790cc8bff003c2ff461b801e3baa30cc00f1495052600781488b4f003c2d34615801e36ea2fec00f1b2917e60078a8c815f003c05745f7801e457a2f3c00f219d179600791468bb7003c89f45c3801e44d2091c00f0245049e00781268b6b003c8684023801e008a27bc00f09ed166e2a18bd285571d743ac87450e960aaa29fc53f218d155e12182451ddd14fe12182451e19146607c85d70f5d141640a881d150e208227ac1b121a506660cc87ec89e306b49d544ed835a170a1f3c1ff07cd139e14a90ae897f1a9c85e427f8b2e09fa25ec5fb102d121e3218486897702ec8f444b984f248c2213c557084d128e3598b1e892b190c9d844838a1249b223fc1b5240511ce2578fe488db1acc7b8444d890a496a225cde9003d11260489290886f003c127801f20cd109e2bb861482d71a940b5440f8a0a16121cccf7507323f2a0a2c1452545102e00a81d1001a2da21f3c01503a200340388e2a854f1cd43998189054e1a021e9c937027a225a1dfc01f04e209cc41e43b1875216421cdc3b108ea0e6a1d8c8a708ce22aa1cdc46f135d0aa631986350c6e198a12cc759227a1d8417d80b9036a096415481888733080c1cac0711c990de67c2807110dd0d961d689ca84ef09dc0d5922c85a7224c0508838803f0b4c0e881d325be007a1aec5450b8102ce00d81d3001a22c200fc2d30166007c1dd81d103a644421a9c6a724790c9605d91ec864711d48b9432183a6378200bc1b1002d05fe03380691049050e2ca8a5912ea21b42c18ab0824306d40bf40b381a616bc841401f85a607440e993691eba49bc88882650d2a17dc0908143093200546ba868f165e0674059868709e6007c270800d0e860c841ed90db06a601cc21e8323070e18bc0e9815f19ad0c8e270839105de4f7a0a1c1d306e20dcc84b412185a63d7434a85f703a60744132818f032e02cc3478687222249bc9b484f3003e0054270801b09de0034191812106d611fc22e84cd07b2104c1b6843327b602240a1412185a64da47ae81d124de074c88882650166063c34a85f7064606740cb868f09e6007c00a832508be0f6c1a981211082214c41a9185108d04861698f5d03a60744132818f064a00549b4926f22221a3c0cb925508be02cc34a85f706460b6c2c9835d09560d940d48379123e25e449d897f05f217f4090813d08da18f4207915886f313cc00f83db06f2249c491846d0f350d9644d8379111d0d7616993691eba074493781d322220994059818f0d2a17dc19183250d1e065c00a819d09e6007c22f83db06a6263c45089a5133a11b41ae828d01423b621aec2d326d2006c00680b086b71384277859086a71a549f64325870a074c1c1909686471a1c38083218b26005427081d1001a10d421793db00e638ac10e88d5119e0de445f431f8afe425a169c32111160b4c479831f12120ed441880a10646243452c83a711ed0c8e191831f863e0c941698bc911e50c861778320863f0c8418f82d311e6) (ReplayFast.packedGroup 6 0x7fc225801f03a603dc059c01f0172006c0ad800d016200140ff844b03a20b4c952880b04063ad2051c00503fe112c00f8761014602e40ee8307126d028e3b08753000a07fc225801f107a028c41c4005803e0464059885905d60b94177883d107220a40d5813d077e00143a987610147472c91340058e0a007c09780bd01820614059811910b20bac1df82ef10520b9441c813d044220f40d5801b001a02c440880e30392074c15d8307106a1d6c155872905320a6c0028e9f02d20594765824b006a46bc40640058166046442c82e510720bbc414813d003e0bac41e81ab077e0c1c3ac874b244e18ec958884b01c60aec41a812f030a0aac14c80bd01820884408810f072607240e980a3000a0d9c7f8412f8166046442c82eb077e0bbc41482e5107204f400f8221107a06ac07182fb03ba0aec1838825106a1d6408e913d031219fc12b40b3891a007c05c80e3021e006c00680b305d60b9417780b1028604bc449822102fe42f43ac913d0e96095c9588679114e489c09d8df482ff0bbc35682c9116504be07180b305d60b94177801b001a02c40a1812f091a0c1c3b080a1003e1ba413e4143825e123400f80b905f607440e983d3112e24dc050822103ba326c75f8eb303120a8c15d891a825f06d40d488968167046405981b5035225d417488b681670464246810f09c213bc0a18953018a0b8c16e80b3137222dc09f80a1095225d400f80b905f605fc40583070ec21c140c48165025e220a0bfc9b9116e0284371913918d60eb44e2414382321234071810f02fe04f445b82e912ea12340a1810e82ff007c05c81dd02fe129c33d89c524ce0d920bfc01f05f606240bf82bb1265077600f82210e6a1d4c12b8679244d05fe08e888282870e9c5f089c48233038c08c82c5077d0466087801f07520e9c0a18853109e165c08c81b90b062a5a0a1c65302fe06dc0da81a9028607720bfc01f0172194c27084ef03a605fc4de86a50b22096445782e912d60a9c8ad425981424a7a0bfc4e109de194c2c886a3003e074c2c182a723f9038e087801f105a02e4225825911ce217c0d7817f01c61ba41d487db1bfe238212cc44b105a007c00d81d3001a0b9417788c3016203dc443417f82fe20b4032885e83bb06bc43641678c864e62059c5910165050e15489bc824b1abc2e0410f821e077425b8cfc8233007c41e827f105237dc3dd87d71bfd043e12c8119003e043c0ee8281024a165c0a18897116e160c8ba41438232007c08781dd050216cc00a84e109de13a40e9800d0b22425c0a1838100e60d140b342a9803e271445582df0e19096608c81dd04b20b7c0ee8015001a01cc2d9801f09c213a4154855f07ce239c62f88c2855313840e884e9043a0b2c2ad42598b66138400d84ef03a6003405891aa8233007c08780b903ba0a04092824f0b66291408c82fd05da0b8435d88ab1136224c25781450442229c85d91510c8612041ac87350d3a329422c8789082a47344504119803e043c05c81dd0502165c0e9825912ae45d408c9244854f027484b4259821e0774092825909ce225a12cc653003e077414084e704b1043e09281dd0b66007c4148841109e043c42c82ed05ce4fec12c8839044205ec85d86330c7a0d64597884a821f16cc13f93fb021d09fe00f82df0e3d043e00f8597021d04960ee827f024a21044278839027a007c2cb827518be088442c8cf10d721cbc89e874d0fa20b5433886330c7a16fc425857f0679049613f81dd035204940508706824b077413f82a705521aec00a84e9068a0bf40d4801f01720a0412785b3148a165c27980a1240a48a44a3893b0dc21ba425787830fb647344628941129e124c30184330d3a190c09242a9803e481449b42a7803e02e4358868084ff077413f82a7003e02e4050924505ca0b744ba42a782b616cc00f801b03a6003442c82e101624fec41e80dd22dd09fe06281dd04fe007c0ee8597050202e4935427f8d46007c425863508de160c3e98dfe83bb007c15482a703ba1c2c13f832107360b4444b827317c10b460db801f05a209cc05092290dce1eec3af8df7061e25d449b86450cc50e6e00f80b9128e22ac4b280a1018a06a43409229135e1a7c35386e3027e271489c864527ce05a2190c2a9054e077413f801f0642251c45580a1018a0b840d49229135e2714371813f0736102e89c925e8643006c0ee800d0162007c15482a703a606dc190889304e6031417088a7116e03748ed4321836e007c16880a124521b9c3dd8df706420bac4a94321818a0b844dc42d1836e007c050870324510aa615381dd04fe20a44278839018a212c23482dd077e45cc41e42a783ba1c2c00d81d3001a02c4153844b01d6172c20542a78036077400680b104fe007c19082d105520a9c455844784421d4412642a7803e088400f8cf1054e1cd2190c1dd04fe007c4148841109e06b409e822119e21cd439787bd0e9a489c33884c085a3077413f801f05a2260c455822103520284678920f24510b4600f80b90036077400680b105a20c8444d89570d661a02190c01f04424d7c67880a1227a477444b42d1803e0bac1548721116d0aa600f81d301ee226a0eec2e903b90a9e352934a83bb1c94385827f03ba213c5f0883c83bb007c0ee825917c227144c182e7128e088485d8cf106b21cbc247874d2562)) (q (ReplayFast.packedGroup 6 0xf7c6438c7b09fa17541c08c6106fe0db46418afd18f103de07a81db021a011c1ea851a81eb03d4097837f01ed04666778cb902c6069207bc11901ee03d46bb8cde8287142c6d8413588c6101208cc0f501ee0464097c03308c61014086c4af0966043208cccfb00661a2434884630cde12cc25884b519de0fe467f865b0232178461f411999d211146728377028503de07b8d331a0634bc28181cd023205840978d1d1aca341c5598d1b06321484387876d0482441464983771a2d04be6998161039a34bc09a812e82c3175c6894135896612d428b85210682346a097c31b023234cc28187c325f904662b5856d1a3a359468340f781ee141c2858e0481ef03dc70282451b0903de07a803308c612bc25980f7077a04341ff40f781ee315c6a7410f8bae001207bc0f50066118c25784b301ee1014086c62f087d03de344869108c619bc07b82011afe043440685d704920e04654410d840235ac01a823f0fc61bc43ef873b0cb6080c0e5803307be03e42eb9241022636a40f181e102c2043c365807d0219043e2598319081a26aa086c4b1096a1f0c57885670ad60dac6ad40f7806600d40ec87190f9e03dc32d8ddb07f2379207bc03307be17bc2eb8d99048a35aa07ac04701ee03d434c81a104d6043c08c810d025e04d468b8c9318c61fcc6894135848632aa097c04700660f7c09a410d81ea068434c826b021e046402380f700660f7c097810d026b343c6b88205220d04be34c868925d5043607a80470412068434c826b021e00cc23186910d1212d41c3866f021a34bc2db865b16e6087469080ed264e1efa086c0f503421a64135810f0232011c1c384af096a0eec0768245021a320a08cc381008e03dc01983df0232343c651820518c6058c45280f91ad50466554804708c6064c0cd811918c6058c0bc824306fe118c34886890cde34bc2db865b161d0466231869103421a2425784b3032612d41bf83bb0cde331c07985b70cb635cc6218c23066e32c2087cd851a66090c11b8ccb1ace09149558e04821b0d446da40a593ea27bc23389f0810f150c2a38acc8103021c3d040338d121a4423180810cde0dc40194081825e02940408afa814b12bc2588135014a11942358b0a814b12c42578135160a11c457f4033806602941f8817e814b33fc1f7837f1b7100ce2bf812f095e12c425a808115f6163401980a515ee2bbc57c8595021a0bac72d40a5825e020457d858d0afe12bc25984b1096a029423481ad184e303c61786af0b2a1b6c72d82e117b60bdc09e810f072e47fc54f410f8d5e471c25884b5181e165435786990b7216fc41b851b04ea28e40ed9319173d02962bf812f01022bec257858d186612d42578c110b2a0bac5f9828b23f100ce097808115f616342bf8699034212bc25984a5096212d46e88c5d00660bac1728af7182230b46148c3317e62f7409f8595051633040d586b10c7a0f445cc87610eb205ec10f87790f8a2e8422784090231020609784af0962020457a8af6810312bc258847508de30b2019c58d0afe12c425a803308d206b46078c2f0b2a0e1c65a816318c614dc9e340338b1a15fc09784af096212d457c8aef070e0dfc65a8da1090600cc3b786df03ae029404082e1021e396a0ebc5950d5e474c89b883683ab02ec2ca858322ad05fe0bf8cee839314248cb8e98825f3444097417f99fe0f8c1f68ce919ee336a097c17f025e184c0ad81a59bd634846c983f10a1600d407c85d7260d05fe174815b1bd633bc6908d9307e2142c01a80f90226229437681ff0e760b34150829c82d328e42388a46828705a40a18d651ac6362c69741439b0e09240a14169998e324c65b823f088a32720a1cd1d088a347a097cc8d0c5e33ba08cc26d03b6146a087c28b17c104360dc86da81ef13f42808d3281c7126454440dd8362289a062c6a52439030e2c3858b09ed02f6258809f0d6a190c337869d016716242c785fe814700ec8df407185fa1b142ef401b82e601ea006c0fb07d20f12002c50907da196c36a87f88003030c03880b300020b7443440018146043c27084ef03a6000404e83b1212d0006006801f044601c40618005017a09e405180c501ba000400d400d800a007c05e827903fe00540e8800d06f23f3200dc0710186001400f80bd04f2006c0068e9301620b8c43440dd80e2030c002801f017a09e400d800d10d20b8c0588ede800303e4002801f017a09e400d81c903a200342eb829f0e7a1cfc37880dd016205dc0ad810d000207541f88f9081bb3a8475a81d703be1c42062c81910460314171850480e3030c002801f017a09e40ff801503a2074c006806300e2393472b8e2f1c82088c0eb823f047a077c7338e0d1cd2387c1bd851906363972061c005003e02f413c81ff002a074c00680c304420e52061c01f04f2074c06182032331030e00f81d103a608847e540bd8166028c42c800503fe112c00f801b03a600341108839018a0b8c16e884b105202c441e863508de037413b40b3800a07fc225801503a2074c0068398814700140ff844b014600140ff801f002a07440e9800d05ca0bbc05e8892814700140ff815b05d60b9422580c3014604f41e988390166030637381a4814700140ff801f002a07440e9800d05ca112c0518839017b08841cc40a385d60b9405186e90036056c00680b1000a) (ReplayFast.packedGroup 6 0x17c19d8073007a133c1a583bb09924c8c0c98179072227ac19b8fdd082a29041448bfa8b87116c044808d0076191c00980a900e5166651a828d1815116e16480a9043a07ac0ed845a8aaf110486444cf8aae4a12054c2c90152022498c81ef03d634a2054c00f043a02a489283810e620f72054c2c9015112368d9805b02bd02a6054821d03da032c007824f003e02248ef8381031603cc4ec924303864324220843f07f60fe4082848d04520bc47f187310859123619680228153003c1cc82c901510e668e890eb06a2155c8fa915c8153087400783dd00b607ac29081ed0b860ebc93081db0196093c00f8303011a03bc054800f07310f76152824509490e66224808d06060e640c9848d070a0f721ccc6c90cd60b941ee8399087d0f7620283dd0b3209147f49070873311042678403082e4f0c1cc451b870a1012246c441087e10541c2840289032abc50c8c4e87bb146c5e18bf704aa31bc5f9438987e60fc483b400f858a003a06ece3504861b4a007c00f01ba12341c6838881bb0b24007821501121784172800f042a022413385750b221374937826b01a243fc1a29319222e0cec039800b0bc20b640ce818f2686017c18182bb05c603744f5859d0bf6047409b86fd0fde0e0c1b883bb08be17f434284c9085610141ee84808bfb445c04481930c2213342178415224e0a9c9ec810b15d9003e16282c9001d14868d9805b0a41126624c82431c6e3ee41a88f9e8b87097c2d78d750a430a9411b8020801f0dfc10e81eb03b6003c22dd1170676116c2ce8e1925ba047451887470dfa47da007c08923be093c00f821d03de032c18183870082148433286690b1e003c8f285c324c239e2290d0790b220eac29085e580b639e22f0d31d04cd0e2610a838904ce0b9498e45dfa3660eea2e1c0cb049e007c181858f076a003c8f2843e8b7f006409645bb9efe08e475645b98ffe3aac11c8f7a8b3b286c1468bc68b333e7c78b83ef1f6d116e144828b08b50e2628986ef21b20e248708197031e05e416d8dec8ae705fc21e812d03ae100a2b6c41d087d14ce127801f060608cc093852a8a630b640c9452f85ae025469b452b85ae05fa06ec2890516037450e4521819603cc0e18383248607b4127801f0882100c5c2802304521d0228dc28b26f1145e332866903251416313862d032513ce058801109df0ea41a244e596ee09cc50d42ed813e4f7a02cc05905d9138613f8591013e115a267c441170a100a25cc09301a9106e1a1929d08361fd40bf44b58d161a6c2e844b38a5e10fa258caab022512be0938da2894b42549968e73069639fa010ce3b094a008472844a586960d3472944999e061f1c774416b96722c745658b6b02d62dca249c5350b85123e298935a88af115c2c8433b891e0a2c19d448f93b60a3454a448d85920222241c0130c8d12060f2912688e3014402d887688bb04b40bf445ba4a6287222bc5ff0341113e01e923a88974fbc2fe442987de441a206d10925511026884929a87d3072c0fe43e780a22afa1f0cb2516822c546f88b3c87ab2e4c13a8c0887a7170c337436986d23e5a017cf8b1f223e340178ea0877f413481d8edd005e40fa1dcc15108b90ec633281e08737181c22c439982b205fa00ac21b002908ee122823b1ef90e5e5e29034872b3e447fb823f20990e4e3178563077210fa1bdc50b22450de61228ef8866f425c19b916286d710a474882471e390da676f824920a90d9e7888e9306cb092479f4363a086196c8244359813e0bc219bcab91aad0c8639d80fe8333115c0cc4015802a01e218dc60708bd0bee3218158825f0bfc0c38192805f03ec0b1802f025e1bb40894015a57a00f41db8f1b0a22157c1bf8381002a013c009865709c600444ad42f784923b520a9c36908b5053e0a9814f00450bb6211925885c31af42ac919485a71aac0db80671ecd0b46287901085570a74106820f1d1d0aa635c84970999015e02b805302fd00362ea800c854f0a9c1548f5907da3d12154c3e107c63d32153c5bb1ec90a8e17e82b1055e09e414fc09502fd0a767cb9053042239a214dc25f142101c676d8ecf06a20d2c7068fcf1da100ce0198070853300cc37b40a38066028a140c0330a5509fe019857284fb00cc3d9427b806609ea13cc0331f4509de01990e8819b00cc066426d806646e212bc033258d092e01985de844700cc4ef42098066393a102c0330a65078e0198d4483c300cc6ea41df80661c8a0eec033101d075e01992be839b00cc8b541cb8066459a0d2c0332181068e019862a834300cc2f2419b806644a20c9c0330d3905fe01981a282c304f431b8800828700cc2ef931a826b00cc37b8344806700cc09a814302c2331c1228c9282c3050c09a8243048e34ba0a1c1350066343c6af8ca2806700cc1c28cbc826b00cc1c18cbc825f1dc43c6836282330edc03c40f7815a3542023cd4b1b2d00ce07b8047006637ac1bf865b1bc900ce01980f7026903d6294855e808f00cc23180f7080a0cac196812f01ea0f7c67780350232498c0238deb1b26050c3f2871d1b2e1f9c63e81ff19a90466309803308c603dc2028381023104be07b8d20821b35a41b540f781ea00cc23184af096612c407b821509a6013c21f816d08060f7427282bd03f503de07a81db021a011c28d803301ee0fe41a784cf0066))) (q (q (ReplayFast.packedGroup 6 0x54c021916305e202b492183b504de43940b682331bba0a6c32384e309d600f48b480dd0722127c6c082f30871010e00783a30196010c343826b05ae0c0c0ee8399857a0abc36481c302fd077600783a300860774065868704d6435416c81530606141486482b5870203b41ee41dd876a1b22021c2e305b20b5c1158153049e007c18182b50086170c0c982bd0111010e0a9822b04520b5c16c82b5001e0e8c127801f060610ec2ff819304be17dc2f18631076a07741b5804301e205b421381cd16f5010e715839909060fe499880431d4a29aa0eec0cb049e007c1818381015603bc07681dd07b910ee00782cc856b003c1d180cb060603f40c9826b098e081430782b502fe070c9ae843b271d15ce5b38acb07ae2dc2263c00f0746032c07e826b060613640fd8057059a003c1d180fd060614149c7449987063292146c9d3051a29ca241cfa5168907b60e581fa82a707b417582dd1a6e033c9978011001e054c24144298a1a10a20a9c3a903da0bac16e8d37019e4cbc02d86c504be0ecc1bf838300224c44297800f06060b1c15c848f03f6064c8a9815327860372241c2eb21fe47020f6c575001e093c00f830303da0b94334858d0cca163c69b83a305da004498e81930396170c0fd41ed89064cbc06581ed001e01e2241c00f03da01e412e852f060603c41db817f21fe4cda198cee51dda0d3c70741ed8aea003c127801f060607b499780cb019e09841d192910b1617340c985c30bfe0b320f6c37f07060e1c2978575001e0c0c12e825f09060e8c1d983a900b6182415280dd04861a0428581ed0a0a0b6494882f10022056c70a83f10662083c1068e168663441c45280f91dc107b60f682cd087e1104171833105e5120e12f825d001e0c0c1da83b70756490c02d82f101ba0b6428286c9059a0e26158819283db071c16682af02fd046e08d8f7680e73a9c11c8f78801f0b1400781ed00e644448da80530712349c0754389801e07b4039848d222108ee11d83f107de41f41228fa6847708ec1c490be88fb0fbc153441f854e0fcc85641ed801e16340f6431d9c1608dc2dd93951c1107b60078073236a07b4178818f032e0e1c31541ed801e01cc8da819703da465434182da83db003c039911103de46d40cb824f003e0b6c32480c2818b192427b4073801e4abc062800f0b4a01cc15f87990aea0c749778d3703de07b4884431d85ba01ca185c007090507b6694918a83bf479430584f6825b1a8437a4073801e04b48ca86c30b4a2f8c34c80c503fe093c00f910903be47442ab83df03da49bc8789343031e0344057807306d614fc6f68025007a13f4267910706521d9c3c690c9099e155c21f84070f2a00346ab839107ee3ecc1238ea883db003c8ca86c30b4a2f8c2ab83df23a203140ff81ed00e600f427f84cf06960ea4883805b2291077e2d283031a4e448431e8173039904b6164869903be003c06291091a6e0b8c29783030766071c0e68073007a04b4062852f0606442469b82e3001e16941d981c7039a01cc01e9291087e17341c1819303d3105420141df818a1a648848d3705c6003c2d292910a5e0c0c1d981df038e0734007858b0666169489080dd0606085493785cd0c19050e171807a825b0e0c20240c5843a003c164812d0616465434286c3018a050c1c090c9087e0fec1fc8d9d176610b20f2c065152505de5178a1b146631bc4ed4143801e087412e82c5025a0bbc062830b232a1b0c1648303028610140bb90c8828710fc1cc81770c7a05cc201841702fd0316007830b232a1b0c341869f025a0b8c8b182ef05920b1410e825d03d607bc10f8303088243240bb863d02e6117c0bf811707021a641ee841f03ca050c1448bf317f2031412a4143828607a40d889dc86170dfc09682e3262214bc16482ef0aea34dc004830b063a4ce400785a5060610fc2e6849f08060f241e58465882a19440c943318d160f241e586508617087400787a7093206fc0bc83ad098617920f4c14306161d643a581e9148647cc51141e9a65605a60b4846508ce28fa0a1ca2f1452286c51989db03d228d2096c2c9058a087412e81ed03d607bc007824f003e0c0c34c8143232a1a1434186c30d6e071c6f6822b04520b5c0bf847d025a13dc28a8331070214cc967412d8bc6075c1e5812c88fb4654361844121920e041d4805b07b9050e1bf869b070e14bc34c82c9043a09740f681eb001e169418180410d3a1b4c36184730ae61014200847d098e050c210817e8ae7132c261842f0ae51b4e16482c5049e007c18181c70da61014200866d03ae37b411480228da714bc181817f0aea10fc20b8533080608a488a469d870e0b2400783b30933110424c469b8cca0b646f64699876e003a348c24b08051a2e20a85cd0325193632684f68d13458c1c846819df63bc41a68e1a8cff0eac6ab86628cf7092c0eb83d88ce319ac0c94663893a0e42262c175098a071a31ec2d702de0bc22ccc59905120a2c528463b87e60fc4836462b870605e2306c281068918263048f4b1c520d347a946098c120d441a58e228c1338841a78f428bfb0b6c17290d88b87183430484f6801f0b14007445b9e561dfa007c2c9001d0cde3ec81cd157d02a67af82451e2d003e00785c301d6474405491170112116c181821524de4d0c135818f019e034494890c90a86) (ReplayFast.packedGroup 6 0x354407581bd85ba08b20afc01b0292035402f800f058a0aec8e882250a7e057c9668617076a1ddc08e826282ef15e418e415f8516150c1ea4149803603b400d803b001e35440479109157e0bf43ec81cc8237007c138896a81bb193c9c340d5801e035406b4073851a046c1a5807281ab003c06e86650cda19a406a82e5245e0dfc36b828d09fa02240ff811b069605242dc407380e608dc1218ec282930ed421f844101460f7c2018193220e104c68c40dd858a0d6c00d80d501ba05241c182a481bb0d6c06a801b05e20bfc30c815f0a2603c407483b507060eac889817f01ba10fc95d844082bf1bbc2fe40f785be094413882c281ab03b400d40a3887e07a422040618076023c05140338b1e16242e1401b803600cc25a80f70002003c0bb86bd0cba17442d1823913ce0184075815f24aa001c008808f09e606f406a4061801e00cc9ee834900c2004492a4239803600cc35e85d10b3e1a3c07b80010cba003c10e8239269e0044118815e82ef003c07b801b006602243cc89e70ba21b0c10e81db0752016c1ee838121d6064499889e705760f3c03281768473087415a81fc8067006c2c6800f01ee08e44f382c700650e3600885be86d7106421f40338472022400d800f01ee279c2c383b3070e0dfc1c1836b0b721b1417e82dd088210fc20183c9006611921b5c01b001e03dc11c89e70b0e49fa198c17f05670acc0c9411b823608dc1218ec0863b0b6411742398036162c11c42e784960f62146c5bb046e090c7634239843a0e1c1bf801b0b8e17340ed857d01ee000400785870752016c7cd92a9045e004416c81cb0326170c0fe4191a77e0a24912414d8322067c07940f7876e006e007801b01ee2852010c14d0ca1006e1d580210036070407989d90042006c17e800f05d60b7406680eb047243fc02a402187020082128cbb115b62eb41eb8bb681ab0a641a380d50bb5082614c83468043006c007802104a1015e003808f00ad008600d82eb004105ae02b81f4804303dc00d809d05fa003c05380ad015608247158021076a0eac88e84af051a04ec173816b04ea2aec58d84ed16410b9e16e801a841303dc00783c10041054e21f881a81ef0b1400dc01b001e0aec994401b801e03dc994821d25ea08e400d82e50da1006e0078d5101ee062c994821d25ea08e400d80f30386054c33b81db04120bc4164837f06fa43ac8e88675069e0b9c185c2431f590826007932901ee0822152c1bb02f10826007821d25ea0a94121824681ef03dc0079329043a0aec00792f500420e340af809105ca08b2010c00f054a0f7411b92ab004103de00793290576003c6a89329043a0e1c0ed857d013a4bd40af83dd0cee1124657863d09c6082407b838b0386117c16482e785be120499882c285bf0a2c13a82df07aa2e3c1eb8b8c85bf0a2c13a8ad485874e041ea42b583b615f415882c30112064a151c425048a4e0a14dc6670ce1006e979818f00350a3607780e702fd0a1e364853082a74bcc0c592430376006e91a84e30411003e007801b02a60a1c8ea8078850f003c0a9801b051a0a1c03c428d801e054c00d83a323be4b7c343868f01120af40d24287a3be4b7c04485ad058234a20a9c15305d60a6c00d800f0746477c96f852d050e0a320a9c1530537006c888828d2366016c143c521071a08e618e8243047216ec039834f1c59054e00d828702a60a3413382c701110a3600d848c82a7003c143801b0572054a143c01b001e0e8c8ef92df264a1232102c5c3032507ee69e8283050a28ba0f6c1530d761994181826721c2014c0f64153a1fe4c94961415180a607ea021c0110615006e0078043003605f403c401b80860ae4021801b224a054c007820502a1091e1988e1106a225b2102c043224a003c0a986c1232a0c0c03090d5219249bc9a183bb038a10cc14c834282a302243cc84d123a243ac2a48543051a01ee0328a068037010c0a984490036081416080890f3207c41c0815124de034c18882a2803711240218153003649bc102807b01a209843cc838102a3010c0a9830307760f74363860c80f7006c02182dd179d006e0218153001e0c0c12e90d5040a006c01f83dc803701ec00d8150840b05f4021415185be05bc64b817f09c64c2a021c00f00860a1c03c4043808616940a881f102a6091c1d4820500c3474403090ea850f0edc02142478086054c2d2800f1aba05440f8838107520f74102c34303bb016c7c14151801e010c0a991950d7a0b32030c1dd069e4dfc1228ea68087010c00783a30196054c03082e7015a12848b1924307224af40278a4880c3003c1d18043076a032c0a9821f049e007c1029163013e09ac03081f102a20eac02d82bd048e4af43318556848f0e8c1da818b03ba125414341dd8486091c8e8925121d505461d1809f22c60ed410f809d089202ac0ee828702a21252143c29b05160a1c5988ac1168645c4241429b85360a0c6008ae918120f5c6014061801e0e8c0658043040a027c135815324360ad41d189d921aa0ed48e883dd21d60df410984830a7e3f8c27e80610cde1ad41664061a19214fc87590d50ca64a44004807d002207ec26c90db07be0fe4216836b1c0e10fc30993310be229ac56088cb118e1f94030901e856b435415a83a2853715cc241420585ca010a0eec6b50409010e00783a30196)) (q (ReplayFast.packedGroup 6 0x130c11d4061859a07c4046848f00c102367c183b3087d00fe047803f011a206c007855d01af0b7464b408d81ae00fc044808d06220bf4047801f0286015c24782791035050e007808f259600fc06b82dd25dd035e007808f2596031e657881a80c30c0c224825d032611cc35b8ad10c7a095a01fc01f011e279c1818089011a01841d1800f018e007c047800f2596279c1818089011a01841d1926f22224bbc949803f02bd01863ec8060819f033c144828514d5033e00f89db0506274a063c52922fe054c288817302de0642047c2c9011e03ac06b8089001e085c13580cf252203440a1926f22ca086c0638263060602a428884c904d9050e864808f858a035c044800f042e099c224808f2686031c00f833b222e0c0c13185372186325c01f84c30992064c0f0826d06e617cc26e845f144a19bc2cc82bb0d4218442ce842f082a43dc89390fd145900fe01f8142811f007c04480d7001e023c10b826b24de03440079165044d098e00f80d7001e085c93780c70775041693783ba81af031c00f80d6818f003c10d80c681ef0fcc228408f8606023a063c3b3018e003c2ac801f01ee098c10b90f12686110421f819d000249e421b93030209098e86480f7801e15640638303042e444413183810112003c22485cf070a03da131c00f018e085c937854f21e2015411341918606003c0af929324c2173c06991b302fe1124211819282a7007c058803f003e003c131815e818f003c10d83b3003e031c16283ce818f054c8758065001e156416282bb003e064426b80c7267a4ee20a9c01f02a608de1c0823682a70b140a94263875213cc003916484431a8487b4153801e173c00f85590aaa153c1e78263054601941d9801f079e135c0448001001e14dc0c881530d564d8c99e87b90f6a28343f5874b262a286c180860f018a064c5108607044247cc5164263801e173c044844925d2064c2f983b3018f007c1e784d7001e14dc0c881b31d45007e007801f076e031c287814d041a4ca41818262841b143c17e86c10c4a09fc106859084c741e42c88669041b19940f0855e829b143c54191790cd24d0417e820c818f098c00f80c7001e05341db80fd060609bc07590e504e34a4413b90c8829b09bc00780eb04c60edc00f932902ee0bf415a40c784de031c06583b7003e003c07e826b0a52157c28887310151031e137814d04c60edc00f800f265207040798625018e03ac1a4827884c70edc00f8262841b09c45414181841a0602103c20d040e3dba137c00f003e09bc14683b7058603f418191df0892068a161c0890aba477c04688fc851b09bc0be83b704de007c007828d01fa477a146c01f04de0edc146800f0606112415ac0fd03450a36065830301124d0416691df0562112431e8399032509d617e809104e90a2e33285c5032509d69ee827884e30ec48b0426f803e0edc99482c704c7158c00740fd81fa4fd2128c6a90c3d091635586a118a1078e284850d175e3f2208dc2db0c92193207bc0a30325007e162801e8153046c875401f801e086c07b800f0152143c1db801f029a091483c85910cd219940f081e304d9091607b814d001e02a428783b7003e091412185510c4618a413f84f7186a115a122c3b7015203dc00782450aa20534007850f003e0eac22584570aea16e2122c3b701ee053400780a90487143c91590ff0cd2199413641e38bfe138207bc387015302a40078297015203dc1da92ce815303b4054800f0c5e078a11ccc4b08ea119c58041e3815203dc97c40a981ee003c054855103c5089e1c0815e83c70e041d5834102bf14e49a440a98112029c07b83b703fe003c861815f23be325c16783850151057e00790c304620ed40a940f7801e086c0af80f7015a06ec1db801f001e27640c5814d01e60ed40f180cb018e02bc22080eb084e05dc13b415f81ee02b486440f782be003c31780f72191057e07b83b7003e003c044815f13b2062c0a690c9076a089c22080eb21d608e4288867f02360bc436484190a6108e6220800f2186156c2928527142e046a0afc21b001d03de0af800f0c5e0ed4044815f014e02ac04e83b7001e03bc073838506e608e407b931923be14cc0f7908c847311049e1879508b2190c178422788824f0c3ca848521da0bc20afc2c902bd066e63a81a082bf02ac053800f076e007c093815f0ab6136c04480ef01ce066c29991de8337136c657900e82bf149c98740c585fe064c0cd80c4815302a40af90b91f76415c1bd822581f2089a0afc2451f323ef40af8fb681ff03fc3c892e082bf03e42eb880d21c62a3a08dc4cf069a0c2c267834d06f2310206acb850209006e2e5800f8036035403c801b01da006c06a800f00f101ce29580cc801f01cc06a801b001e4394075822d076e0b74994407381aa006c137800f21ca4aa403940d58036035408d815f044a12d40474237813a02140474225870e057a047c03b011e442419b41e98bfe18c20afc15f2192057c08d801b001e10342dc415f8236035400d800f02be03ac0f48be30ba21b0c3cc800f0236064426b801b00be0f3c21f933d258208547c184e483d344241a4415f8036046c007837f081a01cc06a82c907660e0c1d48cc90826100c22041498d6e339a039c0eb06fe01ca08dc3b701a9007e00f827502350356164800f02be006c884814901aa) (q (ReplayFast.packedGroup 6 0xb3415082b4834b43940e68021212e06940dec1bd0599073603c817d059a073c01e800f0399073e0b690e507fa191c34a828a839b008408c85630a2a01e40d283b500f20ff421f84411f0607cc398801d05e60f2c2fb84f723be15ec1c841a5854210ea0d0cb3f26622d5a012d2d50bda175480b4021801e008408c80250a1e01e4176855f0c0243fc0acc0eb0a2d009603c90e506fe008430982bd02b2194c35a809f205e069498c92a9198606840e78051070601dc865802506521dac3e785f105650686010837f00f2056415e86b5034a439404f93192552330c7e981cd1716189c64c858f0341073674e8078834b01e40d2826882b3008415e807901e203a40b690e506fe046487f8eb9076a0e0c1b8916902b24aa469b93190cea0b8c8188a5b0d0e4b9c15e82c700be14bc21390cb039a045c90484f51cb505663098cc31fde432c0ac834b1da208f47c441c989ba16420accf93204e414c80d85d70391008608c8563001e0082043c087161a1524565402180f20ed4010807903f20dfc1c190e502da110421f82fd05ba0ba420193c3082e056419d41f98232008403c82eb06fe3ae45c541138bee09aa038c5470a862d22010c00f004201e413f82cd1f064be2010c2cd060201e413f82b103f20b34158830102322a0c87f91f120f216441da84dd0d923a7401083b509a640bc16682af056246cc8ef8cd5274e0094865807120620f540b1829707aa0ca48aa811288a33e5c75087f31f0909a6969804f2516032c134427f8232158c13f83b500f110ee817845084ff0b34150811900f20ad4158827f013e10ea15ad3410c423e3c8249019056a3ce213fc6c906020a8413f859109f2144c00784519f1e412480c8f3920463f5c01a9309248107e604f8516804307e40c982d90041112e2eb8f8488770c04172851705624d0498e8b94847312dc11c412f8d7a04ba216c53f06d10e560078394872f003c1cb4425801e2fb2211c00f19e90bb61db82ec88431aa42cd441f9eba195a148c6b1052110760078cd0881b003c8c6440187fa179a122c6a90489030e06183b700010ff69b480008397076c0e543dd801e488a1ebc6a91781095e18182568523151c1484113822603e47f543d59e223ca411e8e92879f3e1c81482491d9d0d9e0078366876341b483983f11e8d0e661f2847d20d502fe5088011017d049e03785b5024e075c2164207840e398c7ea82031f210de6856841f21550176093841300b90d6e0eb827a867703c4074817e83bf077c0c943378c3a068a198c6bd0cb9081e1038e47040238e218ec3fd1ead069687281a50c8a34da0a7c639029d0c2e0ed81f7039715f40e542819b460c2a104c28104110c2e1e08a690681048e7f683511c99026e0ca809b02450b0632782c085ff152c3f342df823a13d20e6c1cd08b9008601082f085b713dc161c60b0a690b0622f846107ee0f6215ac03517210ace76f8f97047a3ff2151cf6b1cb10a5e0078cc280d700ac035401d803a10fa145ccd50515053e0a782f0851b0374178428ba1ca048c15b41ed801e07b2142c579045d0a0e04282831ac234aa141c2410492341213cc579032508ee35e86310d2e08ea13ac22d071a0332139cb6f04e32f845a5423b8d7a18c4783823a84df003c64f8d7b0492342a131c07721ca073416b822c84771a341114227844e0c040bb82d70661089e180822f019a15e415941fb9d121b3c85a41f186a2399a0f6c0fd205106460078fbe8303003c1cb8bfd01fa0d347c0415f883a10842004153a55a08ba0a6cf931f120d2c7c34143805e3c42075d2e701d503f60078bea81d7003c6a992b3193d035e0078b94819f00dc78840a981fe4082046cecd0492407201fc50720f5007e7c28f8d01fe3e5a00dce571cd203fc72f400f801e007c01f801b011a28541d1814d01520b042e281ec8153023400f801b001e00fc0a683a30d822854181850f000215d437785ff0515023e1728d36811b003c00d803f011a0bf41658242811b023400d800f007e007c6a883030486085c317826704ca4c940c782a90bbd023600d800f007e4b9c044c2c90485006e00d803e80c30674873826a80af025499f403f811e007c000800f007e015c0308089011a03ac31282c101fa0c0c13c8009002200649438656811b01840448057060600fc047800f0b4a153407582c1255a09c2044c08f001e158c01f80eb00c2015c047800f25960b7415c823325de14a49564061807e003c14b808f059a00fc00f800f00f243ac02b83a3019e14dc0328069226227f451285f300c245fc28880a925264cc41d681fa80af00fc02b80eb011e007c50a800f13ce0bf40bb90c90b9209da02bc03f01d6003c00f808f13ce4b2c93f403f811e003c01f80570c5e206c00f800f060611240d185a5058e0e8a02bc03f001e023c00f89e70c4a18bc13a881a807f00fc007808f011a022406b82670622007c17e805705724a1a098c0651411035e01f800f011e4b2c06b408d807e0bf4047801f001e0c44046805723dd023600f800f011e01e450a803f259632bc1518181011a01949ce853708b604c41d98a051d4617ec877408d803e299413989d280c34a54878403f807e023c00f808913ce033c1d1800f00f214dc030911123660a8c22d917f00ca01a4288913113fa27fc3569331279207ec501842f1402) (ReplayFast.packedGroup 6 0x7c0409013015240aa190c4410722100c9e18d57212d03261db83b509de085c28889e904da4c6424740c7876a110421f849d08060f34209865e800f03241da80ab0036085c1db8381070a44ac8618c75000e4c6422080c6819302ac00d821703fe0edc1c080e701de0ed41c2912b0192003c7c78fd70102408a17bc6690cca14e2143cae50a9508ae16484b32721006e00d83ab06fe08740fdc05b03c503261649391087e100c20984170191078e0078cd6838742d42a08f02819303240bf401b858a0874398800f03c6006a01fc60318e5006e86481ff043a0b2400d90590386032c9218e07076e4e4421f83df001e425c216836704be00fc9478419082607ec14382f083f7194c14d81df805e0efc6d782f6807f097c21f80cb248627640e883b726ba00fc17886c904560b640ef403f85ca12747f1916317520e4200dc3b5043a134416482bb1c0e0edc2b982cf05ca1b24007909723a210b401f817707d2072c00882311b8a13ac0c9861103f6101c0ff9391082a0f7c00f801b03b20d3c389902d064240522b9c6d1212d07ee72a81fa800f03bc0738385080a100c0eb8006814f3f5c26190ca800f039c0538023000e4be21b5c50506d5108e2118f3084ff19bc7f1827e8a8309247dc42fba2ca3aea145c5070a8101c603882fb051515768448d788aa307b40c883510849078e1c08cd6829f078c8a240c98192053a2a5c9f315cd11562f5819288473cf41a88e1e821b003c75d410388d2108a04bc103012e115408645418a823f142818fc68a83140427e84fb1f9100fe01f8f9509f63e4a22ccab922c608cc32584588a7f150c55343e18a7e2f841f0453f96362d7c5958df1169d0bee2a4854705f50a2e5f0828a88cf28b4517846714690a8e1518f6b1c660804721453d999a3e4a0f5c1eb24dd14e62c481de825b2fdc5fc8a2917e204b45714533836206d44ee4267a36a054413345318622071a274c4a7095612b460b44b984ba12e21eac00f07a90f3e00783ce83ab1a8c0ea4259801e0962089c3fd02250b0e357854084df16ac1614245896e0912075c0eb04dd0cc6274833084c315dc130441b85760082106c001076e2382028c05108350176165820c800f001c02e452f8a6608c2160c6b50cc102f624580bc82af055c160416982d214f47aa80a1181e30c49508c2c88c311845848b1108ce2c0a296ce971e120fac77e446188c211d42348c4c87bb2d345628a0116b22d6c05d85950d520f721ebc6ab07ad0986130923485f7313c5f08c0880eb1a1417d404f809e01d2295cf3920920fc482141f5a1aa437c0fa45258baa175c80b446ba07a3cec1f5904e82d305a4235452184360082286c00b276907e620b841503f113fe1648020895f1a14257925889e740dc8db8e6888cb119476744ef86261b22200cf830501034e8d9840081a3469406880d30685139687a904a8803100402d84d927511386217927685570aac7e387391c7d11ae2358a3a88c3118462944dd96ea2db423a8acc88d729342358a4283d310d435f81e889af00b401b8e1c87af0f5c26044d189a20f02269ca7d00c62c6a200d1b300b61004885826489a30aec97a4437981e28e45f88121185d0e9621b90e0867f3e4482582111cc509462a185bd25ca09420fac3c103ea3da402983a4848b091435286af18a90b0e19f82c2899f2be457189ed02422bba263cbf9187630540908a3e896b4b445b944a18942478a1ebc54507ad12be346869503bd12868e485bc839b1a8c0e642fb8d1a1a5434b81de82d707dc0e5864503b615f40fb81f502d6072c008801305f5124e57b80a114750e8626a858484b306dc12c4135874204d2247c177212d0a7e049829e891b363438b448580164c7a241cd3b2459103e1f6865b081d045608a911a84fb105413e4481995e19dc1c8447d80ca29aa239c4310d2249da232cedb06a23832207c40f0ff101561db81810752149c02a428393fa4cc45024279a5d209e464b40c38586030a02ad37522ca01546aa828304c5026e0ce809a881f4434207446188de311a02cc0590749117629383a483f307e40bf445b801e46f222bc0a114a910ee2e590c887330edc6aa84ee86f30b740be92e286b7144407a43499cce0c0671782491c190bf60078e6685af06c48f140338066145a15ac46f14850ace00785830b790a9e03389e2839313ac0e4428ba5ae2db213fcc75092509a62c18c0682eb165c2ca8ad682e305d40b8817e80433574010426382e605bc0bf4227967e2f845ab420586f20a9c1f8839882db05b453541198706100a038c071023107e60cc835a839b450c8a6920a82db4cc453840718a9201c4604411980e22d1a046c301040901de8d9916321bd00f627184db0abd008600780791fa605b4046803d0bf2335403b90e50042013484b826f1bba0b5c19d408d8232184c01081cd0c5e3f5c8178367085a0f3c882876b0f9e4b540468f84839b43947e98119004213fc28a81cd2191073e0289254839b184c84b8367085a09bc1e7929107e64414282876b06921f3c6ac85f6837b1a343418630834b1a3c2f185a68233003c08c90e5039a00840d282b9037a425a0d2c07921ca0b340d281c3099203a484b8349044d0696872843f0c1e3e0c9b2878f212d04660d2803d00f2073401080f102320bf41319096823304642b1803d19aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ed203ac3e307e23c52038c07500e21bbc047809f0cd219942ba805725ce074c17b808d071a0cea03ad2e700ea074c03886ef05da0b9469b801106fe0c54086407180ea01c2079c38701e501d61da800f0202049c09b825f060615d40e9858f00ea145a093c101105604da080c1370aea1c04377851302020e0c1d584e5019611c4818410188c643fc2ba8701026e032c18183dd0afe0e1c1d5810101a211c402d8345082644940038e2b2632292455c89d10456164c36d82388203118c37785130aea1c0409b80cb0606074c0ba822919ae008407886190b6a049c0bf810108061c520bac13707ba05f4178412781e2032c18181d3045218642da812706760404692413787ba15d410f857f07c24b9c38086ef21fe08c491786770a26004404a83830cea0ed41d5834503f6017c9b6833b022e003c818823914b64f1409b8af3161605d456c841d0e5a33c209bd3c5034e04dc37d86f90fae1d742de82d70a862ffc165846083f715d437785130e024b9c0fd800719ae070499443e185ca48ba03ac0750bfe10fa1eec57500ae0e0c33943cd843e0f421d1c2c5004108261f58208862b163c2c484af0a2d0b7e0ff802085b7115c4e942b5801e3d02154d02501023e4211cc23918890a0623a82b484df4f6c22e855a842f003c10b4261806e4bb20e4c093039108ae1db8a6b168e2d1459e81b3238507de1c6829e83971a3434281cb03ed089e17582cc843308540104209805208446d741738432008209ac173026a098a0fdc57525564e5a0fac5970d25036e0da80da839f1da419441c9a52209840c941a58d8a46520cec61b037901660ce805880e3003c0384195a1aa078a038c50f0a2646f4289850f0756444c0384179a4de4a4a0b6c295028105a614a853f08fd055e3b383288297175c07c84b0828306bc03286ad242e47b2096c0bb22860c54370411982321abc2fa411996d61aa45b640d78b2e1ac40a040a787e60202044c3b30881007e1c380eb06fe007c2e58d8901120b442b182c70c5e0e8c75d4089803e172c044401f870e028c00f8001014e33ac06b927d00f20b249c8843f04de163c2c4807509ee145c1e581a481af007c05380a301ae33aa053c0a3003e0dfc053814b24fa01e488481ff058a4e4493783df255204641c18d510259052e053801f01af01e4884821524de4aa406b41198752029e051801f06fe00041dd838306e2161c2c585cd0b8e13fc053927d087e1104201869102d9029e03c9109014e0b8c69b80d6814f10146f68675001e3f5c0b4904281470e1c051801f06fe046488484cb098605e403c814b1a6e07fc05340a3803e0dfc051811900f207fc88484c305ca34dc053c00f014e04b61ea8297023702042288f9081470ecc00f8119074e0dc40e4837f00f20b14164850d098615fc00780a7023637b433a80a2823710bc27081571bd904661d383b3003e0dfc08c801f00f2085488482a9031e1d2400f837f09320ecc6a8858f00020e9c5c581cf05ee332208cd0ff253a01c60078b8a80670ea40fd401f870e00cc03883a9003d043e18884c480e300cc08d811907760e0c1b8837f00e20b14087407186fe0dc41c183bb03ea0ae415e83a300e23ec208cc03306fe0e9c0fd40c3a036395c1088f848067046c01985cd0b8e0464164837f07664e4421f838304561a4406141198066046c0968e2b0232003c1bf8cd707060ea486582270806104c068828107c104662e382c705ba110421f931d06fe3f0c209811882db104c16d412d876600ca087c22b21be043a019c21d0065028e21b84c7025a133a019c11b00660eec1c1837f24de28540ca80a3073e335a051ca150146432c28281771c560a5c0b682830102019471840a38146319c21f4195a4de28541638441087e100c2098cd68067046c2bf84cb099200cc34a85930d1e003c1bf80a71c560b7c0ca8435167e2d642998a96832b0b3463382b7032a082466b42df86fe15c4007857f058e0ba417590ff074e0f742d8842f01a2335a019c11b00020b7c1e68f8306fe00cc1d190ff074e0d0466b42df9c56046c26183cd07460b3421a837f05bd0f36715857f058e0ba417582dd21fe4c742f0837f074e285405383dd085e0d047e142dfa1962c9c5378b3f1402019416f4321847a39320fbc2b103ed04b6096846f0c6a120a0e1cea11c1a084476d411b86fe116a087cd5119ad031e4ec80f30196033200ec007079a0ae41f483ab076a0edc08d9329018e01c482281c3003a043a08dc9d903160eac1da82b9000e0edc06583fd0802490c158805b03e60c8428a811b013e0b9414d868923bd046e17886c902360b641c44321801e070e1db83b500e20c849a381c288034d5c98c43e9876a0edc1c28381001e043e0388f931e7a406c8289053204e412c01a810e879b001c16681c102fa0b741e689d9019a425a1e6c007059a0e041bc8550878340cc814438985621152190c3b7087e01c40e142179f2241341248ed883e349bc2d783888193151c62a40c787821002054d02b1cd20d44829401f80b60dfc0f1401b83e240a2003c2c50592006c1db8243000e432400d800713b2007c0548041076e44ac1da82170882031c3318099212d02a61da83b70a220df42ad8fe30a4e2ea4864401f8036001c1d583b5019243240ff8441087e0f7c2038321093e0fdc17882cf001e) (ReplayFast.packedGroup 6 0x1f42b38233059e4a64653410182da052c6568cb3197e143c2e58383220a32ec3b3876b0ee21ec404581011936194c377414b82da12a4253814b1b3e04e61c191051b9204e43b5416d87e605661f883831b55052e0418509022d020e25484a70706020c2b78daa8273058c23d412b87e6045e041877b2231040625484a708f103d61f683f319e5032e0078d828187003c06180cb058e2e22065c04f141e29ec0d783070ec21ba4065806522860e9c5cb40cb97c22e82061cba5009e283c0618b9714f606bc07a8ba30d5246c40b68b1901962e2207ac3b3174a29ec0278a0f00ca2e8407a92c116320aec5bc40c381860ea45d18ba50a862e840278a0f0d560e3c3dd87d70f721fac3ba81b714f61104032835506ae0cd40808489173a375c5bc4101809e283c2a186ab18b210842ea800f0566479c0e885bc81eb2e945d0804f141e0b4c19a84bd16f2152403381b70d5629ec22090f91bae2e72061c0c3075a2e8a061c04f141e030c5c480f51632019c14985b30ac62e942a182df1cc903d65d280cb809e283c15f8b79091229ea061c04f141e2e940b68a7a809f030c02780cb076a0edc5ac8a6f02722d5a065c3b7009e003c1da80cb01cb2f8461940cb809e0ed406581b903622a82065c04f001e478c3af87d70ec21ef41da84a305220eac60840c38186013c1da80e501960c14003806f043203b4078931904ca16a40388359045214bc21c90c881cb0b8c0dd80cb01ca0994039800f179e4d0c08b924300be0a941da846322e613d455040e58196086498040c3801e030c5f0804e81870ed45d0409b8f7a128a03ac3b70a42001c2b1404f876a01d40278255058e0edc5fa8bf30366003c1d58be70b2a1a4c2a382c9167d023e00780e480eb095403a817d058a2c641db8ba30a8a1aa41758ba70136023c5d083af05720b745cb8b79170612b42ca9358813705f41758ba7076e160c5d1408f83662c641db83d7174501d63098255076e2fd4354854300ea0aec5e193150fde1ef49b183b517e501d612a83b7167e158c03483b508823a1c20d82cc809f2fdc0be8ba4803311ac0808f3707c60ad2004c4970d720dfc33786410702023c0278019076a000400481e9044e00041e98c751fc619bc04d81ef00e9026e000821d089e09fa004c49706fe1ae400c8c751fc619bc1c090db00124a440ac408f8d72125c00c83b500020e041bf866f1fc631d41e982e50c8218fc294811300eb05dc0ac404f857a125c00c83b3074e0e041b6837f0d7219bc7f18c75076a00041e9804f0576158a027c3b50002125c35c82bd009e06340958da3099a10f429a832d03e605dc04d404f856e07cc2474019801e163c24b851107661ae4337864518ea059c19584f905de0bac1da8653011e0e04319804f212e4a4400c827b00e9013e0278b5916662b1459f83cd212d013e07a82ed009e381c0e1829d067e058c0a580c2811f0aec0cf4075820201d41b2808e833f1364288858f0656003c0cf849718ea0cbc1da82ef212e12146aa83a503fa2afc10e419f83fe125c35c866f0c8a31d47f181670ca611240bb9291033e458c00c826b04f60854703842d06ce077c080c46b07ca0fc48204085810a040200ec08500390166042805883ef02140fb4135810a04d214fc085053d001e04280068147021405141f1810a07c2063c085018d0d160428388867b02141b54275810a09d20fcc08503f107ee04281fa8473021411c42e7810a0b9a0b8c08502e1098e0428262866f021419b433b810a0cea14dc0850535090e0428242866702142824051810a01420bac08502e902f604280bc8533021414c427b810a09ea13bc08504ed033604280cc84db02141364223810a088a0f0c08503c1075e04281d6832702140c9417f810a05fa198c0850cf504fe14a8be0820704fc08142cb87de0b2a18bcc970d110c560d7922082274a5c08943038362492a0d1c08503450bde0d7849a80e70214213826b00e50bb60ff80211c550b2e1f682b48583028456542ad869e40d2130c5070a0241420f3c2c9146502160078d0b010a0dfc1c08d7b0492327a075c49d08810216042809d01d505760c582a481ef0be497b407f87e600dc18b85d701f207446a480f704c2196432a87670ed6069c0ae873b0f9e490494c92d5023a48cc2fd874f0ea61d343a2818910060ab403f856903cd00761db85630039092e9048331068108461d8863b07de42ca0e8c5030bde3c9c6a441c996a22c745658b7303922ce20cec41d0b061a8c3e940598cee033414283f500b2064a0cdc6a906b903d60ff82c1059607fc669837d1e76084479e8f2103a214a48bf80f50c4a18bc1db85cb03363cfc15a852b0cb606741ff8067147d06760ff862f0d7a14a40e88d43057a169413381a3049615e40ce421184223c42165c5111e223cf4108c1ff04220b060108e1e80633c4416f82b50a1635b479b833307f63cec1ef83811d2600c40ec8daf0e26196c3c68f3f06ea3cd42ee8f2e84fb003c81341c9801e111a0cfc19f0391049e35c812680b31a5402c40bf84be02fa029c053097101c61db8070847311cc202405d876e01720fdc27d05cd05660ac909682eb190c1604137886a25a2093c6430679043600f85d0820308bc1198061053d023e296808d811a0ad41f28f00811b0f8c1f88e9480eb392403a8f1f07ca)) (q (ReplayFast.packedGroup 6 0x9da055c00f1c5e045c706807106410296001821c807b003c08880ef076e148407d80070ac600f407380a50a4603642d78265267602ac08a852f068104563178eba81b30edc290800701b104462918521076e001c77b8521076e001c9c640fb81f6148400340fb876e148c77b934f014a148407d825f030103ee1db80d9807a148c93440a5876e14840038f1a811b105c21c4013811a0e0400982c9001e0edc03c8cd6811b1af41db80010b9202940469111034618940c38278811b0e1c2a6800303461a3404682bd02a102961c385c90702004c0d1825309fe0602046c6bd076e00042d2919521c204bc13c4013802618bc1d483870d7a092c009862f07020e141d483b3076e0f9c02d8b8705920b1c1028e2b0341004e1d4838507021af41db8001047615342a985c922ca400c0d186250252181c009823904f500360a982328007003c00680030b9607fc86490471f1e3ce42d98377071640e4821856b2092009e283837b0cb61232006c0030b9643240018f3903fe3e3c8118429070a410a005c37d1f21000e005800303fe003c00690cb05510036007800d0016000c0ff802721960202014c00f20aa08fc7fe4027801e172c006821b0b6638bc7ca8f97005a006620784d5000900362e58003001a003c814400d801e07fc001800b204a3e1c28385b32056196c798837b0e321c5c3e787cd07422032005c0030b96002c1c283ce8017172c005838506cd002e006800b07be000c2e581ff0072053c647837b070a10b2006c4c30b96000c00583f707be156400780cb1f0e3e547888f971f1a1fe43b3878d20c60032008c02b183d002e26180108007000c1be83810b96085a001c381014a000c1f880270052172c1db800108c600642aa854f03fe173c2e4800b026a03641d9855920c6000c07d80a50baa0064013802907e20f143c986f300ca0442008c5590881002e1fc8c7f0119000e23185550a9e0edc000800b070204e41ef85cb076e000423180a5022a0c9c2aa854f06da0ea41cd800f1e6e3cfc7498f350baa004432d85030ad611140018f330672306a052c5cb070210b2013c3810436172c08b40198b96086c00c802705f9006600c80278702003c2e580270cb610b2013c5cb076e00042318115025615542a7836d07660e6c0138a4d014a2f84174846682731564044412b88c615542a783b70002002a00cc4630aaa153c1db80010032002e1fc90db0016173c2e4808d83f60b9c13d831b082a066200cc21b0032172c0ff8381011a3abc74d8f0d1c0e04ac77f40278502291c2348a4c8033172c0ff80270272003c23180191e7e41540958f948273003c81f40d99f1a03647544135825604d406c8249207d04d60078ed482570dec38d86f10e261e346d783c708de440a08bc00f0691040600783cf01023a82048c0912535012602482f681ef012407b407f809201fa07ac0490e11033e02481888197032c0678f86819700e401a8f30818b110404540978722458c84b408b876208441658f5a810714747e840118022149c9ba808b01060e62045c57f079d004629385c90b9e0edc000851107020ea48b290032526004420c8193018a48e418f408382de04d203ec05b05e5012604b8049010601f41be8cba80fb025c0418c8b00fa331402480cb07e218141b68cb281070e04024c0cb0202012404580831b55022e024810101ea032a024c101022e0124016815900fa032c09c8157069a1e340a583c306e6022c882812b1bb21dbc12d871d1a9a34b4101837a82af045c024802d019614240ab414b80fa032c6df814b1b8504e603e80cb027233ca08bc101012e01f40658cad1b6605b46d540498202025c03e80cb009232b46d98dab022e05b630283731b3d045e02481011b56032c041c3f119b1012608080cb01ea020c080807d009237bc6918039022e05b2024c08300fa032c0c6803702960124640405f83fe0202024c07d019600dc0a5805f033e37e40b98d4d007606e46e180490d9a08d20dcc05f2475067e01d80cb006e052c03e834b2476370a0c6cccf00fa032c01c8139829633e2041c0cb0202025c65d83ed02b200e4648405f80be020c09c8097191504e6076800f18d9020e0808083019604e407a802d0196056408b814b02db0dcc6e4414b8a12052a09cc07d001e35f202fc13900be0edc080807d019605b46d98dab1b4a0fc40038d6f031a36b43178074831b12ac25385b704262dac5ac842f16c105b601480cb01ea142402f807d09520ca43b3878d069a0f1c0458de31b863764209800707260d446fc408b81961424194876b0f62045c7798dd31b9236fc0458dde8273040403e80cb027203d401b815901da320408b837318ed05660658509012e01f46628cbb0297073c7794139812e32b40768c70825701f40658de319da371c01b83f3022f36443d64101812e01f4065838506de33146568cb30f5a1dc43b391051915012625684ab0091025e04b8249001e343204bc07d1a5a01f478c408b88260e741a184e9012e132c14c407d86fe01f4041c00f1add01f603e80cb0a12020c08b838301e9020e1c3800f194101f603e837119c501f61bf8371070e032c25484a700fa020c6cf83f30271020e065838706e20dfc03e810109fa04ac0ac810109fa01f4095808280fb12b42548cad196644143b3873b0ee2022c1b0835f1936) (ReplayFast.packedGroup 6 0xeac0be82dd039102f69a882e9168d02e69a882eb168d02ae56582e5167204f41758b4705ea003c0d3820d023a0c1c3b080cf018a190c06980870d6a02ac05e8193140e02e405d8b1d0b5e2d42069c2eb168e0a843099249165a0b3456580d30df245f402e8a0681a7047417c81a7010e1d3c3ae8109168e0bac16e8b73167204f412680f5163a05f450380bb074e2d42062c7bd16ce2b2c0698a07076a03145b540d38dd21ef456581ab16ce03145b583a716a202ec16080e0818b06ac2348fda80e70f7c062406b82b204e202bc44f1751015622685a6808b11d405091ce80830cec20b92f080733a4c76f83f31d9d00b682981111e7900ae75b8213041e38f200cc5370c5e148400c85631ff2090c03a82c5057601cc0168045001e00ac0358056805b003c31780190ac607fc1218653007200b484b80290702053c06590cb03da0ca479380408057003c0ff8ded059e00ac2c18054805741547ca8e671e7e4074285802b044a0762039c1ff02b60bbc007804500ae01ac2c190551f2a399c79f901d0a16019407c90fa80d701ac6048bc704422a52035c10d06121d743f5806b156a484c5ea406ba62a0504542405780aa31546058ab709be2f5a02ac055181a2a642448bca80ab06d406b816909ce2eec9378c24808b01540228a5313ca287c26f8a3480ab293c4f08a3109be2872022c00f03fe160c15986a320aa3e547338f3f1fb240743ea87dd0a1600ac02280f90fd61d8c035844305ae4c540f340398c5e006403a8ff900aa00e426180ea80ab04e4288836d00120eec937923504dd0106040844b0bdd00e63178019048631d403a8ff9027200e426584c9010a0b643374039877649bc240402d8c5e0064261866b0cce4dcc136401982260edc31781390a42015403980570032097401c810f04ad006608985cb001e0064016862f0272148402a807300ae172403080d3042e130c02080d5083d034e1c290cb1f22081c040402d879e0e1481240198c5e04e4290811300aa01cc02b800f0b96118c01c80191f0e404c81590290546175c0948f3080331484089805500e618bc09c805708c600e40bc800f0b9616cc0168bfd003213ca01cc62f000644ec2e781130b920edc09c825d04ae0c442658441087e0b340e3840307920ac417782e30ca2064a016c02d007238ba039c5cb01a60602014c0291f2d015603985cb212e1484089805480e7000c2e585cf022617241db862f027205dc91a8677195e064c0e583b3072215b40b8853100e50436358812c802300e40084109836228da083c4e1080903de34a833c81e7003c29e40b783f20cc205ac0bb182501e60e286c7010e003c03c83b3074e1244266842f01460b6c05a8583016e02840328ac30eae2b1a05bc9ff0822280a051c0a314ed01e603c89d314ee29540d483b3074e29cc0ea8a6c80f302dc03c800f038a1b1c04383b3074e12442b184cd085e028c05a85430b063c2c1bf90ff0682091a05bc079001e35541c3838114fe0ecc1d38563085e0d0c25280a30b0602d65038b5101de2d82051ca0b16aa03bc5b14087801e028c5b6808705d62dd41d983b5074e29d45b88a0916a606bc09885830399021e04392c91692021c5b886b114ea06c41868b49010e2dc435880a316da0ed41d38a091a722d4a043c0870147028c25b80b509ba2dd456680b716e20edc50482591bee060c20587b6816f02d45ba80a3011e2b3205ac00f05d62f845a440a385d22d2400782ef0bb22dd2043c3b316d901260438b7101ee0ba4024408781e6043402e807905d20124007813b1c3d0126079810d0ac6017403c808705720bac16e84b5001e04240838049026228245b892070b062db40518e668093003c02e80790a86237c4718a0700f62cb459c8c691c5e04f43f380490e2602dc05a86ca821b0434539413b8a8604c2086c54314e903de02e80f30a8601ec02e8079001e387a079c0210ac603cc0078e6481e70bac079805d001e0ae403482a701ee019c4f040f780ce279407b89d681e7017403d80f314ea0ae41758a6714ee003c07bc5fb0b060942079c05d02620194079805d00f61aa415c822713f20b7450580f70c6e27ea079c05d00f61aa418883130cfa19e42ca85970c3e1fa43a5806513ee27fc8d9926f043e076c70c89f903e203cc16c813b021901ee03d8a7282e701a44f0408f835a11d42c1808f0cf21b720b7c00f150105b67c38e2f06a23e4a0acc5770af2068a079c2af04ba05fa073cc33052a2fca059c6b50166064a055c6b50166059a02ec05d06f20b14010805d03820b74063405d858a0e8c02e8191058e0edc2b18425212e0e041a881ec80bb0b141d181c101e6003c073837f01560a5c02e83a30156003c1db856302b1017602e815986a214f20abc06913c9054e293811482a310cc071414b8072135a01bc037006a4d1209cc4e309b6045209ac6b323cd044e317800322764b2c288917f0b92173c09a813902ee0b64089413987020dfc84b413584ee078408a412f8d6a121a096c6ad0d4e3152095c0211d420dfc76e81ff1dbe0df476c8ecd0bae3a4c094d2ff06f5047e31684ee822b1584001855a821b0b544fd400d821a16941db80010346153400182bd04ce15e4312812f001904362d283b70d7a0432088c3f3204d03ee1cb8425069e0642077c11f035e019409640d98c3a))) (q (q (ReplayFast.packedGroup 6 0xeac04c8bd9076a1a9495c80dd0c9e3e0c15e84ef0689021e00783b70bb22ba42c1809480db003c027806d010e026c5f08aec8137013c037806d01360ed44e8800f076e11b426087bb0f821f5c3b18cc10a8e04942ca83ab17dd026e007827080db01bc007804f076e0b1c0be806d008a2b3c59081ad0b2e12d4349406d82fa0b1c02783b700da2c3c5318add162206cc050406d82fa0b1c036817d058e0b7404d406d835a0edc12284c10f761f5c05683ab00d902b61db82450b82066c06440a18a8a07d204dc3b718aa2adc5dc8be526c61ed489e83ab02de308a04cc4f11bee1edc89c8475228209045bf4095876a27441d58095011e470c5f74095a3862b82043c3b717c2302a03ac3b5076e297c55783231529013e02781bb00620e1c0c5862a809f06ec01880ad05c6031c84b404785da006418e402f800e00c404f802f0c5e20ac00f83330c8a0a142a8402f8c5e001c01882bd05920652012cc1d0b063082003c00f00ea0df41c0836d06fe0ed4018805d000e01bc012818b042e045c216831f054a196c0bb91c508be296c0348272804b4c340038613003201d41be838106da0dfc018824f0516003c10b811725b610b41b383f1009e0fe40128047005d001e018800706fe007203ac06f00ea017400783b7008a0eac1da8095010e08ac54b91e30b2a1d8404d8b4e812b29c490f8a6a810f06c4115407586fe00c4015806f076e0d6c1bf803100ea38f472582011ccd01d60378087076e0d6c1be837f00ea3f041018fe6810f0df41c0803102b901d601e807500ba0dfc1da800f010e02340348a57152602842348175152102361db9090810f0ed44e8853709420ed41db806917c22aba037c031000d01b62ca8597173500ae01592a680a3150c2a38086801b157c0068114808311f44fe4031806203b401cc01f212d00c600783b5004201049c880ed00720104095805100e20db41be83df065600c40a18249077d01460108039076a01c40e980ed01d203c40eb85b5053e3ac41fc808c808301c40768eb0807301c407683cf001e01c401c80411b9e411a020c0f101d2008403783ab008211c402840418a42008402081ff01020532020c0f101d203b4010806f00da02641ef8fd71456074c01080e901e2075c02080950b6900e605d800f01da00e205dc071004207fc076810081330eac03881d3072202ec04c8d5708a6116205dc3ab072202646ab802303ae0ee205ac139045d02ce0b980448157190c0aa40a19532023c52b4037806e3c4a039c01908760e0417783b700e6003c6aa83a905f501ce17783b7081101962e483b700020cda031c06305de01ca031c049058e2fcc51d80e7186e12fc3b086e91542018c0c182c918322d5a031c06517ba30dc163863717e628ec07384bf0eb21d2c16a821f0092018c2c180c3024246cc6084073858e019417882c717e601240328bdd1476039c57b813d0d620004249883f14b2118c6088073238a15fc05987270b5e030a039c0490c6605ec1e89275018501960248a3b058e2fcc3588aa100ca04cc1718af680c7499c51d4049954602ac57c804900e601140318a3d23021b9437c917c80c701240228073179a2a8c03182b917e9012616480ab15f201cc51e80a1001e30e405a86a1154601248f38c3280932a8c05a8073147a0b140328073147a2fd41a987610dd202ac57c80a1001e012205acc3b001e0bac05a8bf481572a8c1778c3b05d22fd43538073147a06d40558c3326c21f043b187fa815701cc1748bf500c6011451e806505de30ec0558c2b0176449c1a980ef0ec2304c37481eb0f52030a05dc07305d22fd451e82ef18761a9c5e68289242502ae0a8807305d22fd451e80ab187102d65518073147a050461c407380ba2fd400783b501c9018e51e828f01ca02d457c807300c502d651e828f036a0bbc61d86a7061a1d8437484bb074e304a031ca3d051e06d40608a3d00c60a3c06f4073814228f2024cbf501b60e9c05a401f803e01c405d804903fe0e0c1c3837f0592003c14b83d500e6046a05dc3b5003d012600f83b700910156202808b009d01261c38055004201c4007837f009101561bf93af00a902e61048ed480f714440a9407980f201a403389dc80f328040328a6e80ab003c010845b05a23aea024c0f308ca05b411e8122808b012405c8a07008a0ba416e8acb05822ce403c813d09da2daa022c00f009202e4503804516b22d1c0a3835316d61d843748a730172281c1d38b5101760c52024c0b9140e29cc0d7804516b22dcc1778acb021601245a382e51672003c160813d02ca44e43ad830680930bac5b9404580922dac02a8b7300f637dc3db9139018a02e450381b7008a02f2062c07b00aa2dcc0248b6b0f0e2d1a03dc05516e601245b580b9140e01ec36c8b4680f70ba4565405580922dac05c8a07041a01ec35a82eb168e003c1778acb0582040c1878b670ec2190c09786e91c0602cc2b2805516a101ee539804916d6046405c8a07001e479c17782c0809302e4503804905d62d1c539807b010e02ae007814080f7012453982ef057a02ac596404980f62d1c0e2872b009101ee5b986a7074e2d4405c8a0700f6003c192407982b602e416380c505d601e2062cb59058e021c0ad80b9140e0b040d482eb16e61a8423b85e902c202f616e8b3881734d445a380bd0172) (ReplayFast.packedGroup 6 0x12d2016c0030bd500ae001806e804b000c55b40238006302a00dc00318a9004e7c983811db6007c124800a801b000c04c400b80060034814800b20a20f047ca904700be4eba005c00d0016006a006cf3f06fa41341c08edd02c6003400983f120a9004e005802b1f2a09840098f3e801b0064823400b80160054006400b804207fc79f90511f2a00d4982800b1f2a098401081ff1e7e0df41c09055209a3b741f881630027350480e400d80161dbc38e8f3f1f2a415416f837a801740a479f910520a9000e001800b001a0b340118013003e432400583b308820fe419580a10226037a011c02307461b14006800b0026000c00f8039079e045c16e8311085a0d9c1f98079004a16940278036804b05dc13a80cd07ea057c0c940238006002c166800d801a0ecc0058013003e3e0c967400d801a004c00f8016801b0ac4157841b00160ecc1d4805b001e335c5d48f0e80170b1c35e800d0016036a00ed1c5000206f2005c00d0006003c30983b30026007c2d9868f0b4a008c27f820b00020094139800b20a23e547ec93890a3e0072005c02d001e196c0198249001605b2019c01308ca0df476c402d801e004c00f8368804b003434785a500460bb2006c5c90006154c2a6800d0026007c24781a28027000c0108013004a0e04001800f1fae01e47304013804a004c0444025804a00641c0851a804b003c1c091bd0702004c1d98385004a007c22085150d8a10fc20183cb015d009600983b3000610fc1c082cd075207740f1402380061af415e830a80070094001803b005a02b4011804d0096026c1318024805b0304001c0250702000a012c02d004a000e0018033043900b6016803f042a4444878818f003e024c0cb85a5008603641d9809f0aad00fe016802500064abc01b81ff003e003c1e7836705e210b4167910507e61d9c040873b25323e12012c003007e015401f800f004a015c6cd834f0601015e012801f055a399a016c025003e00b400780571cce0294156405780ca0094007802d00ae01b41a782491f1101b61248e2e80cb003c01680251c1a0d3c0528ed080b3147c0414057805a029202acbb3043900b6016803f818e01341d98003007e01141648056808b007c864402d801e02b4001802503fe007c1d49097079e08c41a5836709c64a7481b80a7029900960168381004900b6001800f1f26000c007804503fe00b40404045800609f2012c003004901062a186a900821f743f88aa480831bac37f8315030a47da017c049027e018a000c06505921ad4000802105de0bac04a800f05ca007c35a809902ce18bc15e800700b205ac01c819105da0274022802f00e6010409a80ba800f026400390d500ed0006000805480cb01b403a805580ca0154172814907ea00e203ac06d0d6a00062d2800101b901b6164800f05de0bac172801f0d6a02640b38075086202540688059001e026421880d10042007c03680c50322019c059406d8042274400f808d00e6151c0c8806d01ae022a039c07316ca2cdc0a28b1a811b27445f08f9d0f761b9c3eb808d16622b040479205162902361618ad514f2460404640758092018c5f0803d95c601d401e91d88117134c045406d83ca01b2057c01f015d037e00f879881bb007c8ca40db803e174206cc01f05c101fe281807e81ab1a3407b40d181a201da052cbb3014900de00f81a48023052c008803681a7408451592fa800f001c0824041800e0102059c0070165018e003806280af001c02b40cf800e055a051c0070145024600380908003000406c40c9800e08da03cc00700f1031e0038dc08187001c2274053800e014a060c0070a1902f600384848177001c14140b1800e3552057c0010b4102b600391088143000430a409f800202ba04dc0070161026600383ba812b001c0e340238002008a047c00713f902360038a0c8117001c5094087800e279203ec007147d01d60038a2880e7001c5024071800e294a037c00714a101b60038a2e80d3001c51a4001800e000202ecc970aee09e202ac385003e446c03990d6809f04e4042403f803e2ca2018c031266500f61438e5a8063104c564402f94aa29c42068a6a804f04a426a8026804b007c8e8401d8a020bfa00bc0192191001e00f801700de027c0038031004a0074017803d0c4a068c14d8055049e05dc1ca403d806201bc00e80170d6a00bc00381bd007e0eac1118e78804b005c2318fe3009e0ed417589d100de001c01883b7003a00bc8e28025080a015404586430a6e012406b8e5a804b005c0178c72802f0edc00b806d076a31440278b07155e069c02e8c030d4e01bc007830d0eba1be40228069004a0c0c15e8bd0804b00c400f801c802f01b4037804f00ba003c1da83b7075600f4012859500e2151c134801717562972038c58316dd00f61d583b513a2003c01e86b1061a2a5c3af85950fae3c145a7403d876a00c41db8b4515ce2a4c2a38069007a01c487f83831dee3a2c1468bfe807b0ed45a28a9300d20eac5f485950a8e301c5738031076e3a34178803d0ac6068c319864f17fe0672036c05d00da013c03780871bee1ed43d187b90df2023c23a932b076e003c03a80450d4a36f45e383ab012a30045c083bd011a01f47c1408d876e023495c4095876e01b4027806f010e023c23a932b008a023400780751bee1ee437c8dbd178e)) (q (ReplayFast.packedGroup 5 0x1141a8801923a1001600780048007005c00140059f0a09247664003801e002c1b691d121920df410b842d0cb6000c08b836707e200141fc8024800b0d9c00181170002003c864837d042e012400283a7000e028c164843c800f132c264800706ce045c8e8834f212e003c2038433006608746f6842d005a014c02d82cf07e202dc80a80ff205900160008441085a0fc41638bf9005e01f2001c0c3002a4744007821900b2425c005812b018e02b4124836700963e246ee8319059e3e141b68f8b001e002c00a91d109f615ac28c842c80030b9417580030036007c1778c750702425c2168009012a001400e801f23a2006c10b836707e2000c00f8001001200d49c890c8800b01ac04240038036007c00982ef0036007c00790cb05ca000c2248c97012247140028f97205602040ff92cb0555001600f801b05ca000c7f1805d0d724b8c01c82ef0006000404880110036007c1728c9709d6136c271916308924714971800f0016432c0218581017a02c43298347080e00141ed8413092a4d0c93191bc800b001429285ee800b1f7c3f1878d0eda0ca40698f308007006c00f82ef000202f4011800f0016032c07e8395005200142e985d507b2000a011c01b001e0bbc00080bd003e002c01180cb01fa0e5401480050ba61754001818107b602ac29d40238036003c00f800b019603f41ca8029000a175400184131035000e0078f8d047e3fca000c01b003e3f8c17280010046000c015803b0062060201dc05d25c61ae4018803980ee0032015c003003e006c009c2e5012d000e1c0801f0036000401182e507be003c0058653212e10b408b836722c6000c009802507f24322012c00f0286092405c400385ca31d47f18003016a01ec0308077085610bc006400385ca471416482bd0012000c0bb402385ca008c004800d018601dc06480ad045a00e2011c01f00360b940648096800300040128381266500060118000804b008c0228001800210fa011c01b003e1ae433786410c7e049c17282ef00120c5c84b80bd020d006e24e8497003e0bbc1c282eb08c6003c00d80430916155c01f91730079006e007837d1fae0004220400785de0ba4003802300e2006c60684e7074e3092011c02505d2003c177802b00460104034402b85de001c01d8025001e01340a0802a809b06c429f830c800f0b24003402585de021c1748a99004a139c1d38a9c8093019c06740078042003c17782bd037e038c1d3815105c60064051804700b6001c0fb80bf046615e41994007803e03ea001c003000d00be001802e8087000c024403f8006018a01dc003021900de001811e806b000c2ae40338006) (q (ReplayFast.packedGroup 2 0xc00780c9001600041c28005237a02a40b6842319ae08fc00383a7073e00dc06a81930892048c2124007801e0004272865b19ae05b48de805b001a011c10e84cb0102009c5ae813700a2409a002c3810007000c1e79097043e003c0058007004207fc216800506ce029c7508d0900fd001e08b8003079e) (ReplayFast.packedGroup 1 0x1f000a000c1c28001001e432a000c003001e002c000800501920e1400380191e723e3c73083632086408c0248428800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32193 : (runProg 6 (evenMask 217) (s32193,get4 s32193 0) p32193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h92 h94 h100 h102 h104
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7448 u44 44),(R u1 Z5 1)⟩,⟨Z971,Z4777,Z971,Z971⟩,⟨(R (R Z2186 u74 74) u122 122),Z5744,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u127 Z3049 127),(R Z6708 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4116 u76 76),Z7773,(R u1 Z200 1)⟩,⟨Z1192,(R Z4980 u76 76),Z1192,Z1192⟩,⟨Z2377,Z6023,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6860,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6170 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7026 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5443,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u22 Z2766 22),(R (R Z6398 u88 88) u122 122),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3670,(R Z7200 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3955,(R Z7525 u88 88),(R u65 Z32 65)⟩,⟨(R u22 Z1025 22),Z4838,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2231,Z5834,Z2231,Z2231⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6738 u74 74),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u22 Z261 22),Z4166,(R Z7814 u122 122),(R u22 Z261 22)⟩,⟨Z1341,(R Z5038 u76 76),Z1341,Z1341⟩,⟨(R u102 Z2394 102),(R Z6047 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4440,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5221,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R (R Z7054 u74 74) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),Z4678,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),Z5490,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3724,(R Z7253 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4018,(R (R Z7556 u88 88) u122 122),(R (R Z87 u74 74) u82 82)⟩,⟨(R u22 Z1086 22),Z4891,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5857,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),(R Z6765 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4204,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 Z1427 92),Z5062,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6092,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3297 127),Z6936,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4490,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1812 u100 100),Z5262,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2661 36),Z6264,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3572,(R (R (R Z7094 u74 74) u88 88) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),Z4714,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2102,Z5595,Z2102,Z2102⟩,⟨(R Z2884 u40 40),Z6592,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3764,(R Z7288 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4056 u76 76),Z7738,(R u36 Z150 36)⟩,⟨Z1171,(R Z4919 u76 76),Z1171,Z1171⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨(R Z3201 u30 30),(R (R Z6801 u44 44) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z377 u40 40),Z4242,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u94 Z1530 94),Z5140,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2529 113),(R Z6138 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z6961 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z684,Z4534,Z684,Z684⟩,⟨(R Z1893 u38 38),Z5300,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2697 u100 100),Z6342,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3618,(R (R (R Z7166 u44 44) u74 74) u122 122),Z3618,Z3618⟩⟩,⟨⟨Z925,(R Z4748 u76 76),Z925,Z925⟩,⟨Z2141,Z5703,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6680 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3847,Z7368,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7458,(R u65 Z20 65)⟩,⟨Z977,Z4782,Z977,Z977⟩,⟨Z2203,Z5750,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6714 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4124,(R Z7788 u44 44),(R u1 Z212 1)⟩,⟨(R u22 Z1196 22),(R Z4998 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2381,(R Z6030 u74 74),Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R Z6876 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z470,Z4354,Z470,Z470⟩,⟨(R (R Z1628 u28 28) u30 30),Z5188,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u49 Z2549 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7033 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1967 102),Z5457,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2787 102),(R Z6412 u89 89),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3686,(R (R Z7206 u82 82) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3978,(R Z7529 u88 88),(R u1 Z37 1)⟩,⟨Z1063,Z4852,Z1063,Z1063⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,⟨Z3114,(R Z6745 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z284,Z4172,(R (R Z7836 u44 44) u122 122),Z284⟩,⟨Z1361,(R Z5044 u76 76),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6052 u89 89),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6911 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4452,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u38 38),Z5241,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6224 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,(R (R Z7068 u74 74) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z760 15),Z4688,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5494,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2847 127),Z6554,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,(R (R Z7260 u44 44) u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R (R (R Z7560 u44 44) u88 88) u122 122),(R u1 Z104 1)⟩,⟨(R u22 Z1095 22),Z4898,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2312,Z5865,Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6776,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4210,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5069,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u104 Z2497 104),(R Z6098 u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3316,Z6944,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z5266,Z1817,Z1817⟩,⟨(R u36 Z2667 36),Z6284,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3579,(R Z7133 u74 74),Z3579,Z3579⟩⟩,⟨⟨Z811,Z4724,Z811,Z811⟩,⟨Z2110,Z5606,Z2110,Z2110⟩,⟨(R u104 Z2891 104),Z6615,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3774,(R (R Z7292 u82 82) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4074 u76 76),Z7755,(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),(R Z4925 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,(R Z5973 u88 88),Z2352,Z2352⟩,⟨(R u94 Z3218 94),(R (R Z6805 u88 88) u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u104 Z386 104),Z4252,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5145,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2533 113),(R Z6148 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z6996 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R Z695 u30 30),Z4541,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1906 102),Z5306,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2701 49),(R (R Z6350 u88 88) u89 89),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,(R (R Z7174 u82 82) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z940,Z4753,Z940,Z940⟩,⟨Z2145,Z5728,Z2145,Z2145⟩,⟨Z2977,(R (R Z6686 u44 44) u122 122),Z2977,Z2977⟩,⟨Z3858,Z7395,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3895,Z7486,(R u65 Z24 65)⟩,⟨Z986,Z4808,Z986,Z986⟩,⟨(R Z2214 u44 44),Z5819,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z6722,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),Z4140,Z7792,(R u65 Z226 65)⟩,⟨Z1200,(R Z5007 u76 76),Z1200,Z1200⟩,⟨(R u102 Z2385 102),(R Z6035 u82 82),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3255 127),(R (R Z6884 u74 74) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4362,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5192,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2570 113),(R (R Z6182 u82 82) u89 89),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R (R (R Z7039 u74 74) u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),Z4652,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1975 102),Z5461,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),(R (R Z6430 u44 44) u89 89),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3704,(R (R Z7211 u82 82) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R Z7535 u88 88),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),Z4856,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2271,Z5846,Z2271,Z2271⟩,⟨(R Z3118 u122 122),(R (R Z6751 u82 82) u89 89),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z294 u86 86),Z4180,(R Z7843 u44 44),(R Z294 u86 86)⟩,⟨(R u92 Z1376 92),(R Z5052 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨Z1758,Z5247,Z1758,Z1758⟩,⟨(R u113 Z2635 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,(R (R Z7085 u74 74) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z764 15),Z4696,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2066 104),Z5503,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,Z6562,Z2855,Z2855⟩,⟨Z3746,(R Z7279 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R Z7564 u88 88),(R u65 Z118 65)⟩,⟨Z1130,Z4902,Z1130,Z1130⟩,⟨Z2326,Z5870,Z2326,Z2326⟩,⟨Z3175,Z6784,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4224,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,Z5089,Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6110 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6950 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4508,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1834 36),Z5289,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2682,(R Z6292 u122 122),Z2682,Z2682⟩,⟨Z3594,(R Z7141 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,Z5647,Z2116,Z2116⟩,⟨(R Z2907 u88 88),(R Z6628 u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3826,(R Z7311 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4092 u76 76),(R Z7761 u44 44),(R Z188 u76 76)⟩,⟨(R u22 Z1184 22),(R Z4933 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2360,Z5991,Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z6845,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4324,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5167,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6154 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7000 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u94 Z707 94),Z4546,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5310,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2727 113),(R Z6364 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R Z7185 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z960,Z4764,Z960,Z960⟩,⟨Z2155,Z5733,Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z6696,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3864,(R Z7403 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3927,(R (R (R Z7496 u44 44) u88 88) u89 89),(R u65 Z28 65)⟩,⟨Z1006,Z4812,Z1006,Z1006⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨(R Z3092 u44 44),Z6729,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4148,(R Z7796 u122 122),(R u65 Z239 65)⟩,⟨Z1247,(R Z5011 u76 76),Z1247,Z1247⟩,⟨(R u102 Z2389 102),Z6042,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),(R Z6898 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4424,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5215,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6198 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,(R (R Z7049 u74 74) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),Z5484,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2821 63),(R Z6444 u89 89),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3718,(R (R (R Z7222 u44 44) u82 82) u89 89),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R (R Z7541 u44 44) u88 88),(R u1 Z45 1)⟩,⟨(R u22 Z1079 22),Z4884,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5850,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3137 63),(R Z6760 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R (R Z7848 u44 44) u122 122),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5056 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6084 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),Z6929,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4472,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u36 Z1771 36),Z5255,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2653 36),(R Z6240 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3547,(R (R (R Z7090 u44 44) u74 74) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z768 15),Z4706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2076 104),Z5507,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2880 u40 40),(R Z6568 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3760,(R (R Z7284 u44 44) u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,Z7733,(R u65 Z129 65)⟩,⟨Z1154,(R Z4914 u76 76),Z1154,Z1154⟩,⟨Z2342,(R Z5903 u89 89),Z2342,Z2342⟩,⟨Z3188,(R Z6796 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z365,Z4236,Z365,Z365⟩,⟨(R u94 Z1482 94),Z5098,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),(R Z6131 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z6955 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z669,Z4524,Z669,Z669⟩,⟨Z1871,Z5295,Z1871,Z1871⟩,⟨Z2691,Z6314,Z2691,Z2691⟩,⟨Z3614,(R (R Z7162 u74 74) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R Z888 u26 26),(R Z4739 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2133,Z5660,Z2133,Z2133⟩,⟨(R u49 Z2926 49),Z6667,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3830,(R Z7318 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4104 u76 76),(R Z7765 u122 122),(R (R Z192 u76 76) u100 100)⟩,⟨Z1188,(R Z4955 u76 76),Z1188,Z1188⟩,⟨(R Z2369 u38 38),Z6000,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),(R Z6851 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5175,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6163 u74 74),Z2541,Z2541⟩,⟨Z3434,Z7007,Z3434,Z3434⟩⟩,⟨⟨(R Z719 u74 74),Z4622,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u102 Z1959 102),Z5436,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2744 113),(R Z6390 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3658,(R Z7193 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z966,Z4771,Z966,Z966⟩,⟨Z2164,Z5737,Z2164,Z2164⟩,⟨(R u63 Z3024 63),Z6703,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3874,(R Z7408 u88 88),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7450,(R u1 Z15 1)⟩,⟨Z973,Z4778,Z973,Z973⟩,⟨(R (R Z2187 u74 74) u122 122),Z5747,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u127 Z3050 127),(R Z6710 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4118 u76 76),(R Z7782 u44 44),(R u1 Z201 1)⟩,⟨(R u22 Z1193 22),(R Z4984 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2378,Z6024,Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z6870,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6172 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z7028 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),Z4634,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5447,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u22 Z2768 22),(R (R Z6399 u88 88) u122 122),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3680,(R (R Z7201 u82 82) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3971,(R (R Z7526 u44 44) u88 88),(R u65 Z34 65)⟩,⟨(R u22 Z1027 22),Z4845,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2235,Z5836,Z2235,Z2235⟩,⟨Z3105,(R Z6739 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u22 Z264 22),Z4168,(R Z7816 u122 122),(R u22 Z264 22)⟩,⟨Z1355,(R Z5039 u76 76),Z1355,Z1355⟩,⟨Z2397,(R Z6048 u88 88),Z2397,Z2397⟩,⟨(R u63 Z3266 63),(R (R Z6904 u82 82) u89 89),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4442,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5235,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6219 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,(R Z7058 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2013 104),Z5491,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,(R Z7254 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4020,(R (R Z7557 u44 44) u88 88),(R u1 Z89 1)⟩,⟨(R u22 Z1088 22),Z4894,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6769,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4206,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1429 92),Z5065,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u104 Z2491 104),Z6093,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3298 127),Z6937,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4492,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1813 u100 100),Z5263,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),Z6272,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3574,(R Z7128 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2104,Z5601,Z2104,Z2104⟩,⟨(R Z2885 u40 40),Z6595,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3765,(R (R Z7289 u82 82) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z158,(R Z4062 u76 76),Z7739,Z158⟩,⟨Z1174,(R Z4920 u76 76),Z1174,Z1174⟩,⟨Z2348,(R Z5960 u74 74),Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R Z6802 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z378 u40 40),Z4243,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5141,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2530 113),(R Z6139 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z6969 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z689,Z4536,Z689,Z689⟩,⟨(R Z1896 u38 38),Z5302,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2698 u100 100),Z6344,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3619,(R Z7167 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z926,(R Z4749 u76 76),Z926,Z926⟩,⟨Z2142,Z5705,Z2142,Z2142⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z6683 u44 44),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,⟨Z3848,(R Z7387 u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7459,(R u65 Z21 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨(R Z2210 u44 44),Z5751,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3061 127),Z6716,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4130,(R Z7789 u44 44),(R u1 Z213 1)⟩,⟨(R u22 Z1197 22),(R Z4999 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u102 Z2382 102),(R Z6031 u74 74),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),Z6878,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,Z4356,Z472,Z472⟩,⟨(R (R Z1629 u28 28) u30 30),Z5189,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2550 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7034,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1968 102),Z5458,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2791 102),(R Z6414 u89 89),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3688,(R (R Z7207 u82 82) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R (R Z7530 u88 88) u122 122),(R u1 Z38 1)⟩,⟨Z1064,Z4853,Z1064,Z1064⟩,⟨Z2240,Z5840,Z2240,Z2240⟩,⟨(R u92 Z3115 92),(R Z6748 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u102 Z286 102),Z4174,Z7837,(R u102 Z286 102)⟩,⟨(R Z1364 u28 28),(R Z5047 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6062,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1755 102),Z5243,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2632 113),(R Z6226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3531,(R Z7080 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z761 15),Z4691,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5495,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R Z7262 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R Z7561 u88 88),(R u65 Z115 65)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4899,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2318,Z5867,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6777,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4211,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 Z1438 92),Z5070,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u104 Z2498 104),(R Z6100 u122 122),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3317,(R Z6945 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1821 36),Z5267,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2669,Z6286,Z2669,Z2669⟩,⟨Z3589,(R Z7134 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2112,Z5607,Z2112,Z2112⟩,⟨(R u104 Z2897 104),Z6620,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3794,(R Z7293 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z162,(R Z4076 u76 76),(R Z7758 u122 122),Z162⟩,⟨(R Z1180 u88 88),(R Z4926 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2354,(R Z5974 u88 88),Z2354,Z2354⟩,⟨(R u94 Z3219 94),Z6842,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z390,Z4318,Z390,Z390⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5146,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6150 u44 44) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z6997,Z3399,Z3399⟩⟩,⟨⟨(R Z696 u30 30),Z4542,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1923,Z5307,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R (R Z6352 u88 88) u89 89),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7178 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z948,Z4757,Z948,Z948⟩,⟨Z2146,Z5729,Z2146,Z2146⟩,⟨(R Z2987 u26 26),(R (R Z6688 u44 44) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3860,(R (R Z7398 u88 88) u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R (R Z7491 u88 88) u89 89),(R u65 Z25 65)⟩,⟨Z989,Z4809,Z989,Z989⟩,⟨Z2217,Z5820,Z2217,Z2217⟩,⟨Z3071,(R Z6726 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R Z7793 u122 122),(R u65 Z232 65)⟩,⟨Z1201,(R Z5008 u76 76),Z1201,Z1201⟩,⟨Z2386,(R Z6036 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3256 127),(R (R Z6887 u74 74) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4364,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u92 Z1645 92) 94),Z5209,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u113 Z2573 113),(R (R Z6184 u82 82) u89 89),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R (R Z7043 u74 74) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),Z4656,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z5462,Z1977,Z1977⟩,⟨Z2806,(R (R Z6432 u44 44) u89 89),Z2806,Z2806⟩,⟨Z3706,(R (R Z7212 u82 82) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R Z7536 u88 88),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),Z4857,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2274,Z5847,Z2274,Z2274⟩,⟨Z3124,(R Z6754 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z300,Z4182,(R (R Z7845 u44 44) u122 122),Z300⟩,⟨(R u92 Z1377 92),(R Z5053 u76 76),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6071,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6917,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4466,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1762 u100 100),Z5251,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R (R Z7086 u74 74) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5504,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2859,Z6563,Z2859,Z2859⟩,⟨Z3756,(R Z7281 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R (R Z7565 u88 88) u122 122),(R u65 Z126 65)⟩,⟨Z1148,Z4903,Z1148,Z1148⟩,⟨Z2338,Z5871,Z2338,Z2338⟩,⟨Z3177,Z6790,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),Z4228,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),Z5090,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2515 49),(R (R Z6114 u74 74) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z6951 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5290,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2684,(R Z6294 u88 88),Z2684,Z2684⟩,⟨Z3595,(R Z7142 u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,Z5649,Z2121,Z2121⟩,⟨Z2912,Z6659,Z2912,Z2912⟩,⟨Z3827,(R (R Z7315 u44 44) u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4096 u76 76),(R (R Z7762 u44 44) u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1185 22),(R Z4934 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2361,Z5992,Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z6846,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4326,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1553,Z5168,Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6155 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z7004 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z711 94),Z4548,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5311,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6366 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3652,(R Z7186 u82 82),Z3652,Z3652⟩⟩,⟨⟨Z961,Z4765,Z961,Z961⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨Z3018,(R Z6697 u122 122),Z3018,Z3018⟩,⟨Z3866,(R Z7405 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R (R Z7498 u88 88) u89 89),(R u65 Z29 65)⟩,⟨(R u92 Z1016 92),Z4827,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6730 u122 122),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z244,Z4158,Z7804,Z244⟩,⟨Z1248,(R Z5029 u76 76),Z1248,Z1248⟩,⟨Z2390,Z6043,Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z6899 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4426,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5218,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6200 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3495,(R (R Z7050 u74 74) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),Z4672,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),Z5487,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2823 63),(R (R Z6446 u89 89) u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3719,(R (R Z7224 u82 82) u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R Z7544 u88 88),(R u65 Z62 65)⟩,⟨(R u22 Z1080 22),Z4885,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2291 u76 76),Z5851,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3139 63),(R Z6761 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4194,Z7849,(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5058,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6087,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3294 127),Z6930,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨(R u36 Z1772 36),Z5256,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2655 36),(R Z6244 u89 89),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3553,(R (R Z7091 u74 74) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z786 79),Z4708,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5508,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2881,Z6580,Z2881,Z2881⟩,⟨Z3761,(R (R Z7285 u44 44) u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,Z7735,(R u65 Z130 65)⟩,⟨Z1155,(R Z4916 u76 76),Z1155,Z1155⟩,⟨Z2343,Z5918,Z2343,Z2343⟩,⟨Z3194,(R Z6797 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z374,Z4238,Z374,Z374⟩,⟨(R Z1499 u89 89),Z5099,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2526 113),(R Z6132 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6956 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨Z1885,Z5296,Z1885,Z1885⟩,⟨(R Z2694 u100 100),Z6320,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3615,(R (R Z7163 u44 44) u74 74),Z3615,Z3615⟩⟩,⟨⟨Z917,(R Z4740 u76 76),Z917,Z917⟩,⟨Z2134,Z5688,Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6668,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3831,Z7356,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4108 u76 76),Z7766,(R (R Z193 u76 76) u100 100)⟩,⟨Z1189,(R Z4959 u76 76),Z1189,Z1189⟩,⟨(R Z2370 u38 38),Z6008,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),Z6852,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4342,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5177,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6164 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,(R Z7008 u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),Z4624,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1960 102),Z5439,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2745 113),(R Z6394 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R (R Z7197 u44 44) u82 82),Z3661,Z3661⟩⟩,⟨⟨Z967,Z4772,Z967,Z967⟩,⟨Z2173,Z5740,Z2173,Z2173⟩,⟨(R u63 Z3025 63),Z6704,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3875,(R Z7409 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7451,(R u1 Z18 1)⟩,⟨Z974,Z4780,Z974,Z974⟩,⟨(R (R Z2188 u74 74) u122 122),Z5748,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u127 Z3051 127),(R Z6712 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4120 u76 76),Z7783,(R u1 Z206 1)⟩,⟨(R u22 Z1194 22),(R Z4988 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u102 Z2379 102),(R Z6026 u122 122),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3249 127),Z6871,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4350,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R Z6174 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7029 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5450,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2774 u38 38),(R (R Z6400 u88 88) u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3683,(R (R (R Z7202 u82 82) u88 88) u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),(R Z7527 u88 88),Z35⟩,⟨(R u22 Z1031 22),Z4846,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨(R u92 Z3106 92),(R Z6742 u74 74),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z269 u38 38),Z4169,(R Z7817 u122 122),(R Z269 u38 38)⟩,⟨Z1356,(R Z5040 u76 76),Z1356,Z1356⟩,⟨Z2401,(R Z6050 u89 89),Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z6907 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4444,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6220 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7062 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨Z2029,Z5492,Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6551 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,(R Z7255 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R (R Z7558 u44 44) u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1089 22),Z4895,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2300,Z5863,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6774 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4208,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5066,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2493,Z6095,Z2493,Z2493⟩,⟨(R u127 Z3299 127),(R Z6941 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1814 u100 100),Z5264,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R Z6276 u44 44),Z2665,Z2665⟩,⟨Z3575,(R Z7131 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z794 79),Z4718,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2107,Z5604,Z2107,Z2107⟩,⟨Z2886,(R Z6600 u122 122),Z2886,Z2886⟩,⟨Z3771,(R Z7290 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4064 u76 76),Z7744,(R u36 Z159 36)⟩,⟨(R Z1176 u88 88),(R Z4922 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2349,Z5968,Z2349,Z2349⟩,⟨(R u94 Z3212 94),(R Z6803 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z379 u40 40),Z4244,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5143,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2531 113),(R Z6140 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z6992,Z3394,Z3394⟩⟩,⟨⟨(R Z692 u30 30),Z4538,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1897,Z5303,Z1897,Z1897⟩,⟨(R Z2699 u100 100),(R Z6346 u122 122),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3620,(R (R Z7169 u74 74) u122 122),Z3620,Z3620⟩⟩,⟨⟨Z935,(R Z4750 u76 76),Z935,Z935⟩,⟨Z2143,Z5706,Z2143,Z2143⟩,⟨Z2966,(R Z6684 u44 44),Z2966,Z2966⟩,⟨Z3849,(R Z7389 u44 44),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7478 u122 122),(R u65 Z22 65)⟩,⟨Z982,Z4802,Z982,Z982⟩,⟨(R Z2211 u44 44),Z5752,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6717 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4132,(R (R Z7790 u44 44) u122 122),(R u65 Z221 65)⟩,⟨(R u22 Z1198 22),(R Z5000 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u102 Z2383 102),(R Z6032 u74 74),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z6881,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4358,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1630 u30 30),Z5190,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2551 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R Z7036 u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1969 102),Z5459,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),(R Z6416 u89 89),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3697,(R (R Z7209 u82 82) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,(R Z7533 u88 88),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),Z4854,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,Z5843,Z2241,Z2241⟩,⟨(R u92 Z3116 92),(R Z6749 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u102 Z288 102),Z4176,(R Z7839 u122 122),(R u102 Z288 102)⟩,⟨(R Z1366 u28 28),(R Z5050 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6063,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6914 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4456,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1756 102),Z5244,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2633 113),(R Z6227 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R (R Z7081 u74 74) u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2064 104),Z5500,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2850 127),Z6559,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3742,(R Z7263 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R Z7562 u88 88),(R u65 Z116 65)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4900,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2319,Z5868,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6779 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4212,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5071,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2503,(R (R Z6102 u74 74) u82 82),Z2503,Z2503⟩,⟨Z3318,(R (R Z6946 u88 88) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4504,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1822 36),Z5285,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2678,Z6287,Z2678,Z2678⟩,⟨Z3591,(R (R Z7136 u74 74) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2113,Z5635,Z2113,Z2113⟩,⟨(R u104 Z2899 104),Z6624,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3813,(R (R Z7307 u88 88) u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z173,(R Z4078 u76 76),(R Z7759 u44 44),Z173⟩,⟨Z1181,(R Z4929 u76 76),Z1181,Z1181⟩,⟨Z2355,(R Z5975 u88 88),Z2355,Z2355⟩,⟨(R u94 Z3223 94),(R Z6843 u44 44),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u104 Z392 104),Z4320,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 Z1542 94),Z5147,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2535 113),(R (R Z6151 u44 44) u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z6998,Z3412,Z3412⟩⟩,⟨⟨(R Z697 u30 30),Z4543,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5308,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2707 49),(R Z6362 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R (R Z7183 u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z949,Z4761,Z949,Z949⟩,⟨Z2153,Z5730,Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6692,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3861,(R Z7401 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R (R Z7492 u88 88) u89 89),(R u65 Z26 65)⟩,⟨(R u92 Z1004 92),Z4810,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2218,Z5822,Z2218,Z2218⟩,⟨Z3073,Z6727,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z237 65),Z4144,Z7794,(R u65 Z237 65)⟩,⟨Z1202,(R Z5009 u76 76),Z1202,Z1202⟩,⟨Z2387,Z6038,Z2387,Z2387⟩,⟨(R u127 Z3257 127),(R Z6895 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4366,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1659,Z5211,Z1659,Z1659⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6194 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3489,(R (R Z7047 u74 74) u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),Z4660,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z5463,Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R Z6438 u89 89),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3710,(R (R Z7213 u82 82) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R Z7537 u88 88),(R u1 Z43 1)⟩,⟨Z1075,Z4858,Z1075,Z1075⟩,⟨Z2280,Z5848,Z2280,Z2280⟩,⟨(R u63 Z3127 63),(R Z6755 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4184,(R Z7846 u44 44),(R u15 Z302 15)⟩,⟨Z1387,(R Z5054 u76 76),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6072,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6918 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4468,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨Z3542,(R (R Z7087 u74 74) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5505,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2866,Z6564,Z2866,Z2866⟩,⟨Z3758,(R (R Z7282 u82 82) u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R (R Z7566 u88 88) u122 122),(R u65 Z127 65)⟩,⟨Z1150,(R Z4904 u76 76),Z1150,Z1150⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3182,Z6791,Z3182,Z3182⟩⟩,⟨⟨Z349,Z4230,Z349,Z349⟩,⟨(R Z1471 u30 30),Z5091,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z6118 u74 74) u89 89),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z6953 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5291,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2686,(R Z6298 u89 89),Z2686,Z2686⟩,⟨Z3596,(R (R Z7158 u44 44) u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u22 Z876 22),(R Z4736 u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2130,Z5650,Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6660,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3828,(R Z7316 u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4098 u76 76),Z7763,(R Z190 u100 100)⟩,⟨(R u22 Z1186 22),(R Z4935 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2364,Z5996,Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z6848,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5173,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6156 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,Z7005,Z3432,Z3432⟩⟩,⟨⟨(R u94 Z713 94),Z4550,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u102 Z1956 102),Z5312,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2733 113),(R Z6368 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,(R (R Z7188 u82 82) u88 88),Z3654,Z3654⟩⟩,⟨⟨Z964,Z4767,Z964,Z964⟩,⟨(R Z2159 u44 44),Z5735,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3019 63),(R Z6698 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3868,(R (R Z7406 u44 44) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3931,(R (R Z7499 u88 88) u89 89),(R u65 Z30 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4835,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2225,Z5832,Z2225,Z2225⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6731 u74 74) u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z247,Z4160,(R (R Z7811 u44 44) u122 122),Z247⟩,⟨(R Z1259 u26 26),(R Z5035 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2391 102),Z6044,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3263 127),(R Z6901 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4428,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5219,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6204 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R (R Z7051 u74 74) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),Z4674,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),Z5488,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3721,(R Z7248 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R Z7553 u88 88),(R u65 Z65 65)⟩,⟨(R u22 Z1082 22),Z4886,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5853,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4196,(R Z7850 u122 122),(R u15 Z314 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5060,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2477 u44 44),Z6088,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),(R Z6932 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1791,Z5260,Z1791,Z1791⟩,⟨(R u36 Z2657 36),Z6256,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3560,(R (R Z7092 u74 74) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z787 79),Z4710,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨(R Z2882 u40 40),(R Z6584 u44 44),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3762,(R (R (R Z7286 u44 44) u82 82) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z139,(R Z4052 u76 76),(R Z7736 u44 44),Z139⟩,⟨Z1167,(R Z4917 u76 76),Z1167,Z1167⟩,⟨Z2344,Z5922,Z2344,Z2344⟩,⟨Z3198,(R Z6798 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z375 u40 40),Z4240,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5101,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6134 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6957 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z676,Z4530,Z676,Z676⟩,⟨Z1886,Z5297,Z1886,Z1886⟩,⟨Z2695,Z6338,Z2695,Z2695⟩,⟨Z3616,(R (R Z7164 u44 44) u74 74),Z3616,Z3616⟩⟩,⟨⟨Z922,(R Z4744 u76 76),Z922,Z922⟩,⟨Z2135,Z5689,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6672 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,Z7360,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,(R Z4110 u76 76),(R Z7768 u122 122),Z194⟩,⟨Z1190,(R Z4962 u76 76),Z1190,Z1190⟩,⟨Z2375,(R Z6012 u44 44),Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z6853,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4343,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5178,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6166 u74 74) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7023,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5440,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2750,(R Z6395 u88 88),Z2750,Z2750⟩,⟨Z3666,(R Z7198 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z969,Z4773,Z969,Z969⟩,⟨(R Z2183 u122 122),Z5741,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3037 63),(R Z6705 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3876,(R (R Z7410 u88 88) u122 122),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R Z7452 u122 122),(R u65 Z19 65)⟩,⟨Z976,Z4781,Z976,Z976⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6713 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4122,Z7784,(R u1 Z207 1)⟩,⟨(R u22 Z1195 22),(R Z4995 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2380,(R Z6028 u122 122),Z2380,Z2380⟩,⟨(R u127 Z3250 127),(R Z6875 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z460,Z4352,Z460,Z460⟩,⟨(R (R Z1627 u28 28) u30 30),Z5187,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u49 Z2548 49),(R Z6176 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7031,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),Z4638,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5456,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2782 102),(R Z6410 u89 89),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3684,(R (R Z7205 u82 82) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u76 76),(R Z7528 u88 88),(R u1 Z36 1)⟩,⟨(R u22 Z1032 22),Z4851,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,⟨(R u92 Z3107 92),(R Z6744 u74 74),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u102 Z277 102),Z4170,(R Z7834 u44 44),(R u102 Z277 102)⟩,⟨Z1357,(R Z5041 u76 76),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6051 u89 89),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6908 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4450,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,Z5240,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3527,(R (R Z7067 u74 74) u122 122),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z759 15),Z4684,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5493,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2846 127),Z6553,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3737,(R (R Z7256 u82 82) u122 122),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4026,(R (R Z7559 u44 44) u88 88),(R u1 Z100 1)⟩,⟨(R u22 Z1092 22),Z4897,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z6775,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4209,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5067,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u104 Z2495 104),Z6096,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3300 127),Z6943,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1815 u100 100),Z5265,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),Z6280,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3578,(R (R Z7132 u44 44) u74 74),Z3578,Z3578⟩⟩,⟨⟨(R Z810 u76 76),Z4720,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2108,Z5605,Z2108,Z2108⟩,⟨(R u104 Z2888 104),(R Z6611 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3773,(R (R Z7291 u82 82) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4072 u76 76),(R Z7754 u44 44),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),(R Z4924 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,Z5970,Z2351,Z2351⟩,⟨(R u94 Z3213 94),(R Z6804 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u104 Z383 104),Z4250,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 Z1536 94),Z5144,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2532 113),(R Z6146 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z6995,Z3395,Z3395⟩⟩,⟨⟨(R Z694 u30 30),Z4540,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1899 102),Z5304,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,(R Z6348 u122 122),Z2700,Z2700⟩,⟨Z3632,(R Z7173 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z937,Z4751,Z937,Z937⟩,⟨Z2144,Z5725,Z2144,Z2144⟩,⟨Z2976,(R (R Z6685 u44 44) u122 122),Z2976,Z2976⟩,⟨Z3854,Z7393,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7481 u44 44),(R u65 Z23 65)⟩,⟨Z983,Z4806,Z983,Z983⟩,⟨(R Z2212 u44 44),Z5818,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),Z6721,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4138,Z7791,(R u65 Z225 65)⟩,⟨Z1199,(R Z5005 u76 76),Z1199,Z1199⟩,⟨Z2384,(R Z6034 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z6882 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4360,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1631 u28 28),Z5191,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2568 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R (R Z7038 u74 74) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z4650,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1970 102),Z5460,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R Z6426 u89 89),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3703,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R (R Z7534 u44 44) u88 88),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),Z4855,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2269,Z5844,Z2269,Z2269⟩,⟨(R u92 Z3117 92),(R (R Z6750 u82 82) u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u102 Z291 102),Z4178,(R Z7841 u122 122),(R u102 Z291 102)⟩,⟨(R u92 Z1375 92),(R Z5051 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6064,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6915 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z567,Z4460,Z567,Z567⟩,⟨(R u102 Z1757 102),Z5246,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2634 113),(R Z6228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R (R (R Z7082 u74 74) u88 88) u89 89),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z763 15),Z4694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2065 104),Z5502,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),Z6560,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3745,(R (R Z7278 u44 44) u82 82),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R (R Z7563 u88 88) u122 122),(R u65 Z117 65)⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨Z2321,Z5869,Z2321,Z2321⟩,⟨(R u127 Z3166 127),Z6783,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4222,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z5072,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z6103 u74 74) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z6949 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),Z4506,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1828 36),Z5288,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2680,Z6288,Z2680,Z2680⟩,⟨Z3593,(R Z7139 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,Z5640,Z2115,Z2115⟩,⟨(R u104 Z2902 104),(R Z6626 u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3823,(R Z7310 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z179,(R Z4080 u76 76),(R Z7760 u44 44),Z179⟩,⟨(R u22 Z1183 22),(R Z4930 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2358,(R Z5978 u89 89),Z2358,Z2358⟩,⟨(R Z3224 u122 122),Z6844,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u104 Z394 104),Z4322,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5165,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6152 u44 44) u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z6999,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z705 94),Z4544,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5309,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2719 49),(R Z6363 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7184 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z950,Z4763,Z950,Z950⟩,⟨Z2154,Z5731,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6695,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3863,(R Z7402 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R (R Z7495 u88 88) u89 89),(R u65 Z27 65)⟩,⟨(R u92 Z1005 92),Z4811,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2219,Z5824,Z2219,Z2219⟩,⟨Z3082,Z6728,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),Z4146,(R Z7795 u122 122),(R u65 Z238 65)⟩,⟨Z1207,(R Z5010 u76 76),Z1207,Z1207⟩,⟨(R u102 Z2388 102),Z6040,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),(R Z6897 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5214,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩,⟨Z3491,(R (R (R Z7048 u44 44) u74 74) u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),Z4664,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z5481,Z1990,Z1990⟩,⟨(R u63 Z2815 63),(R Z6440 u89 89),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R (R Z7538 u88 88) u122 122),(R u1 Z44 1)⟩,⟨(R u22 Z1077 22),Z4880,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2289 u100 100),Z5849,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3128 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4186,(R (R Z7847 u44 44) u122 122),(R u15 Z305 15)⟩,⟨(R Z1393 u89 89),(R Z5055 u76 76),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨(R u127 Z3292 127),Z6922,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4470,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u36 Z1770 36),Z5254,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2647,(R Z6238 u88 88),Z2647,Z2647⟩,⟨Z3543,(R (R Z7089 u74 74) u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5506,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2872,(R Z6566 u122 122),Z2872,Z2872⟩,⟨Z3759,(R (R Z7283 u44 44) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R (R Z7625 u44 44) u89 89),(R u65 Z128 65)⟩,⟨Z1153,(R Z4910 u76 76),Z1153,Z1153⟩,⟨Z2340,Z5890,Z2340,Z2340⟩,⟨Z3185,(R (R Z6793 u88 88) u89 89),Z3185,Z3185⟩⟩,⟨⟨Z353,Z4232,Z353,Z353⟩,⟨(R u94 Z1481 94),Z5094,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2524 49),(R Z6130 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z6954 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5294,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2688,Z6310,Z2688,Z2688⟩,⟨Z3613,(R Z7159 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z877 22),(R Z4738 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2131,Z5651,Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6664,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,(R Z7317 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4100 u76 76),Z7764,(R (R Z191 u76 76) u100 100)⟩,⟨Z1187,(R Z4936 u76 76),Z1187,Z1187⟩,⟨Z2367,Z5999,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z6850,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4338,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5174,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6160 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z7006,Z3433,Z3433⟩⟩,⟨⟨(R u94 Z717 94),Z4552,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1957 102),Z5432,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2739 113),(R Z6388 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R Z7192 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z965,Z4769,Z965,Z965⟩,⟨Z2163,Z5736,Z2163,Z2163⟩,⟨(R u63 Z3023 63),(R Z6700 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3873,(R Z7407 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R Z7522 u88 88),(R u65 Z31 65)⟩,⟨Z1023,Z4837,Z1023,Z1023⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6734 u74 74) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u22 Z259 22),Z4164,Z7812,(R u22 Z259 22)⟩,⟨(R Z1260 u26 26),(R Z5037 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2392 102),(R Z6046 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3264,(R Z6902 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z519 15),Z4438,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R (R (R Z7052 u74 74) u82 82) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),Z5489,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,(R (R Z7252 u44 44) u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R Z7555 u88 88),(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),Z4888,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5856,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3151 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4202,(R Z7851 u122 122),(R u15 Z315 15)⟩,⟨(R u92 Z1425 92),Z5061,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R Z2478 u40 40),Z6091,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),(R Z6933 u89 89),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4488,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,Z5261,Z1808,Z1808⟩,⟨(R u36 Z2659 36),Z6260,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3561,(R (R Z7093 u74 74) u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,Z5594,Z2084,Z2084⟩,⟨(R Z2883 u40 40),Z6587,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3763,(R Z7287 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4054 u76 76),Z7737,Z141⟩,⟨Z1168,(R Z4918 u76 76),Z1168,Z1168⟩,⟨Z2345,Z5942,Z2345,Z2345⟩,⟨(R Z3200 u30 30),(R Z6800 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z376 u40 40),Z4241,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u94 Z1529 94),Z5124,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2528 113),(R Z6136 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6958 u88 88) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z678,Z4532,Z678,Z678⟩,⟨(R Z1892 u38 38),Z5299,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),Z6340,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3617,(R (R Z7165 u44 44) u74 74),Z3617,Z3617⟩⟩,⟨⟨Z924,(R Z4747 u76 76),Z924,Z924⟩,⟨Z2136,Z5702,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6675 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3842,(R Z7361 u122 122),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4112 u76 76),Z7772,(R u1 Z195 1)⟩,⟨Z1191,(R Z4963 u76 76),Z1191,Z1191⟩,⟨(R u102 Z2376 102),Z6020,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3244 63),Z6854,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4344,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5183,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z7025,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),Z4630,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5442,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2753,(R Z6396 u88 88),Z2753,Z2753⟩,⟨Z3668,(R Z7199 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z970,Z4776,Z970,Z970⟩,⟨(R (R Z2185 u74 74) u122 122),Z5743,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u127 Z3045 127),(R Z6706 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3878,Z7444,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32193 ok32193)
