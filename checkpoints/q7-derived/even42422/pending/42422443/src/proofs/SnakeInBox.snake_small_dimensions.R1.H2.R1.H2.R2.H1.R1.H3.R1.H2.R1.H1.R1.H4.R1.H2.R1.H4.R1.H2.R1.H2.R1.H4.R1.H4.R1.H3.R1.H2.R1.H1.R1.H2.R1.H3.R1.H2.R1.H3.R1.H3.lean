import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s40281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104933028083) (lf 1062958376529264710) (lf 57349)) (node (lf 86441664369572614215221262) (lf 3309923) (lf 6936804524210208047140) (lf 86441664369572614215221262)) (node (lf 136901614297257) (lf 1008889885857349648) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116164807) (lf 1135007169977434156) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 2751668233) (lf 114852675792889672658419772) (lf 7674611221371986198536) (lf 2751668233)) (node (lf 127005338443943) (lf 83567380365336) (lf 7231970451485188653106) (lf 127005338443943)) (node (lf 1581121) (lf 1116998268757737488) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 8855392014166615818286) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 5435957257) (lf 3260675) (lf 7674584201973245181964) (lf 5435957257)) (node (lf 7315234829) (lf 105557613084716) (lf 9002902928456405270596) (lf 7315234829)) (node (lf 51132727140427) (lf 8855256894083166552088) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852564517) (lf 860264503768612872) (lf 7852564517) (lf 7852564517))) (node (node (lf 3825410069) (lf 3424567) (lf 6789149498030877360148) (lf 3825410069)) (node (lf 16443220147) (lf 1008913531800387648) (lf 16443220147) (lf 16443220147)) (node (lf 16107839694) (lf 864783491727196200) (lf 16107839694) (lf 16107839694)) (node (lf 139104396091621) (lf 860290893927120932) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 1335431) (lf 8121147495) (lf 6789032397843495747592) (lf 1335431)) (node (lf 4362346525) (lf 3252619) (lf 7674728330355460833316) (lf 4362346525)) (node (lf 67623924949035) (lf 864783491727163408) (lf 67623924949035) (lf 67623924949035)) (node (lf 991319) (lf 1135012667535654956) (lf 991319) (lf 991319))) (node (node (lf 5033517067) (lf 139104664395965) (lf 9002839845076273135624) (lf 5033517067)) (node (lf 3825541157) (lf 1008913529116033048) (lf 8117477217419641045042) (lf 3825541157)) (node (lf 1630403) (lf 1135030259721961488) (lf 1630403) (lf 1630403)) (node (lf 1135028616763703452) (lf 1116992771199696950) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 14161436819) (lf 3326221) (lf 7305712370893166362636) (lf 14161436819)) (node (lf 1071961176664260750) (lf 136352529055788) (lf 7674755370644922777670) (lf 1071961176664260750)) (node (lf 51132458639373) (lf 8265123213309972791320) (lf 51132458639373) (lf 51132458639373)) (node (lf 1892551) (lf 1004411577682149384) (lf 1892551) (lf 1892551))) (node (node (lf 3959660571) (lf 3408193) (lf 8117396136133673811988) (lf 3959660571)) (node (lf 1098981675520901268) (lf 138551552344140) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 133604958691475) (lf 8264925063722461151272) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194343) (lf 936853736994242598) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630683653) (lf 70926621122617) (lf 7231790284410349322248) (lf 4630683653)) (node (lf 319523) (lf 95668450910254) (lf 7231925408891845099558) (lf 319523)) (node (lf 35738222026781) (lf 119852807585808) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626206978123) (lf 1117009263874179116) (lf 67626206978123) (lf 67626206978123))) (node (node (lf 42334217707533) (lf 2056439) (lf 7453376393276635529224) (lf 42334217707533)) (node (lf 32438747504683) (lf 107212853313564) (lf 7748515317645549535288) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 6862945483724127797272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564941984) (lf 9298167921729048674362) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10537345173) (lf 3490077) (lf 8707709956493916209164) (lf 10537345173)) (node (lf 4362444817) (lf 1080959579020197934) (lf 4362444817) (lf 4362444817)) (node (lf 131405666967751) (lf 85767007600668) (lf 131405666967751) (lf 131405666967751)) (node (lf 131956832239784) (lf 846753699987947532) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 33537319477269) (lf 3293515) (lf 9002893894868871446548) (lf 33537319477269)) (node (lf 101717107859607) (lf 1008923975214694486) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 9298023796645367906344) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194321) (lf 882810542271004722) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 79187223900077411688054791) (lf 16980598971) (lf 7674584199774221926408) (lf 79187223900077411688054791)) (node (lf 15369314469) (lf 113260637044752) (lf 7231952432688632627242) (lf 15369314469)) (node (lf 16980091067) (lf 1135002771930857488) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 9150404811357684154414) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 5301723147) (lf 8657969249) (lf 6567707499954620760076) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 878307491728326696) (lf 7748515319844572790844) (lf 8633913991695749628042)) (node (lf 663561) (lf 981868287690637336) (lf 663561) (lf 663561)) (node (lf 1925351) (lf 981901273039798348) (lf 1925351) (lf 1925351))) (node (node (lf 10268893331) (lf 3260711) (lf 8707773006888699510796) (lf 10268893331)) (node (lf 11289920815357025861650) (lf 954870335869190202) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192783) (lf 8264979100320919928860) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846250155) (lf 860280997248581652) (lf 16846250155) (lf 16846250155))) (node (node (lf 88521223348365) (lf 3359067) (lf 7674593222366639472676) (lf 88521223348365)) (node (lf 66524279136281) (lf 1135030264486920288) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470319253) (lf 819750793317302316) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1062954527768805432) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 155655) (lf 16980549875) (lf 1098989372571549770) (lf 155655)) (node (lf 1564833) (lf 3260781) (lf 7674674287159932289060) (lf 1564833)) (node (lf 16711688377) (lf 756690501989793808) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951430) (lf 1008908577555300396) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 756688309476966532) (lf 139105067245805) (lf 7231925392399170682888) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 878301993096364056) (lf 7453367409167124955186) (lf 6715398561535624495238)) (node (lf 141300197728441) (lf 131948912148496) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709890977949) (lf 9150666020136072118318) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 5570207763) (lf 3326211) (lf 6936723446222775697420) (lf 5570207763)) (node (lf 59927477723149) (lf 116559171977260) (lf 8707773037675025088580) (lf 59927477723149)) (node (lf 59928551710789) (lf 864774696439644184) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876165) (lf 1004384089891045384) (lf 1876165) (lf 1876165))) (node (node (lf 101715094462601) (lf 3211577) (lf 6789167512429386874900) (lf 101715094462601)) (node (lf 12685090981) (lf 1116999922857476160) (lf 12685090981) (lf 12685090981)) (node (lf 1728595) (lf 963862685005742120) (lf 1728595) (lf 1728595)) (node (lf 138554573168874) (lf 936853736860024868) (lf 138554573168874) (lf 138554573168874)))) (node (node (node (lf 1597579) (lf 7986667575) (lf 7453115184498247565320) (lf 1597579)) (node (lf 6509830169) (lf 3375485) (lf 7674737337554715590692) (lf 6509830169)) (node (lf 103916399648939) (lf 1008898681950502928) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967253) (lf 123151745384492) (lf 8120967253) (lf 8120967253))) (node (node (lf 11476770955) (lf 9445872513900345000124) (lf 7674692286165279014920) (lf 11476770955)) (node (lf 101716168335525) (lf 1135014318682636312) (lf 9002947954557074407474) (lf 101716168335525)) (node (lf 5704884293) (lf 702645107706527768) (lf 5704884293) (lf 5704884293)) (node (lf 778327) (lf 9150666024534118629430) (lf 778327) (lf 778327))) (node (node (lf 10182728842672787832836) (lf 3522833) (lf 6936804511016068513804) (lf 10182728842672787832836)) (node (lf 4362461229) (lf 837765199141748782) (lf 8117504252211544850506) (lf 4362461229)) (node (lf 100344237589254090412032012) (lf 9298167903037351002136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 990896930509520904) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537361547) (lf 3547567) (lf 7305757411287486660628) (lf 10537361547)) (node (lf 1499191) (lf 1008919579315667022) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 7084369471799921393704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 1098983323579875366) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11074084997) (lf 17249018101) (lf 7748299118475156291592) (lf 11074084997)) (node (lf 1368227) (lf 92369915805712) (lf 9002839861568947552294) (lf 1368227)) (node (lf 68723570860061) (lf 138546786959376) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608357357961242) (lf 1117010363385823276) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 81000834017453136196747268) (lf 2023615) (lf 7674755336560062316552) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 981891931620196380) (lf 7674737348549831868472) (lf 90067113590792198824411146)) (node (lf 963883583311200390) (lf 8264898033328603856920) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 876645) (lf 8855365002464456196160) (lf 876645) (lf 876645))) (node (node (lf 14295441557) (lf 3440927) (lf 7674728317161321299980) (lf 14295441557)) (node (lf 7583834153) (lf 1135002774548742190) (lf 7583834153) (lf 7583834153)) (node (lf 8191291231262545068174) (lf 981870486713892892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 891789696731439116) (lf 1925227) (lf 1925227))) (node (node (lf 51131384569869) (lf 3359055) (lf 8707773011286746021908) (lf 51131384569869)) (node (lf 135801968320663) (lf 1117010366271782998) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433477) (lf 1134999473396219944) (lf 7852433477) (lf 7852433477)) (node (lf 17248952529) (lf 936853737799548978) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 13355786375) (lf 16846250171) (lf 6272640657369000624136) (lf 13355786375)) (node (lf 30239321546759) (lf 119859854393360) (lf 7305757423382114566186) (lf 30239321546759)) (node (lf 139101174472861) (lf 1080963973643681808) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555817045) (lf 864786791067549742) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 11745222795) (lf 17249050865) (lf 7453151215494289850380) (lf 11745222795)) (node (lf 7315234859) (lf 981891932425502760) (lf 7453376421863937851452) (lf 7315234859)) (node (lf 58829040082955) (lf 1134990677302935576) (lf 58829040082955) (lf 58829040082955)) (node (lf 1990891) (lf 9150548947436481200212) (lf 1990891) (lf 1990891))) (node (node (lf 12282159251) (lf 3244331) (lf 8707809035685718540300) (lf 12282159251)) (node (lf 12550824083) (lf 1008913531397734458) (lf 12550824083) (lf 12550824083)) (node (lf 7583965261) (lf 8265006121918684200988) (lf 7583965261) (lf 7583965261)) (node (lf 68727060930667) (lf 882810540257738772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 103914386137229) (lf 3539291) (lf 6789167521225479897124) (lf 103914386137229)) (node (lf 66524279021593) (lf 1135039060579942512) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470204565) (lf 954858784151683116) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315731) (lf 1062954528037240892) (lf 16846315731) (lf 16846315731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641205973) (lf 1098993770618060882) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 3457393) (lf 7231970443788607258660) (lf 1564827)) (node (lf 106115288604825) (lf 1008892084880637968) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798001593970114710) (lf 105558217064492) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 92369178402950) (lf 139105067049149) (lf 8707664918298619166728) (lf 92369178402950)) (node (lf 8486322024707295297670) (lf 89620398833688) (lf 8707746006181656166450) (lf 8486322024707295297670)) (node (lf 1153027620231151776) (lf 1080977167783411728) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103322218709) (lf 837769591349788726) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 10134659219) (lf 3178761) (lf 6936741460621285212172) (lf 10134659219)) (node (lf 25841409253391) (lf 123156241842220) (lf 8707800059272789360708) (lf 25841409253391)) (node (lf 59928551710733) (lf 9298023787849274884120) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676901) (lf 860280996443275272) (lf 15906676901) (lf 15906676901))) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 9002776801278559600660) (lf 6789122479188201341064)) (node (lf 16443187365) (lf 113262784528460) (lf 16443187365) (lf 16443187365)) (node (lf 102158438002440724053245970) (lf 1116985074618040360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211051) (lf 1098983323445657636) (lf 7584211051) (lf 7584211051)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 8707493781512778776584) (lf 1089541)) (node (lf 10805813401) (lf 3539325) (lf 8707773020082839044132) (lf 10805813401)) (node (lf 138001260044443) (lf 95660598984720) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120868889) (lf 954876376337989676) (lf 8120868889) (lf 8120868889))) (node (node (lf 11476885643) (lf 1056891) (lf 9002857859474782650376) (lf 11476885643)) (node (lf 12416524455) (lf 107212853051420) (lf 7231970454783723536440) (lf 12416524455)) (node (lf 125357547602052) (lf 7895909108658213191704) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827031) (lf 8855301948771138011194) (lf 1827031) (lf 1827031))) (node (node (lf 10182981046451145187332) (lf 3293461) (lf 7674674273965792755724) (lf 10182981046451145187332)) (node (lf 3154452497) (lf 927848737299611694) (lf 9003074068540780544074) (lf 3154452497)) (node (lf 61028197556295) (lf 6420223628153316507676) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175128745) (lf 1098953083654496264) (lf 16175128745) (lf 16175128745))) (node (node (lf 14698111123) (lf 3293509) (lf 8707709960891962720276) (lf 14698111123)) (node (lf 30239992635415) (lf 1135020368882270286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 7822257249148155150376) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 882810541734133802) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 13221601413) (lf 2056315) (lf 6125057697579801018376) (lf 13221601413)) (node (lf 24741763391493) (lf 95668450738192) (lf 7674728331454972461094) (lf 24741763391493)) (node (lf 68723570745373) (lf 95662612267024) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003542139091) (lf 1135030259721961516) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 9463480452) (lf 2105473) (lf 9002947931467330224136) (lf 9463480452)) (node (lf 102816082649227) (lf 1116982328255512604) (lf 8707773031077955321912) (lf 102816082649227)) (node (lf 581701) (lf 783709901133545496) (lf 581701) (lf 581701)) (node (lf 942183) (lf 9298113881832055013440) (lf 942183) (lf 942183))) (node (node (lf 14295408773) (lf 3178789) (lf 9002893890470824935436) (lf 14295408773)) (node (lf 11216124835161132335144) (lf 963877534855512118) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1712209) (lf 6862972507520915324956) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 945860934504169484) (lf 7181262891) (lf 7181262891))) (node (node (lf 85837127663781805736280076) (lf 3539279) (lf 8707809040083765051412) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 1080983768276009050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 8265096200508301541416) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 13355901063) (lf 68727732084845) (lf 7674593206973476683784) (lf 13355901063)) (node (lf 56628003266567) (lf 131954482479120) (lf 7674728333653995716650) (lf 56628003266567)) (node (lf 532543) (lf 1116994970222805008) (lf 532543) (lf 532543)) (node (lf 68725718605909) (lf 8043645202929371578414) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 13892968591) (lf 17249018081) (lf 9002677717688710758412) (lf 13892968591)) (node (lf 33538124898317) (lf 1116999921246863400) (lf 8117477222917199183932) (lf 33538124898317)) (node (lf 120410416439435) (lf 783709903146827800) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990819) (lf 9150593984532266614870) (lf 1990819) (lf 1990819))) (node (node (lf 14429905047) (lf 3244337) (lf 9003074034455920082956) (lf 14429905047)) (node (lf 133603213598867) (lf 107215269232704) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843418129) (lf 7896161312436369653788) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722466349) (lf 945860935041040404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6936696433977169445004) (lf 3473761) (lf 7674611236765148987428) (lf 6936696433977169445004)) (node (lf 12953526455) (lf 83565836697616) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 1116988373152940076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 909834889686761540) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335429) (lf 16980549845) (lf 5460866824533992112136) (lf 1335429)) (node (lf 8191210140627507527822) (lf 3228021) (lf 8707709969688055742500) (lf 8191210140627507527822)) (node (lf 9150449853405433495704) (lf 92361929850896) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5839167513) (lf 981890277923356716) (lf 5839167513) (lf 5839167513))) (node (node (lf 2885787659) (lf 141304224653501) (lf 7453313342881852227592) (lf 2885787659)) (node (lf 22542605918217) (lf 963859940656201752) (lf 8117459203021131530290) (lf 22542605918217)) (node (lf 581699) (lf 1008923970718318608) (lf 581699) (lf 581699)) (node (lf 1135030266232520916) (lf 7822284278442500816950) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 12013723795) (lf 3457291) (lf 8117333081340843999244) (lf 12013723795)) (node (lf 131403384971407) (lf 131954482479148) (lf 9002956971651933814852) (lf 131403384971407)) (node (lf 59929625501773) (lf 8855392002071987912728) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927719) (lf 860290892048072712) (lf 7449927719) (lf 7449927719))) (node (node (lf 828750302635278472) (lf 3244349) (lf 7453286327881157722132) (lf 828750302635278472)) (node (lf 16443220117) (lf 119859854393420) (lf 16443220117) (lf 16443220117)) (node (lf 133605092925651) (lf 783718699239850024) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449960495) (lf 860290894061338662) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1409392645) (lf 16577781943) (lf 6272559592575707807752) (lf 1409392645)) (node (lf 15100813465) (lf 3441023) (lf 9003001990056021557284) (lf 15100813465)) (node (lf 9224227824150619963546) (lf 5100634128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 991257) (lf 963886874261880876) (lf 991257) (lf 991257))) (node (node (lf 1155085) (lf 2105595) (lf 7748515291257270468616) (lf 1155085)) (node (lf 11342749833) (lf 878301993364799516) (lf 8707709980683172020280) (lf 11342749833)) (node (lf 6912860231) (lf 9297861658262689251352) (lf 6912860231) (lf 6912860231)) (node (lf 141302345474257) (lf 9150539925943575281722) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10537312403) (lf 3375389) (lf 7305757406889440149516) (lf 10537312403)) (node (lf 7583686673) (lf 963877534318641198) (lf 9003074072938827055186) (lf 7583686673)) (node (lf 100949364644900102929432590) (lf 9297915703657241051164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16711983273) (lf 860278797688422412) (lf 16711983273) (lf 16711983273))) (node (node (lf 1286173) (lf 3293511) (lf 7674728321559367811092) (lf 1286173)) (node (lf 93696104730988573316399126) (lf 1080980471888609364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933397) (lf 7822284270745919422504) (lf 5704933397) (lf 5704933397)) (node (lf 7584194641) (lf 1062954526829281322) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1105927) (lf 8255135803) (lf 6936714436824497684488) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 107214866432016) (lf 6936777505910978658346) (lf 88255274378863047984037892)) (node (lf 12953559227) (lf 981880382318559248) (lf 12953559227) (lf 12953559227)) (node (lf 138003407855819) (lf 7084369475098456277038) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 1171471) (lf 8658067521) (lf 9003001974662858768392) (lf 1171471)) (node (lf 837765199679471754) (lf 783718705078321192) (lf 8707854095871248138296) (lf 837765199679471754)) (node (lf 581641) (lf 83567984345112) (lf 581641) (lf 581641)) (node (lf 1925349) (lf 9150666030031676768320) (lf 1925349) (lf 1925349))) (node (node (lf 3691192343) (lf 3309861) (lf 8707754992490189996044) (lf 3691192343)) (node (lf 32439284424723) (lf 1116999922186387510) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523155985) (lf 819740899189112860) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726059) (lf 1062926485121916940) (lf 15906726059) (lf 15906726059))) (node (node (lf 121506572230805) (lf 3293523) (lf 9003074038853966594068) (lf 121506572230805)) (node (lf 35737953558553) (lf 1080987066810892384) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206611) (lf 8855446054063609479208) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332403) (lf 909832140437930040) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1140924421) (lf 68727329366077) (lf 6936741458422261956616) (lf 1140924421)) (node (lf 88859811084653856798556166) (lf 734172511369134104) (lf 6936804531906789441586) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 963875879145439248) (lf 1581247) (lf 1581247)) (node (lf 68725987057741) (lf 9298023799943902789678) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1140957193) (lf 17248821441) (lf 6936714439023520940044) (lf 1140957193)) (node (lf 3020201997) (lf 107214597963820) (lf 8707854098070271393852) (lf 3020201997)) (node (lf 1053955576127045770) (lf 9297942723055982067736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852630117) (lf 105014769737770) (lf 7852630117) (lf 7852630117))) (node (node (lf 1677910037) (lf 3277107) (lf 7231862348601457147924) (lf 1677910037)) (node (lf 12416606357) (lf 963875884313002048) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192721) (lf 9298275991627431346204) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630434348) (lf 860278799299035172) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 8117414155484147122316) (lf 3162467) (lf 7453286336677250744356) (lf 8117414155484147122316)) (node (lf 106115288719529) (lf 864774695634010128) (lf 106115288719529) (lf 106115288719529)) (node (lf 5839151175) (lf 954863182198259756) (lf 5839151175) (lf 5839151175)) (node (lf 13724936103172250681428) (lf 1062957277017636932) (lf 13724936103172250681428) (lf 13724936103172250681428)))))) (node (node (node (node (node (lf 90117) (lf 136905641320661) (lf 1098987173548294214) (lf 90117)) (node (lf 1319067) (lf 3342691) (lf 7231952429390097743908) (lf 1319067)) (node (lf 136901614297241) (lf 1080947480969019408) (lf 136901614297241) (lf 136901614297241)) (node (lf 118211661586583) (lf 864793387331960876) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 79790579942186610048679940) (lf 114852675792889672658288700) (lf 8707628889501600137224) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 107212584615960) (lf 7748479285549995622450) (lf 127005875314855)) (node (lf 4362575929) (lf 1135012667535654928) (lf 4362575929) (lf 4362575929)) (node (lf 68725718491165) (lf 8855446057362144362542) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 8117306059743079727116) (lf 82209907356971112272592904)) (node (lf 33538124849165) (lf 107215269134380) (lf 7674755369545411149892) (lf 33538124849165)) (node (lf 59928820162635) (lf 9150404799263056248856) (lf 59928820162635) (lf 59928820162635)) (node (lf 6778560549) (lf 666607515869544456) (lf 6778560549) (lf 6778560549))) (node (node (lf 3825410057) (lf 3473719) (lf 7231871355800711905300) (lf 3825410057)) (node (lf 12013838485) (lf 1080969474624847936) (lf 12013838485) (lf 12013838485)) (node (lf 131956429430990) (lf 92364077367336) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135039063399416036) (lf 882810541331480612) (lf 1135039063399416036) (lf 1135039063399416036)))) (node (node (node (lf 1597575) (lf 8121147447) (lf 6936606350433440595976) (lf 1597575)) (node (lf 6509830173) (lf 3449251) (lf 8117450188125295378468) (lf 6509830173)) (node (lf 94902964506261946789871642) (lf 92364077334544) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 712729) (lf 113254932774956) (lf 712729) (lf 712729))) (node (node (lf 80396297311661228071944203) (lf 139104127525053) (lf 7231970428395444469768) (lf 80396297311661228071944203)) (node (lf 2751766537) (lf 1080971123154092056) (lf 9002920932959310135346) (lf 2751766537)) (node (lf 1663171) (lf 1117024657037197328) (lf 1663171) (lf 1663171)) (node (lf 1135030266232471708) (lf 9150539923744552026166) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 7748434236364146507923) (lf 3375377) (lf 7748434228663000907788) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 138549404860460) (lf 8707773038774536716358) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 9298140881439586730008) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892519) (lf 909832137216704520) (lf 1892519) (lf 1892519))) (node (node (lf 6107144219) (lf 3440961) (lf 8707691946493453205524) (lf 6107144219)) (node (lf 1098979476094877844) (lf 954876383787122766) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 133605361377491) (lf 8855220874082240544808) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 945860936248999974) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 4630814725) (lf 8121131065) (lf 7305577260705321746440) (lf 4630814725)) (node (lf 352291) (lf 107212584452112) (lf 9002812839971183280166) (lf 352291)) (node (lf 68723839311931) (lf 123151745122320) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398212635) (lf 1135023662652096556) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 42334217805837) (lf 2056431) (lf 7674737322161552801800) (lf 42334217805837)) (node (lf 32438613270539) (lf 927848736091652124) (lf 8117450199120411656248) (lf 32438613270539)) (node (lf 127008023109831) (lf 7084306412609045069848) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005126304) (lf 1008911876090331200) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 117108525703317) (lf 3522845) (lf 9002857861673805905932) (lf 117108525703317)) (node (lf 7583834157) (lf 1080971124630487086) (lf 7583834157) (lf 7583834157)) (node (lf 114912858267791) (lf 927827290380140572) (lf 114912858267791) (lf 114912858267791)) (node (lf 136354878750888) (lf 860290892316508172) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 33537050976269) (lf 3342667) (lf 8707754996888236507156) (lf 33537050976269)) (node (lf 135802102669479) (lf 1008923977362178134) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820741) (lf 927833887450169384) (lf 6241820741) (lf 6241820741)) (node (lf 17248952557) (lf 1004410480989077554) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 9597689991) (lf 16846315739) (lf 8117306057544056471560) (lf 9597689991)) (node (lf 1026913085091496068) (lf 113262784528400) (lf 7674674290458467172394) (lf 1026913085091496068)) (node (lf 139100906021021) (lf 864791188308672528) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029609626) (lf 7084387489496965791790) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 3154239495) (lf 8657969217) (lf 6789068428839538032652) (lf 3154239495)) (node (lf 3020251173) (lf 107213658619944) (lf 8117450201319434911804) (lf 3020251173)) (node (lf 1663051) (lf 1008889885857513496) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 1080987063388209228) (lf 1990887) (lf 1990887))) (node (node (lf 10268893319) (lf 3326247) (lf 9002920912068589207564) (lf 10268893319)) (node (lf 12550856883) (lf 963877535123947578) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412305) (lf 9150422815860589019164) (lf 53331750412305) (lf 53331750412305)) (node (lf 15772246187) (lf 860285395295158292) (lf 15772246187) (lf 15772246187))) (node (node (lf 121506840682645) (lf 3391835) (lf 8707610890496253411364) (lf 121506840682645)) (node (lf 35737953443865) (lf 1117024659922944112) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206597) (lf 837765192095219756) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1098983324787834936) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 155659) (lf 139104933028069) (lf 945870283775557712) (lf 155659)) (node (lf 1826977) (lf 3309933) (lf 8117396144929766834212) (lf 1826977)) (node (lf 12416524441) (lf 85764859985936) (lf 12416524441) (lf 12416524441)) (node (lf 999917328870719638) (lf 1080966172666970156) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 83572078723204) (lf 139105067245789) (lf 7305712368694143107080) (lf 83572078723204)) (node (lf 8486322024707362447522) (lf 878304192119652376) (lf 7674728338052042227762) (lf 8486322024707362447522)) (node (lf 869299194305118368) (lf 136347495530512) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766869) (lf 9298239972726016966702) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 5570224147) (lf 3350935) (lf 7674593209172499939340) (lf 5570224147)) (node (lf 1433647) (lf 116561319460908) (lf 9002920942854914785348) (lf 1433647)) (node (lf 42336231399437) (lf 8265006119719660945432) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876133) (lf 860277697908342792) (lf 1876133) (lf 1876133))) (node (node (lf 88520954912905) (lf 3277113) (lf 6936741465019331723284) (lf 88520954912905)) (node (lf 12685090965) (lf 1135012670153392192) (lf 12685090965) (lf 12685090965)) (node (lf 50033618231379) (lf 981877083783659560) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554371817700) (lf 945860936114782244) (lf 138554371817700) (lf 138554371817700)))) (node (node (node (lf 1335443) (lf 16712130803) (lf 7674476113383164837896) (lf 1335443)) (node (lf 4362346513) (lf 3391869) (lf 8707755005684329529380) (lf 4362346513)) (node (lf 103916399583387) (lf 1080956277062172688) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510256153) (lf 131948912148524) (lf 6510256153) (lf 6510256153))) (node (node (lf 13624254603) (lf 9445872513899808129212) (lf 7748479262460251439112) (lf 13624254603)) (node (lf 92919941079177) (lf 756694358065217564) (lf 9002956961756329164850) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 6420169582758764707864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 864793388137316410) (lf 778319) (lf 778319))) (node (node (lf 10182981046451145187346) (lf 3178773) (lf 7231952416195958210572) (lf 10182981046451145187346)) (node (lf 3154485265) (lf 864786796906020910) (lf 8707800062571324244042) (lf 3154485265)) (node (lf 100344827939109294114947084) (lf 9150666008041444212760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1062954524547579912) (lf 16577781927) (lf 16577781927))) (node (node (lf 12550643867) (lf 3178821) (lf 7453331363877431509012) (lf 12550643867)) (node (lf 31339772796967) (lf 1080977171206242382) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 8855256902879259574312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 860285396771553322) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221568645) (lf 16712114361) (lf 8117233999950018412552) (lf 13221568645)) (node (lf 1400995) (lf 107213658325008) (lf 7231970444888118886438) (lf 1400995)) (node (lf 35738221912093) (lf 819750793317302288) (lf 35738221912093) (lf 35738221912093)) (node (lf 104576584825608357357895706) (lf 1080983764853276716) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81000834017453136398098436) (lf 1958111) (lf 8707773004689676255240) (lf 81000834017453136398098436)) (node (lf 90068884532267570048622626) (lf 1008895937198424092) (lf 8707755016679445807160) (lf 90068884532267570048622626)) (node (lf 1035941177349128326) (lf 8855193843688383250456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 942181) (lf 7896161332227578953792) (lf 942181) (lf 942181))) (node (node (lf 10537312389) (lf 3473695) (lf 7748515293456293724172) (lf 10537312389)) (node (lf 7583637521) (lf 1135014320159031342) (lf 7583637521) (lf 7583637521)) (node (lf 8781650092566125297806) (lf 1008892084880769052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976939) (lf 891817738975625228) (lf 7449976939) (lf 7449976939))) (node (node (lf 85835946946058649289785356) (lf 3408207) (lf 9002920916466635718676) (lf 85835946946058649289785356)) (node (lf 7010591510958326464662) (lf 1117010368419266646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 8265069178910537269288) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731837136) (lf 945860937054306354) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 11208351879) (lf 16846119099) (lf 6567788562548890320904) (lf 11208351879)) (node (lf 56628540153895) (lf 123156241842192) (lf 7453331375972059414570) (lf 56628540153895)) (node (lf 16980091037) (lf 1116992771199516688) (lf 16980091037) (lf 16980091037)) (node (lf 53332555817037) (lf 7600923345159537033262) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 13892706443) (lf 17249050849) (lf 7748299120674179547148) (lf 13892706443)) (node (lf 33538124898341) (lf 1008898686447255592) (lf 7674737350748855124028) (lf 33538124898341)) (node (lf 99740291179273090748661770) (lf 6715398552731947221016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925315) (lf 8855446078252865290324) (lf 1925315) (lf 1925315))) (node (node (lf 14429642899) (lf 3260715) (lf 9002956940865608237068) (lf 14429642899)) (node (lf 16308986035) (lf 1080966176089964602) (lf 16308986035) (lf 16308986035)) (node (lf 5436448785) (lf 8855301932278463594524) (lf 5436448785) (lf 5436448785)) (node (lf 62129722712141) (lf 891817739512496148) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 121506572181645) (lf 3318163) (lf 6936741473815424745508) (lf 121506572181645)) (node (lf 11511308769138242404392) (lf 1135043458626453624) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098999269653364932) (lf 963865983540641836) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315699) (lf 1098983325056270396) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1106053) (lf 16712114405) (lf 1062970471157170268) (lf 1106053)) (node (lf 1237135) (lf 3482023) (lf 7305757420083579682852) (lf 1237135)) (node (lf 136902151184553) (lf 1080949679992307728) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510272597) (lf 927847081589604396) (lf 6510272597) (lf 6510272597))) (node (node (lf 92369178402948) (lf 141304224719085) (lf 9002812823478508863496) (lf 92369178402948)) (node (lf 1384489) (lf 107212584878104) (lf 9002893911361545863218) (lf 1384489)) (node (lf 1153027620231119008) (lf 1117005965339246608) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890928797) (lf 7822257256844736544822) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 10403094675) (lf 3211529) (lf 7231889365801174908940) (lf 10403094675)) (node (lf 61026049810471) (lf 123158389325868) (lf 9002947964452679057476) (lf 61026049810471)) (node (lf 51132727140421) (lf 1116976278525280280) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443547845) (lf 860285394489851912) (lf 16443547845) (lf 16443547845))) (node (node (lf 720660063086346376) (lf 3506491) (lf 6936777493816350752788) (lf 720660063086346376)) (node (lf 16443187349) (lf 116561319460940) (lf 16443187349) (lf 16443187349)) (node (lf 102158438020455122562727954) (lf 1134999473395957800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211047) (lf 860280998456541222) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 872488965) (lf 16577880279) (lf 9002641686692668473352) (lf 872488965)) (node (lf 12953329821) (lf 3359103) (lf 8707800041680603316260) (lf 12953329821)) (node (lf 7010609527555859234970) (lf 100059182366736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 991329) (lf 1008919572671741996) (lf 991329) (lf 991329))) (node (node (lf 13624369291) (lf 1056879) (lf 7305793433487435923464) (lf 13624369291)) (node (lf 11342766217) (lf 783715955829489692) (lf 7453331383668640809016) (lf 11342766217)) (node (lf 1026937276495052932) (lf 8043483061248158040088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827023) (lf 9150449853951027707962) (lf 1827023) (lf 1827023))) (node (node (lf 86321931657363) (lf 3326229) (lf 8117396131735627300876) (lf 86321931657363)) (node (lf 7583686697) (lf 954858789453594670) (lf 8707854109065387671632) (lf 7583686697)) (node (lf 100949364644900102929465414) (lf 7084306414808068325404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16711999657) (lf 1099000913752653832) (lf 16711999657) (lf 16711999657))) (node (node (lf 12550627467) (lf 3342661) (lf 9002857866071852417044) (lf 12550627467)) (node (lf 65424633258023) (lf 963886881576763476) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820755) (lf 8855274917277769089064) (lf 6241820755) (lf 6241820755)) (node (lf 1974385) (lf 909832139498405930) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074183301) (lf 8389615723) (lf 6272631650169745866760) (lf 11074183301)) (node (lf 55528357437477) (lf 107214061027344) (lf 8707745999584586399782) (lf 55528357437477)) (node (lf 11658900736126696767532) (lf 927837185984806928) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 121510733439131) (lf 1117024657037197356) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 10470137994) (lf 8658067577) (lf 8707809033486695284744) (lf 10470137994)) (node (lf 129205167055019) (lf 1116999920441557020) (lf 9002920936257845018680) (lf 129205167055019)) (node (lf 4765294601) (lf 819738698689380376) (lf 4765294601) (lf 4765294601)) (node (lf 942187) (lf 9150548936441364922432) (lf 942187) (lf 942187))) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 7453376395475658784780) (lf 7822122132367603810436)) (node (lf 11216124825265393434640) (lf 1008913531129298998) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5436465229) (lf 7084333436405832597532) (lf 5436465229) (lf 5436465229)) (node (lf 16040960235) (lf 990896930777956364) (lf 16040960235) (lf 16040960235))) (node (node (lf 85837127663780156267462668) (lf 3162451) (lf 9002956945263654748180) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 1080983770423492698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 9150539916047970631720) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 860290895269298232) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13356032135) (lf 70926889558125) (lf 9002758780282980319240) (lf 13356032135)) (node (lf 56628540137479) (lf 136352529055760) (lf 8707746001783609655338) (lf 56628540137479)) (node (lf 516155) (lf 105558217064464) (lf 516155) (lf 516155)) (node (lf 68725718605901) (lf 8265006131814288850990) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 927837190347636870) (lf 17249018049) (lf 6125057699778824273932) (lf 927837190347636870)) (node (lf 59927477723179) (lf 1135014319756378152) (lf 8707773033276978577468) (lf 59927477723179)) (node (lf 129206509461643) (lf 7600842268271616311320) (lf 129206509461643) (lf 129206509461643)) (node (lf 1597603) (lf 9150666047623862812768) (lf 1597603) (lf 1597603))) (node (node (lf 7896026202252887867526) (lf 3162419) (lf 6272631656766815633428) (lf 7896026202252887867526)) (node (lf 8929061901273685835922) (lf 927848738507571264) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7584096337) (lf 9150539909450900865052) (lf 7584096337) (lf 7584096337)) (node (lf 68726792233005) (lf 990896931314827284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8117288054694580748428) (lf 3490145) (lf 8707628904894762926116) (lf 8117288054694580748428)) (node (lf 12416639145) (lf 783709901133381648) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 1135002771930857516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 1004417079266902084) (lf 68727597867093) (lf 68727597867093))))) (node (node (node (node (lf 1597573) (lf 9298276040563618513108) (lf 6051162634893771505672) (lf 1597573)) (node (lf 1318945) (lf 3277173) (lf 9002857874867945439268) (lf 1318945)) (node (lf 1531963) (lf 783718697226534928) (lf 1531963) (lf 1531963)) (node (lf 794711) (lf 1008911876090232876) (lf 794711) (lf 794711))) (node (node (lf 5033271307) (lf 141304224522429) (lf 7674674271766769500168) (lf 5033271307)) (node (lf 3825541159) (lf 963877532842246168) (lf 9002902918560800620594) (lf 3825541159)) (node (lf 614467) (lf 1117010363385823248) (lf 614467) (lf 614467)) (node (lf 1008927827197329564) (lf 8855301946572114755638) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 14161207443) (lf 3178765) (lf 8707628891700623392780) (lf 14161207443)) (node (lf 131403384938639) (lf 136347495268387) (lf 8707854102468317904964) (lf 131403384938639)) (node (lf 51132727140365) (lf 9150539907251877609496) (lf 51132727140365) (lf 51132727140365)) (node (lf 6912794663) (lf 846751503112175624) (lf 6912794663) (lf 6912794663))) (node (node (lf 828750302635262088) (lf 3277117) (lf 7674647256766074994708) (lf 828750302635262088)) (node (lf 16443023509) (lf 123158389325900) (lf 16443023509) (lf 16443023509)) (node (lf 118211795902611) (lf 7600842277067709333544) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927727) (lf 882810541465698342) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 2483134469) (lf 16577650871) (lf 6567707497755597504520) (lf 2483134469)) (node (lf 15101075617) (lf 3473791) (lf 9003074047650059616292) (lf 15101075617)) (node (lf 9224227823600260169882) (lf 113254932512784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900407449786155032) (lf 981901273039798316) (lf 12691900407449786155032) (lf 12691900407449786155032))) (node (node (lf 42333143932939) (lf 2105591) (lf 8117450172732132589576) (lf 42333143932939)) (node (lf 12416524425) (lf 837759151358033948) (lf 7305793459875714990136) (lf 12416524425)) (node (lf 5302181895) (lf 756688303235072024) (lf 5302181895) (lf 5302181895)) (node (lf 123709890896033) (lf 9298113878533520130106) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 117108525670547) (lf 3391773) (lf 7453331359479384997900) (lf 117108525670547)) (node (lf 4362444841) (lf 981891932828155950) (lf 9003074078436385194076) (lf 4362444841)) (node (lf 114912858300615) (lf 783712100156801052) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712081577) (lf 860280996711710732) (lf 16712081577) (lf 16712081577))) (node (node (lf 15944730714125) (lf 3342663) (lf 7748515297854340235284) (lf 15944730714125)) (node (lf 101717107957927) (lf 1117009268907638868) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 8265006128515753967656) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242064) (lf 1098983323848310826) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 2617319431) (lf 16980599027) (lf 7231862342004387381256) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 105564055535632) (lf 7231925411090868355114) (lf 10773348921001831055364)) (node (lf 106115557187741) (lf 1008901980485435408) (lf 106115557187741) (lf 106115557187741)) (node (lf 120410684874907) (lf 7822239238048180518958) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 3154255887) (lf 8658034801) (lf 9003074032256896827400) (lf 3154255887)) (node (lf 1053944579064422562) (lf 878301994170105896) (lf 7305793462074738245692) (lf 1053944579064422562)) (node (lf 663621) (lf 927825091356885016) (lf 663621) (lf 663621)) (node (lf 1990885) (lf 9298239982621621616704) (lf 1990885) (lf 1990885))) (node (node (lf 5838675991) (lf 3326245) (lf 7674755338759085572108) (lf 5838675991)) (node (lf 63225878470707) (lf 864793393975787578) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223439) (lf 7822239228152575868956) (lf 6510223439) (lf 6510223439)) (node (lf 16040943819) (lf 1098983321835044876) (lf 16040943819) (lf 16040943819))) (node (node (lf 103914386186381) (lf 3342675) (lf 6272640672762163413028) (lf 103914386186381)) (node (lf 66524816023607) (lf 1080987068958376032) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330785941) (lf 9150593959243499175976) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 936853738202202168) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 22541666230281) (lf 68727329235005) (lf 7231889363602151653384) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 878287699444989976) (lf 7231952437086679138354) (lf 88859811120682653817520134)) (node (lf 1564859) (lf 981890277923356688) (lf 1564859) (lf 1564859)) (node (lf 53332555702301) (lf 1116988373153185838) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 44531361882121) (lf 9482761497348356702400) (lf 7231862344203410636812) (lf 44531361882121)) (node (lf 7315234853) (lf 102265520603180) (lf 7453376426261984362564) (lf 7315234853)) (node (lf 1053962173196812426) (lf 6863008534118911098904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693637) (lf 107764958093380) (lf 7315693637) (lf 7315693637))) (node (node (lf 18143619751945) (lf 3309875) (lf 8707601874500905631764) (lf 18143619751945)) (node (lf 16443187379) (lf 963877535526600768) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353743) (lf 783718697226567720) (lf 132506252353743) (lf 132506252353743)) (node (lf 110016824868412175078228012) (lf 860280998322323492) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8117414157133615890572) (lf 3195235) (lf 7674647265562168016932) (lf 8117414157133615890572)) (node (lf 106115288719513) (lf 83567984181264) (lf 106115288719513) (lf 106115288719513)) (node (lf 7986667603) (lf 1008906378532012076) (lf 7986667603) (lf 7986667603)) (node (lf 13724918087124272316500) (lf 1098986074036666436) (lf 13724918087124272316500) (lf 13724918087124272316500)))))) (node (node (node (node (node (lf 155653) (lf 16712114419) (lf 990902981514461258) (lf 155653)) (node (lf 1319063) (lf 3178861) (lf 7305739405685070168100) (lf 1319063)) (node (lf 12953526441) (lf 1116976278524854288) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164759) (lf 102259682132012) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001325703) (lf 114852675792889672121417788) (lf 9002776794681489833992) (lf 92919001325703)) (node (lf 100617059360903) (lf 783715955561054232) (lf 9002857882564526833714) (lf 100617059360903)) (node (lf 96718788228421268288241696) (lf 113254932774928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890978005) (lf 9150593962542034059310) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 1204243) (lf 3293443) (lf 8707601870102859120652) (lf 1204243)) (node (lf 59927477723173) (lf 13086851116) (lf 7748542345840383574084) (lf 59927477723173)) (node (lf 44535388921869) (lf 7084387477402337886232) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 860268901815189512) (lf 1941733) (lf 1941733))) (node (node (lf 84626873552489231146975240) (lf 3506487) (lf 9002758786880050085908) (lf 84626873552489231146975240)) (node (lf 16443138213) (lf 1080971125838446656) (lf 16443138213) (lf 16443138213)) (node (lf 131956429430990) (lf 927833887449907240) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135039063399416036) (lf 891817740586237988) (lf 1135039063399416036) (lf 1135039063399416036)))) (node (node (node (lf 1204363) (lf 7986798679) (lf 7231754255613330292744) (lf 1204363)) (node (lf 2214797329) (lf 3187075) (lf 8707745998485074772004) (lf 2214797329)) (node (lf 94905178124558541550665754) (lf 927833887449874448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120885273) (lf 116553870311468) (lf 8120885273) (lf 8120885273))) (node (node (lf 9597722763) (lf 9445872513900345131228) (lf 7305757404690416893960) (lf 9597722763)) (node (lf 31338833158153) (lf 1116982327987077144) (lf 7748569357542543196210) (lf 31338833158153)) (node (lf 1728707) (lf 1135039055815114768) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 9298113876334496874550) (lf 794719) (lf 794719))) (node (node (lf 1220629) (lf 3408145) (lf 8707664920497642422284) (lf 1220629)) (node (lf 8781505959233624260750) (lf 138551552344108) (lf 8707800060372300988486) (lf 8781505959233624260750)) (node (lf 59929625468941) (lf 8855446045267516456984) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911047) (lf 1004417075240370184) (lf 16040911047) (lf 16040911047))) (node (node (lf 6107389979) (lf 3506497) (lf 9002839851673342902292) (lf 6107389979)) (node (lf 1098981675118133396) (lf 963883583041880142) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 120410953375891) (lf 9150368779262130241576) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194287) (lf 990896932522786854) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9463472261) (lf 16712130805) (lf 7453151213295266594824) (lf 9463472261)) (node (lf 417827) (lf 89620666875920) (lf 6936804525309719674918) (lf 417827)) (node (lf 33539064438813) (lf 131948911886352) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961290) (lf 1008923970718318636) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 81000834017446539126980612) (lf 2056383) (lf 8707754990291166740488) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 954870333855924252) (lf 8707746009480191049784) (lf 58827831877675)) (node (lf 118211393151111) (lf 7822176175558769311768) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153045214564843680) (lf 1080969471202000960) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10268876933) (lf 3359007) (lf 7305793435686459179020) (lf 10268876933)) (node (lf 7583670289) (lf 1116988376039227438) (lf 7583670289) (lf 7583670289)) (node (lf 131405532717255) (lf 954848888547016732) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355549855912) (lf 846753702135431180) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 51129237020685) (lf 3375437) (lf 9002902902068126203924) (lf 51129237020685)) (node (lf 100617327796375) (lf 1080981569252753494) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852499029) (lf 1008898681950797864) (lf 7852499029) (lf 7852499029)) (node (lf 16175177937) (lf 891817741525762098) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 10134560903) (lf 16846315707) (lf 8707601867903835865096) (lf 10134560903)) (node (lf 1368103) (lf 116561319460880) (lf 8707691958588081111082) (lf 1368103)) (node (lf 12953559197) (lf 954863182198259728) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956382669815962) (lf 7822257252446690033710) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 5301723143) (lf 8657838145) (lf 6936642381429482881036) (lf 5301723143)) (node (lf 4094009387) (lf 927848736896958504) (lf 8707746011679214305340) (lf 4094009387)) (node (lf 50033081294923) (lf 1080947480969183256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 9150593980134220103758) (lf 1892547) (lf 1892547))) (node (node (lf 12282175639) (lf 3162411) (lf 8117504218126684389388) (lf 12282175639)) (node (lf 12282388627) (lf 981891933633462330) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434513) (lf 9297996768450533867548) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224444023324234301610) (lf 860288693830090772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 103914654638221) (lf 3473755) (lf 9002758795676143108132) (lf 103914654638221)) (node (lf 66524816023593) (lf 1117024662070427760) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330671253) (lf 864786790262095916) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 882810542942093372) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 548875) (lf 139104933028053) (lf 990906280049344592) (lf 548875)) (node (lf 1269911) (lf 3342701) (lf 8707691955289546227748) (lf 1269911)) (node (lf 16711622825) (lf 783712100156669968) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951382) (lf 1116994970222805036) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 92368171745412) (lf 139105067180253) (lf 7748434226463977652232) (lf 92368171745412)) (node (lf 8486285992611741450374) (lf 864780748853870616) (lf 7748515314347014651954) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 138546787221520) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 121510733455517) (lf 9298276001523035996206) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 5570256915) (lf 3408135) (lf 8707610877302113878028) (lf 5570256915)) (node (lf 3154468903) (lf 117660831105068) (lf 7748569367438147846212) (lf 3154468903)) (node (lf 59929625469003) (lf 8855301930079440338968) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443613413) (lf 1004392885984198664) (lf 16443613413) (lf 16443613413))) (node (node (lf 101715094446217) (lf 3359035) (lf 7231889370199221420052) (lf 101715094446217)) (node (lf 16443220153) (lf 1135012667535679552) (lf 16443220153) (lf 16443220153)) (node (lf 50033483997203) (lf 1008898681950535720) (lf 50033483997203) (lf 50033483997203)) (node (lf 138554573168868) (lf 990896932388569124) (lf 138554573168868) (lf 138554573168868)))) (node (node (node (lf 1597587) (lf 16712130791) (lf 7748263089678137262088) (lf 1597587)) (node (lf 6509830161) (lf 3416479) (lf 9002902910864219226148) (lf 6509830161)) (node (lf 138001394393259) (lf 1116985074618007568) (lf 138001394393259) (lf 138001394393259)) (node (lf 991317) (lf 136347495530540) (lf 991317) (lf 991317))) (node (node (lf 11476787339) (lf 9335178535360133824700) (lf 8117414143935113560072) (lf 11476787339)) (node (lf 11342766245) (lf 878294296783290396) (lf 9003001997752602951730) (lf 11342766245)) (node (lf 125358554259650) (lf 6715317487938654404632) (lf 125358554259650) (lf 125358554259650)) (node (lf 1843423) (lf 7822284280641524072506) (lf 1843423) (lf 1843423))) (node (node (lf 10182981044251920580612) (lf 3227925) (lf 7305739392490930634764) (lf 10182981044251920580612)) (node (lf 7583686701) (lf 878307492130979886) (lf 8707809069770579001418) (lf 7583686701)) (node (lf 1695823) (lf 9298275989428408090648) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 1098953083654234120) (lf 15503777959) (lf 15503777959))) (node (node (lf 14698127515) (lf 3227973) (lf 7674692292762348781588) (lf 14698127515)) (node (lf 65424767508531) (lf 1080977173353726030) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929206032956583854226) (lf 9150404808059149271080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 860288695306485802) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 17249018041) (lf 8707529810309797806088) (lf 10000375941)) (node (lf 1466531) (lf 10939105296) (lf 7305757421183091310630) (lf 1466531)) (node (lf 68723839311917) (lf 837765192095219728) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584825607806998102042) (lf 1080987063388209196) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 85771370446980) (lf 1958079) (lf 9002920909869565952008) (lf 85771370446980)) (node (lf 90068884478223274941366282) (lf 1008913529384468508) (lf 7674755362948341383224) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 9150341748868272947224) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827459) (lf 8855392024062220468288) (lf 827459) (lf 827459))) (node (node (lf 117108525670533) (lf 3490079) (lf 8117450174931155845132) (lf 117108525670533)) (node (lf 7583834129) (lf 878307492667850806) (lf 7583834129) (lf 7583834129)) (node (lf 8781650092566125265038) (lf 1080949679992438812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742795) (lf 909832137485139980) (lf 7315742795) (lf 7315742795))) (node (node (lf 85837127537679366701088780) (lf 3457359) (lf 9002947938064399990804) (lf 85837127537679366701088780)) (node (lf 9076653869361651925158) (lf 1135024766928781398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852433429) (lf 8855364989270316662824) (lf 7852433429) (lf 7852433429)) (node (lf 1990771) (lf 990896933328093234) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 13355835527)) (node (lf 30239724199943) (lf 123158389325840) (lf 7674692304856976687146) (lf 30239724199943)) (node (lf 1135012671898730652) (lf 864793387331960848) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057755) (lf 7822284274044454305838) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11745222791) (lf 17249050817) (lf 8117234002149041668108) (lf 11745222791)) (node (lf 24741897609229) (lf 1008913530189774888) (lf 8707755018878469062716) (lf 24741897609229)) (node (lf 99740291233316286277107722) (lf 6862972505321892069400) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925283) (lf 9150593983432754987092) (lf 1925283) (lf 1925283))) (node (node (lf 12282159239) (lf 3309867) (lf 8707854071681992327180) (lf 12282159239)) (node (lf 102816619585683) (lf 1080971125435793466) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 9150449837458353291292) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930637) (lf 909832138022010900) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 121508719730837) (lf 3375457) (lf 7231889378995314442276) (lf 121508719730837)) (node (lf 11511308765289750265880) (lf 702645106632753168) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 990909030104334484) (lf 1008901980485435436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1138821) (lf 16712114389) (lf 1098999268176199772) (lf 1138821)) (node (lf 1564823) (lf 3506545) (lf 7453331372673524531236) (lf 1564823)) (node (lf 136902151184537) (lf 1116978477548142608) (lf 136902151184537) (lf 136902151184537)) (node (lf 712789) (lf 954868679756480556) (lf 712789) (lf 712789))) (node (node (lf 1138699) (lf 141304224719069) (lf 7231952413996934955016) (lf 1138699)) (node (lf 2751782949) (lf 927848735823216664) (lf 7453376416366379712562) (lf 2751782949)) (node (lf 1597507) (lf 963886874261880848) (lf 1597507) (lf 1597507)) (node (lf 139103322218653) (lf 9150422830154240180278) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 12013707411) (lf 3227913) (lf 7305676342096147333132) (lf 12013707411)) (node (lf 96218744414351) (lf 131952334995500) (lf 8117513256112264724548) (lf 96218744414351)) (node (lf 59928820162629) (lf 7896161310237346398232) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 860288693024784392) (lf 15369543845) (lf 15369543845))) (node (node (lf 828750302635278484) (lf 3522875) (lf 7231925398996240449556) (lf 828750302635278484)) (node (lf 12684927125) (lf 117653516156963) (lf 12684927125) (lf 12684927125)) (node (lf 102158438020456222074355730) (lf 6862972514117985091624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 6051198663690790535176) (lf 1409359877)) (node (lf 15100813469) (lf 3383707) (lf 9002947946860493013028) (lf 15100813469)) (node (lf 9224227824150620029098) (lf 102258474057744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794649) (lf 1080977167783411756) (lf 794649) (lf 794649))) (node (node (lf 13624500363) (lf 1007727) (lf 7453367386077380771848) (lf 13624500363)) (node (lf 101716168319113) (lf 878297595318222876) (lf 7748479288848530505784) (lf 101716168319113)) (node (lf 1630279) (lf 8264843990133075312664) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 9298023806540972556346) (lf 1843297) (lf 1843297))) (node (node (lf 10268876947) (lf 3408153) (lf 8707691942095406694412) (lf 10268876947)) (node (lf 4362461201) (lf 954858784151855150) (lf 9003074071839315427408) (lf 4362461201)) (node (lf 100948774286038799349235726) (lf 756690504405811228) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712081637) (lf 860268902083624972) (lf 16712081637) (lf 16712081637))) (node (node (lf 14698373275) (lf 3211591) (lf 7305793440084505690132) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 981901280086278228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933445) (lf 864783492532666408) (lf 5704933445) (lf 5704933445)) (node (lf 7584211053) (lf 936853737262678058) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 13221666949) (lf 8389615707) (lf 6567779555349635563528) (lf 13221666949)) (node (lf 10773096719422698307588) (lf 107214597963792) (lf 9002893904764476096550) (lf 10773096719422698307588)) (node (lf 11658900734477227884572) (lf 954858784151683088) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 138003542139083) (lf 1135039055815114796) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 85771370446980) (lf 8658067569) (lf 9002956938666584981512) (lf 85771370446980)) (node (lf 129204361715851) (lf 92369915838504) (lf 8707800052675719594040) (lf 129204361715851)) (node (lf 663623) (lf 837753097467297816) (lf 663623) (lf 663623)) (node (lf 106994141370981130044981282) (lf 9298122889031309770816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1237015) (lf 3227941) (lf 7674737324360576057356) (lf 1237015)) (node (lf 11216124835160998084624) (lf 1080963977066709046) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 53331750412365) (lf 8264925057125391384604) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846266603) (lf 1062926485121654796) (lf 16846266603) (lf 16846266603))) (node (node (lf 85837127663781805736230924) (lf 3227987) (lf 8707854076080038838292) (lf 85837127663781805736230924)) (node (lf 1515577) (lf 1117012567442522202) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 8265105207707556298792) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 882810542673657912) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1122313) (lf 70926889558077) (lf 6567806576947399835656) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 138549404860432) (lf 7674737340853250474026) (lf 88858040197222780681601030)) (node (lf 516151) (lf 927847081589604368) (lf 516151) (lf 516151)) (node (lf 51133398229021) (lf 8855301942174068244526) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 1140973581) (lf 17248952545) (lf 6272631652368769122316) (lf 1140973581)) (node (lf 59926403964941) (lf 95668450738220) (lf 8707800054874742849596) (lf 59926403964941)) (node (lf 1053962173398212802) (lf 8264925054926368129048) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8929278100447367282850) (lf 105013293342740) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1253401) (lf 3195187) (lf 6567779561946705330196) (lf 1253401)) (node (lf 12685090995) (lf 954868679756505152) (lf 12685090995) (lf 12685090995)) (node (lf 6510223377) (lf 9150548916650155622428) (lf 6510223377) (lf 6510223377)) (node (lf 110016824881924623630630956) (lf 1062954525352886292) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 7231925407792333471780) (lf 8117414157133615939732)) (node (lf 12416639129) (lf 819738698689216528) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653250196) (lf 864791188308672556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389332) (lf 945863686705791044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 6272523563778688778248) (lf 1138823)) (node (lf 2214830105) (lf 3309941) (lf 7305793448880598712356) (lf 2214830105)) (node (lf 33539064487979) (lf 819747494782369808) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967255) (lf 1080969471201902636) (lf 8120967255) (lf 8120967255))) (node (node (lf 2885804043) (lf 139104664527069) (lf 8117396129536604045320) (lf 2885804043)) (node (lf 2751782921) (lf 981891931351760920) (lf 7674755359649806499890) (lf 2751782921)) (node (lf 680003) (lf 1080987063388209168) (lf 680003) (lf 680003)) (node (lf 9298167940976811344028) (lf 9150449851752004452406) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 12013756563) (lf 3244301) (lf 6936777489418304241676) (lf 12013756563)) (node (lf 855780147877691534) (lf 136350381572140) (lf 9003002007648207601732) (lf 855780147877691534)) (node (lf 59928820162573) (lf 8265105198911463276568) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 882810539452432392) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 3350935) (lf 7748434233061047418900) (lf 1269787)) (node (lf 846777896962130068) (lf 131954482479180) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 133605361361107) (lf 7822203205952626606120) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 891817740720455718) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 4630618117) (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 4630618117)) (node (lf 1008911880453062808) (lf 3506559) (lf 6789167522324991524902) (lf 1008911880453062808)) (node (lf 1548349) (lf 116553870049296) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1008922871206674476) (lf 1794139) (lf 1794139))) (node (node (lf 24740957921293) (lf 2105583) (lf 8707745983091911983112) (lf 24740957921293)) (node (lf 828755251310133384) (lf 864780749122306076) (lf 7453367412465659838520) (lf 828755251310133384)) (node (lf 6912925767) (lf 6420223625954293252120) (lf 6912925767) (lf 6912925767)) (node (lf 1153045214564942032) (lf 9150548933142830039098) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14295408787) (lf 3440925) (lf 7674692288364302270476) (lf 14295408787)) (node (lf 3020234769) (lf 1008901984982138926) (lf 3020234769) (lf 3020234769)) (node (lf 131405666967755) (lf 837755296490553372) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355549855972) (lf 860285394758287372) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 33537051025429) (lf 3162443) (lf 8117450179329202356244) (lf 33537051025429)) (node (lf 101717107957911) (lf 1135023667417153620) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 8855301938875533361192) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 860288695843356722) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4764803079) (lf 16980599019) (lf 7305649318299359805448) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 107215269134352) (lf 9002812842170206535722) (lf 10773348923200854310916)) (node (lf 139101174472891) (lf 1080959575597105168) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675210) (lf 8264961095818015064110) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 5301739535) (lf 8658034785) (lf 6051198665889813790732) (lf 5301739535)) (node (lf 1053937981793255562) (lf 878304193193394216) (lf 7453367414664683094076) (lf 1053937981793255562)) (node (lf 5436383241) (lf 954846689523761176) (lf 5436383241) (lf 5436383241)) (node (lf 1876163) (lf 9298276011418640646208) (lf 1876163) (lf 1876163))) (node (node (lf 5838659591) (lf 3162407) (lf 7748542315054057996300) (lf 5838659591)) (node (lf 11289668611578869858322) (lf 878307492936286266) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965263) (lf 7084387479601361141788) (lf 7583965263) (lf 7583965263)) (node (lf 16040943787) (lf 860277698713649172) (lf 16040943787) (lf 16040943787))) (node (node (lf 121506572230797) (lf 3539287) (lf 6789149506826970382372) (lf 121506572230797)) (node (lf 31339772715033) (lf 1117015863829921888) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470319301) (lf 9150666016837537234984) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 945860937456959544) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1677860873) (lf 68726792364093) (lf 7305676339897124077576) (lf 1677860873)) (node (lf 100617059377319) (lf 878294296514854936) (lf 7305739413381651562546) (lf 100617059377319)) (node (lf 1564855) (lf 1008911876090232848) (lf 1564855) (lf 1564855)) (node (lf 68725987057693) (lf 8265069182209072152622) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 5435957261) (lf 3162371) (lf 7305649320498383061004) (lf 5435957261)) (node (lf 4094009357) (lf 107214866432044) (lf 7674737355146901635140) (lf 4094009357)) (node (lf 8634058124478159274122) (lf 7084369463003828371480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693605) (lf 115461539487826) (lf 7315693605) (lf 7315693605))) (node (node (lf 31337759285257) (lf 3326259) (lf 9002749779680795328532) (lf 31337759285257)) (node (lf 12685041829) (lf 981891934036115520) (lf 12685041829) (lf 12685041829)) (node (lf 131956429430990) (lf 819747494782402600) (lf 131956429430990) (lf 131956429430990)) (node (lf 110016824881924623227781164) (lf 860285396368900132) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 270363) (lf 3228003) (lf 8707664933691781955620) (lf 270363)) (node (lf 136902151184567) (lf 927825091356721168) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839151127) (lf 1080963973643681836) (lf 5839151127) (lf 5839151127)) (node (lf 13724936101522781798484) (lf 1004417079401119814) (lf 13724936101522781798484) (lf 13724936101522781798484)))))) (node (node (node (node (node (lf 90119) (lf 139104664576213) (lf 1062960575552520266) (lf 90119)) (node (lf 1319055) (lf 3244397) (lf 7453313358275015016484) (lf 1319055)) (node (lf 12953526425) (lf 1134990677302771728) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 954865381221548076) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001325701) (lf 114852675792886373586534460) (lf 6936777487219280986120) (lf 92919001325701)) (node (lf 127005875364007) (lf 878297595049787416) (lf 7305793456577180106802) (lf 127005875364007)) (node (lf 106115557171361) (lf 123151745384464) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103322218715) (lf 9298167915131978907694) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 3422724115) (lf 3318163) (lf 9002749775282748817420) (lf 3422724115)) (node (lf 59926403915789) (lf 113262784528428) (lf 8117477227315245695044) (lf 59926403915789)) (node (lf 51132458688581) (lf 9150422813661565763608) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007269) (lf 666607518017028104) (lf 2007269) (lf 2007269))) (node (node (lf 84122774184073) (lf 3522871) (lf 6567806583544469602324) (lf 84122774184073)) (node (lf 16443138197) (lf 1116998271643877440) (lf 16443138197) (lf 16443138197)) (node (lf 16107962577) (lf 954855485616783400) (lf 16107962577) (lf 16107962577)) (node (lf 131957302051044) (lf 909832139095752740) (lf 131957302051044) (lf 131957302051044)))) (node (node (node (lf 1335435) (lf 7986798647) (lf 7305541231908302716936) (lf 1335435)) (node (lf 4362346521) (lf 3219847) (lf 9002893903664964468772) (lf 4362346521)) (node (lf 94905178124558541550600218) (lf 954855485616750608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794709) (lf 117653516156972) (lf 794709) (lf 794709))) (node (node (lf 10403029131) (lf 9445872513900345131196) (lf 7453331357280361742344) (lf 10403029131)) (node (lf 3825541129) (lf 1116999920173121560) (lf 8117504239017405317170) (lf 3825541129)) (node (lf 1613893) (lf 1135043453861691408) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 9150593966940080570422) (lf 778331) (lf 778331))) (node (node (lf 46731190542357) (lf 3457297) (lf 9002812825677532119052) (lf 46731190542357)) (node (lf 3154485289) (lf 819750800632234030) (lf 9003074066341757288518) (lf 3154485289)) (node (lf 100344827939109294114947140) (lf 9150593950447406153752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537361555) (lf 3522881) (lf 7231970434992514236436) (lf 10537361555)) (node (lf 1098981675520786580) (lf 1008919577168183374) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8929206034056162730178) (lf 9297942731852075089960) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 1062954526560845862) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 10000343173) (lf 16712130745) (lf 7674512142180183867400) (lf 10000343173)) (node (lf 1351843) (lf 107212852920336) (lf 7674674288259443916838) (lf 1351843)) (node (lf 68723570860077) (lf 136347495268368) (lf 68723570860077) (lf 68723570860077)) (node (lf 104575551798932480008470554) (lf 1080981565829988396) (lf 104575551798932480008470554) (lf 104575551798932480008470554))) (node (node (lf 81000834017453136398098442) (lf 2023663) (lf 9002902895471056437256) (lf 81000834017453136398098442)) (node (lf 32438747488267) (lf 963877533110681628) (lf 9002893914660080746552) (lf 32438747488267)) (node (lf 1035945575865442498) (lf 7895963151853741735960) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 843877) (lf 1135012667535753280) (lf 843877) (lf 843877))) (node (node (lf 117108257235077) (lf 3408159) (lf 7453367388276404027404) (lf 117108257235077)) (node (lf 4362412049) (lf 1116999921649516590) (lf 4362412049) (lf 4362412049)) (node (lf 8781650092566125297862) (lf 963856087935975452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355549839528) (lf 882810539720867852) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 51131384569877) (lf 3457357) (lf 8117477200926966628372) (lf 51131384569877)) (node (lf 135801968418983) (lf 1080981571400237142) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820693) (lf 1080956277062467624) (lf 6241820693) (lf 6241820693)) (node (lf 141303419347153) (lf 909832140035276850) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11208302727) (lf 16846250203) (lf 9002749773083725561864) (lf 11208302727)) (node (lf 30239724216359) (lf 117660831105040) (lf 7231970447087142141994) (lf 30239724216359)) (node (lf 16980123837) (lf 1008906378532012048) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8264979110216524578862) (lf 1810525) (lf 1810525))) (node (node (lf 5301985295) (lf 17249050873) (lf 7231790286609372577804) (lf 5301985295)) (node (lf 3020251149) (lf 963877533915988008) (lf 9002893916859104002108) (lf 3020251149)) (node (lf 50032947060747) (lf 1116976278525018136) (lf 50032947060747) (lf 50032947060747)) (node (lf 1892515) (lf 8265105231896812109908) (lf 1892515) (lf 1892515))) (node (node (lf 14429659287) (lf 3195179) (lf 8707800028486463782924) (lf 14429659287)) (node (lf 16308953267) (lf 1008908582051905594) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 7822284264148849655836) (lf 6510223437) (lf 6510223437)) (node (lf 1941613) (lf 860290892853379092) (lf 1941613) (lf 1941613))) (node (node (lf 121506840682637) (lf 3490139) (lf 6567806592340562624548) (lf 121506840682637)) (node (lf 66524816023577) (lf 1135039058432458864) (lf 66524816023577) (lf 66524816023577)) (node (lf 134705007206549) (lf 95662612267052) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 945860937725395004) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 286739) (lf 16980582645) (lf 1062964973599031378) (lf 286739)) (node (lf 1269903) (lf 3285391) (lf 9002839860469435924516) (lf 1269903)) (node (lf 16711622809) (lf 864776894657298448) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553853078) (lf 1135009369000722476) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 756688309476966532) (lf 139105067180221) (lf 8117369107938839773192) (lf 756688309476966532)) (node (lf 8486322021408760414342) (lf 878307490654584856) (lf 8117450195821876772914) (lf 8486322021408760414342)) (node (lf 9445602264933595545760) (lf 1008919572671741968) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139103053766813) (lf 7084387493895012302902) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 5570453523) (lf 3457287) (lf 6789167508031340363788) (lf 5570453523)) (node (lf 3154436111) (lf 119859854393388) (lf 8117504248913009967172) (lf 3154436111)) (node (lf 51132458688525) (lf 9150449835259330035736) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676933) (lf 860278797419986952) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715631349897) (lf 3391803) (lf 8707628896098669903892) (lf 101715631349897)) (node (lf 12416491669) (lf 1135014321366990912) (lf 12416491669) (lf 12416491669)) (node (lf 102158438020456222141603906) (lf 1080956277062205480) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1957999) (lf 1062954526426628132) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 16712130775) (lf 8117197971152999383048) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 3506557) (lf 8117477209723059650596) (lf 6510092321)) (node (lf 138001260109995) (lf 1134999473395925008) (lf 138001260109995) (lf 138001260109995)) (node (lf 696345) (lf 138546787221548) (lf 696345) (lf 696345))) (node (node (lf 13624270987) (lf 9445872510601273245884) (lf 8707709954294892953608) (lf 13624270987)) (node (lf 101716168335497) (lf 89620667007004) (lf 9003074055346641010738) (lf 101716168335497)) (node (lf 116561454579844) (lf 7084252369413516525592) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827035) (lf 8265006138411358617658) (lf 1827035) (lf 1827035))) (node (node (lf 10182981046450943836164) (lf 3277077) (lf 7453313345080875483148) (lf 10182981046450943836164)) (node (lf 4362461225) (lf 107214061273134) (lf 8707854105766852788298) (lf 4362461225)) (node (lf 44535523139655) (lf 756690502258327580) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712081639) (lf 1098983321566609416) (lf 16712081639) (lf 16712081639))) (node (node (lf 12550627475) (lf 3260741) (lf 7748479269057321205780) (lf 12550627475)) (node (lf 31339772698647) (lf 1117005970372755534) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929206034056095482002) (lf 7084387486198430908456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 860290894329774122) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 11074117765) (lf 1153058410315284664) (lf 9002677715489687502856) (lf 11074117765)) (node (lf 1351717) (lf 13086588944) (lf 8707709970787567370278) (lf 1351717)) (node (lf 68723839311901) (lf 864786790262095888) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733439179) (lf 1117015860944044076) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 85771370446980) (lf 9445859000902036996286) (lf 8707800026287440527368) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 1080971123422527516) (lf 8117477220718175928376) (lf 90068884532266470469812234)) (node (lf 5436399685) (lf 9297915701458217795608) (lf 5436399685) (lf 5436399685)) (node (lf 876647) (lf 9150539929242110165056) (lf 876647) (lf 876647))) (node (node (lf 14295474325) (lf 3522847) (lf 8707745985290935238668) (lf 14295474325)) (node (lf 11215908652483279650832) (lf 107214598144054) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 8781650092016033906830) (lf 1116978477548273692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742763) (lf 936853735249412108) (lf 7315742763) (lf 7315742763))) (node (node (lf 85837127663781805736280084) (lf 3490127) (lf 8117513229723985657876) (lf 85837127663781805736280084)) (node (lf 9076653869361651925142) (lf 1008926176385433690) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 7896161319033439420456) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 1062954527366152242) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208417415) (lf 2072701) (lf 6936723444023752441864) (lf 11208417415)) (node (lf 56628540203047) (lf 131952334995472) (lf 8707709972986590625834) (lf 56628540203047)) (node (lf 1564735) (lf 1008908577555300368) (lf 1564735) (lf 1564735)) (node (lf 53332555816989) (lf 7896071250339426730030) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 13892706439) (lf 17249018097) (lf 8707529812508821061644) (lf 13892706439)) (node (lf 59926403964965) (lf 1080956280485314600) (lf 7748542341442337062972) (lf 59926403964965)) (node (lf 129207314800843) (lf 7084333434206809341976) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990851) (lf 9150666041026793046100) (lf 1990851) (lf 1990851))) (node (node (lf 14429642887) (lf 3326251) (lf 9003001976861882023948) (lf 14429642887)) (node (lf 133603213631667) (lf 1116999922454822970) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 9298023790048298139676) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930605) (lf 936853735786283028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 121508719730829) (lf 3408225) (lf 7305676355290286866468) (lf 121508719730829)) (node (lf 11511308769138242289688) (lf 756688302966505488) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1098999269653364884) (lf 1080959575597105196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 1004411581708681284) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 1099008064269221996) (lf 1204357)) (node (lf 1826959) (lf 3178869) (lf 7674692301558441803812) (lf 1826959)) (node (lf 136901614182553) (lf 1134992876326060048) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120885333) (lf 963875879145439276) (lf 8120885333) (lf 8120885333))) (node (node (lf 1006739467) (lf 141304224653533) (lf 7305739390291907379208) (lf 1006739467)) (node (lf 31338833174565) (lf 954870333587488792) (lf 7748524321546269409330) (lf 31338833174565)) (node (lf 565315) (lf 1080980466318344208) (lf 565315) (lf 565315)) (node (lf 139103053717661) (lf 864791189114060854) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 14161191059) (lf 3293449) (lf 7674611223571009454092) (lf 14161191059)) (node (lf 131403384971431) (lf 131948912074796) (lf 8707809066472044118084) (lf 131403384971431)) (node (lf 44535388872717) (lf 8265096191712208519192) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 846751500964691976) (lf 1892455) (lf 1892455))) (node (node (lf 828746454143238280) (lf 3178813) (lf 7305712375291212873748) (lf 828746454143238280)) (node (lf 16443220133) (lf 117660831105100) (lf 16443220133) (lf 16443220133)) (node (lf 120410953392339) (lf 7084333443002902364200) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 2483101701) (lf 16577781975) (lf 6124985639985762959368) (lf 2483101701)) (node (lf 12953329817) (lf 3408255) (lf 8707854084876131860516) (lf 12953329817)) (node (lf 9224227824150620029082) (lf 105557411594256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967193) (lf 1117005965339246636) (lf 8120967193) (lf 8120967193))) (node (node (lf 7453250302387237781643) (lf 115457138689183988937637950) (lf 7674728314962298044424) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 819744752848519196) (lf 8117414170323392626744) (lf 12416524453)) (node (lf 5839118407) (lf 9150287705672744402968) (lf 5839118407) (lf 5839118407)) (node (lf 106390194929471084095471648) (lf 1135009369000869946) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 117108257235091) (lf 3424537) (lf 7231970430594467725324) (lf 117108257235091)) (node (lf 7583834159) (lf 954870335063883822) (lf 9003002015344788996178) (lf 7583834159)) (node (lf 100949364644900102929465358) (lf 8855193845887406506012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175112361) (lf 860277698176778252) (lf 16175112361) (lf 16175112361))) (node (node (lf 8043618171440365453450) (lf 3260743) (lf 7453367392674450538516) (lf 8043618171440365453450)) (node (lf 93696104730989123407757334) (lf 1008922877850550356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433491) (lf 7600923341861002149928) (lf 7852433491) (lf 7852433491)) (node (lf 8657969261) (lf 945860936517435434) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 13221798021) (lf 8389615675) (lf 6789140484234552836104) (lf 13221798021)) (node (lf 10773348923201055662114) (lf 102265520603152) (lf 8707800042780114944038) (lf 10773348923201055662114)) (node (lf 11658900736126696652828) (lf 963865983540641808) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 121510733373595) (lf 1135043453861691436) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 10470137988) (lf 8658067553) (lf 8707854069482969071624) (lf 10470137988)) (node (lf 129205167022219) (lf 107213658357800) (lf 9002956965054864048184) (lf 129205167022219)) (node (lf 5436399625) (lf 864774695634173976) (lf 5436399625) (lf 5436399625)) (node (lf 1892581) (lf 8855446067257749012544) (lf 1892581) (lf 1892581))) (node (node (lf 1677910023) (lf 3260709) (lf 7748524300655548481548) (lf 1677910023)) (node (lf 1466419) (lf 1080971125167358006) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 8855220867485170778140) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726091) (lf 1062954524816015372) (lf 15906726091) (lf 15906726091))) (node (node (lf 86322065875085) (lf 3277139) (lf 9003001981259928535060) (lf 86322065875085)) (node (lf 35737953558569) (lf 1135026965952036954) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330785989) (lf 9150548923247225389096) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332435) (lf 891817741928415288) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1140924423) (lf 68727329366109) (lf 6789167505832317108232) (lf 1140924423)) (node (lf 88859811120685952419553314) (lf 138551552344080) (lf 8707800044979138199594) (lf 88859811120685952419553314)) (node (lf 516143) (lf 954868679756480528) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 9150449847353957941294) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1140973577) (lf 17248952513) (lf 6789140486433576091660) (lf 1140973577)) (node (lf 4094009381) (lf 100066497314860) (lf 9002956967253887303740) (lf 4094009381)) (node (lf 981897982089117834) (lf 8855220865286147522584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1876069) (lf 105014501302310) (lf 1876069) (lf 1876069))) (node (node (lf 13745439023113) (lf 3227955) (lf 6789140490831622602772) (lf 13745439023113)) (node (lf 12416606373) (lf 954870336271843392) (lf 12416606373) (lf 12416606373)) (node (lf 7583965201) (lf 9150593952646429409308) (lf 7583965201) (lf 7583965201)) (node (lf 110016382146554406048989228) (lf 1098983322371915796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 8117414157133615939724) (lf 3539297) (lf 7305712384087305895972) (lf 8117414157133615939724)) (node (lf 16711622839) (lf 837753097467133968) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 100060658843692) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 990899682979577924) (lf 13724936103172250681444) (lf 13724936103172250681444))))) (node (node (node (node (lf 1204359) (lf 8121147507) (lf 6567671468958578475016) (lf 1204359)) (node (lf 2214830097) (lf 3342709) (lf 7453367401470543560740) (lf 2214830097)) (node (lf 32439015923739) (lf 837761893560287248) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272537) (lf 1116998268757737516) (lf 6510272537) (lf 6510272537))) (node (node (lf 2885902347) (lf 139104664527037) (lf 8707691939896383438856) (lf 2885902347)) (node (lf 31338833174537) (lf 1008895936929988632) (lf 7748542335944778924082) (lf 31338833174537)) (node (lf 1614019) (lf 1117015860944044048) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520860) (lf 9298023804341949300790) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 14161240211) (lf 3293453) (lf 7231925394598193938444) (lf 14161240211)) (node (lf 1071961176664260774) (lf 136347495456812) (lf 9003074065242245660740) (lf 1071961176664260774)) (node (lf 59929625468997) (lf 9150548914451132366872) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023655) (lf 891817738707189768) (lf 2023655) (lf 2023655))) (node (node (lf 1946378251) (lf 3375425) (lf 9002812830075578630164) (lf 1946378251)) (node (lf 1098981675520901284) (lf 136352529055820) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 120410819158163) (lf 7895990182247599030312) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 909832139229970470) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483200005) (lf 2039929) (lf 6936642379230459625480) (lf 2483200005)) (node (lf 303139) (lf 3539327) (lf 6936741474914936373286) (lf 303139)) (node (lf 35738222026797) (lf 117653515894800) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398278219) (lf 1080980466318344236) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 42333143965709) (lf 2105535) (lf 9002893888271801679880) (lf 42333143965709)) (node (lf 1400875) (lf 878307490923020316) (lf 7674728341350577111096) (lf 1400875)) (node (lf 56630687883271) (lf 6715371531134182948888) (lf 56630687883271) (lf 56630687883271)) (node (lf 1013431976714698912) (lf 9298122885732774887482) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 86321931657349) (lf 3473693) (lf 7748479264659274694668) (lf 86321931657349)) (node (lf 7583670313) (lf 1008913530592428078) (lf 7583670313) (lf 7583670313)) (node (lf 114912858300559) (lf 864776894657429532) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664420122792) (lf 860288693293219852) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 18143888187405) (lf 3244363) (lf 8707745989688981749780) (lf 18143888187405)) (node (lf 135802102669491) (lf 981902379597906006) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 9150449844055423057960) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107217) (lf 860290894866645042) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4765048839) (lf 16980599003) (lf 7453223270889304653832) (lf 4765048839)) (node (lf 11342749829) (lf 13086851088) (lf 6936804527508742930474) (lf 11342749829)) (node (lf 12685107357) (lf 1116988373152940048) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 8855256906177794457646) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 3154239499) (lf 8658034753) (lf 6272559594774731063308) (lf 3154239499)) (node (lf 1053944578863022218) (lf 864783498371137576) (lf 7674728343549600366652) (lf 1053944578863022218)) (node (lf 565257) (lf 963853888912719896) (lf 565257) (lf 565257)) (node (lf 1876131) (lf 1008919572671742028) (lf 1876131) (lf 1876131))) (node (node (lf 5838921751) (lf 3211559) (lf 8117477196528920117260) (lf 5838921751)) (node (lf 11289920813158002606098) (lf 107214866579514) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465169) (lf 7822257242551085383708) (lf 5436465169) (lf 5436465169)) (node (lf 16846250187) (lf 860278798225293332) (lf 16846250187) (lf 16846250187))) (node (node (lf 121508719730843) (lf 3293529) (lf 6936723459416915230756) (lf 121508719730843)) (node (lf 66524279136297) (lf 1117015865977405536) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112149942421) (lf 9298239969427482083368) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 990896933730746424) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2751602697) (lf 114852675792889672658419804) (lf 7453250292487068925960) (lf 2751602697)) (node (lf 96218610196615) (lf 89620398571544) (lf 9002839868166017318962) (lf 96218610196615)) (node (lf 1564847) (lf 1080969471201902608) (lf 1564847) (lf 1564847)) (node (lf 51132995575837) (lf 9150512897748741242926) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 2214731785) (lf 3219847) (lf 7453223273088327909388) (lf 2214731785)) (node (lf 7315365933) (lf 105564055535660) (lf 8707755023276515573828) (lf 7315365933)) (node (lf 44535388921925) (lf 7822239225953552613400) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852564549) (lf 134153237332063) (lf 7852564549) (lf 7852564549))) (node (node (lf 1677893641) (lf 3359031) (lf 6272640663966070390804) (lf 1677893641)) (node (lf 12685041813) (lf 1008911880586788928) (lf 12685041813) (lf 12685041813)) (node (lf 15034097870) (lf 837761893560320040) (lf 15034097870) (lf 15034097870)) (node (lf 139104396091627) (lf 860288694903832612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221199) (lf 3260771) (lf 9002812838871671652388) (lf 221199)) (node (lf 101717107875993) (lf 963853888912556048) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038389123694614) (lf 1116992771199516716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936103172250566740) (lf 945864786217418822) (lf 13724936103172250566740) (lf 13724936103172250566740)))))))
set_option maxRecDepth 524288 in
private def p40281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac360443788f610daa44c203041a0642a43c049290b019c044548384721b02a40c74f01321b541668a0312df26744b74dada9020f8c1ec8daca90336fc1ee8e9c9a07340c66683d71a1d51fe08b85aca8fb51dca3c547b86e600bc16881b3087151e6033828ea8ef1cac39388ce86bf09141af547584620642a39c44508963aca6b9cd731d72110476745ab894a045c2d5547190c210da9f0c8e927c151be25285aa922f27ac48b546d84921c8c145546b88f208dc233848e887311ec21c546988f6218421c54678ec602d416f54658d2a161a191c47f0645518e23c823309155186a30911105d24502a30c2ff05ca446a9a9c2fd26a5517e18f945d8f5a1ea437a4d75848602641674cb19962188c31c8d749963516c3108cb09aeb35d472480bd193532c66588bff017a337aa2dccb728b3301405e8ce6a8af060c0bf90e2892723e42495455a8aa515c8a6850922d9515ea2a94570a0e453aa2bc50d28ab45848af851f228d514e28d85170a0a4c1aa28c0fd02024082a27d07702fe4622a26c1670c19512e287850b2635512601e9442a88f080c1068192a88b090c05082cea8871bec25549b193d626c2a20c203041a0662a1fc109007e17049d089d7a73604b2498c9eb1261096e380823f13ae274c5078a2512ae285c12d943d87d21feaa1dc9b312672674499543980ae035aa1bc6e10dc621b29aec72d26b950d6382872304c550ce23c88f90476123aa18c8f904761242234c46911da1242a17c8d9090950b635288e10af21adaa15c6f910f21deaa14c6fd0e9e090c04c93b3059a25944a854278e161c1491254258f7242daa11c7b9244150864b9892aa83f098c47388ce8d8b23e4362541d908e2134467533581420b324b9ca2512e51b16356823b0d89489e91387010dfa4c7a913d2250df2489a0cdc19b26221bfc99a419b8df21bec9894197832e08140cd43b588ea0ed2a0dc70b01ad50661dd935ca82f1c2ca0ac04f01ad504e05584f6a82306b40d484f6a81f1ac43c6802f034e0862a06c6a50d6e0734a05c9ef127728b449d540982ce0662131c85d10b61bd206bc24704c5034e069801501ad0a36124828ca80f02ac27c535d84924d72a02c47911e60ff424953fda80a4c449fe9302a80b5014285850922cd5016995852322b5500e3af84f909ea009c43186f4a80311e424953ff8346192a9fec5110a1245222a5c6b301e2152a9fdc0ab09f54fe6431859d0cc14fde85b90cf0a4640aa9fac8e7119e216c3af86f4a7e74fcc988852122cd4fce28f852522914fc692b852322154fbe8b293330a464c3a9f6c7050eae1e1a9f5c9a513e727d44f953e9809a044401753e782ca08dc1fd8198a7cb21640d28424a7c711ec43493e18f3e233a9efc6ad0d261b029eec6af08f621ac46744b180aa12c20fdc23b092507e60fc820303f54f2636a93c90ef54f6e2ea8107025d244e4a98a2712254f663d287caa7af08fc4a8825aa7ab218446753d391d222929e8c23f04b54f3e5038954a79b228c3c453cb8dba1b5c26553c9940a28944fc53c790ee174c3fe53b3847e00ec9d953c58e9a1dda9e1c1b9025d4f0611f82eb04b94efe3a782f50eed4ef61188194a77703340eb81e104314ee64d68a079442281a9dbc1e501994ed643c87fc9207240c50d87fca7670c1c12e53b1907605c41e753af8f6616029d6c01d002a029404593ab8316061c10c53a98dfe01042ea84aaa74f1bbc36d84b2a74b1f0c3de88cea7471704084812ea7431c0412e539f907605c4306539d825e4e6e4ab892f941e24ba4dec9bd144a246a9ccc8451092233a9cbc05109614e563d187caa727081c1028323118e0f429c8c7a506454e3e42f8660a71b4e3417d82f920614e3680d830120c9024e05480cc8123024c0098090a7171ab4362538989464e223bec72305620f04037828e8ef31df43648778a7131d8c05a84f8a70f060c4218c0482270e5c1be919e8223044c0888218a70b127c38784b08a971ebc2a5538388fe1ebc1915381893e14ec25886d909f14dfe23f8320915f1acc3d7854e915b22b445c88aea6fb05941fa8190a6f71acc2a54963a6c60862485c90b12c526e64f589b8a6f328944de49c79426271a9b8c49f26e125965128964a6ef059c10c49b59206275a4bcc90312f123fe47f89b492bf257c5138974a6eb289c4af53738e0e1c2491353718e2617a4259536f893e1c24258431d88fe0c724e0c49f0961241e48389c0a6db257c5138966a2f345e4901838b24214dae385870921f52576512895ca6d325dc4b4ca2112d14d9e4f889279426249a3c6c16b02de00ba3c4c78d0db21e229b2c16d02d200ba9b1c16302c200ba248c47909214d8642f81ad0cc14d7e38287caa6bb01cc147535b88b608cc2485359931a28d4514535785f60be4171911aa6ab48ec1809106a6a70c04173926ea6a318ac31486131a3d4d3e0d481ad09f54d369a692d10a464af29a6c5110a164b129a5c52325b907de103820f03ed096611f825886df0924371836f05214d1645f88b9035610da5a1d34516860cd45385349a69215a42b9855d1dbd4d269a38ee30aea32229a3c5670ad6154c6475345866e0d34529534380d601bc10c534180a212ca8e7c5b50b86473a99fd33f268200cc01b90dca6834cfc81a803b20314cfe01a8039007e406a99ec22f0909) (q (ReplayFast.packedGroup 6 0x26d44d7549390aa1922a40c213033151f64428a1b13dd124e23c8492a8f704dc0ca545f84665002a25c06300ca08624a4c90512915126382873ea88708dca00543f840227faa1ac01d011150be42a8a2aa853024c06680e9063950363d2831e932b26544fb48879436221aa01c8830df222129ffc24d28f54fd625193f4863711fc18d53bb809a4eea9f9c24329010c861248320a7df0924a4953e188fe517a9edc24928f94f1e111940ca75b029c9d64dada96636b29e0c6f9278d4ede38093b4a7434fcc9f753938d5a52da99ec33b29694cd6288944a9a07148ca244cbf90ba4f8251fccbf1a0528f61249434947711c4a174a39847e50fa51bc497288528d6183942894671d4499a4a2d91ee1f2a515c6a727fd289e104939283f723d40fd4a25807e4e82510c7012781284e02293b693eb128ca0149eb80824f6a4f3c0450119044e1ca811286bb09141ae4255847e0952165c24305950b3e12182ce859b090c16646b78d4a1ada1dbc475076d09ee120827a84ef090413b4279848209e213ac24104e913ae24d84ea877311d41dc4257847e095a164c2430591097611f825c86c309141b049a988e24cf2242c471090912ae24b84aa8b2312742c844c1893213022c7c49d0b1d165624e85948c8f1a9c323464b8d4e192a29bc6ab0a6d19163538644923326a448c49a79352269a4cac9a91329261e4d48986925326a4494420193ea08024a0c9f51281273e4fa89ce933b27d44f34011933a00424adc99d12b524864ce892092fb26744be490593d624124efc9eb13bd247e4f5891e93b327ac4ec40a39426028a484ca13121128465098a10939b284c4e64a1b945a28aa4f1ca2d13c5263e516898e93f728d44fd490d946a24324f0ca3513c1272651a89c8931b28d44c6497f946a25fa507ca0f1435266e507899a9317283c4c549bf944226fa4ccca21133125c65108970923b288448e4989944e26224a6ca25129923f651288fc93a728944e948b7947622da501ca3f116d280651b88b693ff28f445b49fd947222da4fdca33116d1b564ff86d493f327f436a494f93f61b524a6c9f90da9252e50186d49293280436a4201929a08024a2c94b040124664a78200921f2524100490d928a0802051c9190145018648680609213243c030401192120042482c90500212406480801091fb23f400854d580aa1794259442388e6108a212c4730849109e23984268c9b1a9c32646498d4e19222ffc6a90bfd14d635585348a671aac29945398d5614e2276c49b09d9164e24e8592a39f172c8e754c3893e530aa58c2ab296152be15694aea94b11eca52538f8d5e4e3aa43c2ab290d124e11d8492a9071ab4a415479849251e29a0c49f26815136358944ca91f092ca47547188f651c2a3fc4a528fd51ae203946aa84f1c24a1354198e5a5062a16c22d285951163a89444a823128ca0854138946504a9fdc4a327f54ea624b93a8a7671bf49d953df846a4f7aa69c06927954f9623993e4a80f128ca0353a780a24e9a258c49f09614e5e24f9396a7f31abc9fc539188fe4e429b0c68f26c14dce3859372863f11fc18f432588fe0c922a7c6b30a9d0b6612582d885bb092c16e42db84960b6a32ec6af0cb912be24f84ae8967127c25944ad893e12b227ec4a309f913de25184f689eb128c27a45498d6615222a3c6b30a8d1536359854c879b11f41e643d188fa0f421e9c47d07a5169e25285a6887711ec21d443588f610d2219c47b08650a3e124828e85170924145429184920a4216fc24b05bd16be25285ae8b5312942d4428984920a22266c4a10999184635886108c1f1ac4307460d8d6218321e5c47d07950f3e23e83cea6b711ec9ad4373849a0dca170c24b05c1132e25084ca898f128426344c98942132227cc4a309f113ee25184fa8b5b12942d646098d621822305c6b10c15123623c848c891f11e4247448b88f2122a360c6ad0d81199635786648cc31abc330465f8d5e197a331c6af0cc54d3e251934e8d7f1ab435f46bd8d5a1af2361c6ad0d8552e620194b8a91b1c44a0a54678496519a379c6f3291911a61198468a73f1ac49cf53b188fa4ec2a68c05126dd1df6124877ca6e301549b854cf820e288e1af9421025d24de511893686430a2414787270641251e4a38200a927059ca4981929303288c4c054cd8ff6532e4d88a1ca99308cc24854c7846e1242a62c9311439530e38784b2a9831dfc3c086f48637233c18d8218a97f0934430885b06e552f607680e9005d52ee00d86dd01ad52e623e883102ca0f3aa5bc6910d8152d619e833f18fd52ce2db85cd0b9246eaa58c247009251e436b80d6a95f091c391941b00260a3aa56c221088252ae0d081cea9531c143a154a7844627dc0e789439352250aa52c8610869528e3918742a94318c431486171a39527e3d0879f0de9527623e8165079552660d3802e997f5264a4e8cc307b632faa4ec3e707c236a2a4cc3e907be0f9467e41c9a93252740e381c92031527682581c3205d526e391873ea93340fc81181c52159525e0238088a92b14242919162a8731c54a1c4dada38216e498c4d039b5a340aa39c4a5093e17c26b1d4731ada358c21f8d4ea9271ac49ae9479106e183aa48c23903293af676984411d79523e25187630de951cea398e1f08823832a46c6e500460a3aa45c6ad0472) (ReplayFast.packedGroup 6 0x14c79c965b2cae3e5c23c941b05723c3c24180f9186d596e18482f12ca9596670f83d91bfd595e104821107120e441bb838f1f323ea47ca8f5f2ca63ce40f881c32cae3e6ca1c82b51e1e0bf407c8c0aacaf070c3e98107092e17544f5892b125e25cc4d783611a061074b2acfa72ca23e4ab29c2b7282d594623d847f2a75593e2e6964d8fa6041cb25835f12f625cc4988a17025a0f9c3fd564b87b60f64b25543d8fa6041cb26835f12f625cc4988a17287a04b2b26c3dd07be592e09694c50ff559267cc8f971f52231445f847d119211e47d388a710f23a7c1ef884f1db9591e29194d51f35591623d847f0e921d3417080b51f3d590e20e874f1ae95896b128f9aac8310741b0563fa6e23e6ab1ec0a905b158ee01f812d2c734e6c9e856258e1208541049624ac6f1c8426656358fb6043c2c85633917e2324427563184ba1fecb17ca0f12ad58b67d383071e7158ae20e8f92ac53012c4e056278fa61feab12c4b32ae201540c856238fc251fab10c1490329587e23e847f00ce0a22ab3c57b2acd5876239885713f554b6a968258ac37092c124831eac3323dca9047e78fd61f9ab0bc8571109585601f8254ac1f02fc10f81d09d6722ec3074eafac1e35747598eaf0d223ad42288e02ac271d643c1555581ce5552b08c1670325583e3498eaf1d6720543198eb2ac1b27cc4ce86b703fa192ab05c237091558260da886b0cc1581e473880d109d5816478884eac071a4c0cfc8f129c502ee05d819f03a158060d08857084957fe46b866d0d6d57f633584e50aaa4ca2afdc8f12bf316049c555e9882657a2afbc3232a5e22f49ad554188a20b04aa055f588a2112470555f38cfa0742af8c98f140157be4ad894aabdb19f4a8a55eb881257a64799400aa2b1124a8a55e780265796391828eabc710243a255e188b254ba9f4c0a904964fa2aefd09f02fe468aaeec6d90e79576e30d8cdeabb30f840ac8823076d575e18082fb21ed575689a82f92419574e31286311dcd109e0d0844910ae109a68ed5d11a4e188468e55d18c4618e477855cf9c9e18e467155cd8c66189c68d55cb8c6a18cc65b532f8c6a4cbaae4c1710c21571e3368cb8a65f18cc30d8d1ea60f069c0f8411fa8aa4cd49838523265d046e08f811b0431571642b9508ab871db46c955c1860248daadfc5970c1156f60a781f0a86b0054a1a55bb880a22f4a0055b9802656de00e80d4ab6b0ac43a155b38356117c0f855b1846a1a4c35f4ee588fa0fe40fd4c939dca327c2aa8c929dcb15bc2ac8ee4ab5f11ec0d58218ab5b06ac21c55ab91722194434935f0de956a60a18192a8d302a43a3c75905b9118e2319468884f263421347458e8a1b5c3a3428582be20a410089850769051e0768285064504de09b8147005d569e02280cc926f165c30640f5834211cc10f95a7039603d407c890f126e0612ad3c93d127224dc48680f7030956363d7958cab4b0c7410983d2ab4723e436055a18ec20b7aacfc85511095676ac081ceab37011c0455599a896022aacbc9cd13e156564c693e4ab2705c43074a0386960d146c84987876a261c501559181ba036c73f550791ae541aac7d4bd0645197e25284a30cbd56360788322ab17152ca3394daa8f751ec0cc8197028e4d8aa3dc085010e4d8ca3d802eab1324644e8558787f25004ac2c8bb117a55faac1d51303a156064a08992aa2b068442b951503a155f613e831f063a231cabe557f84fa0c8cabec21307a155ee2cb939ea9b703c4a6d5579918a22aaa9ec2352a7955de02894c2aaa711ecaa95575808e512c0175573a8960222ab8c04b095d55be39484ccaadb26740d18855040217f4324556b93c627baab4c941134954064759500aacf23d49c55565840e4e2aab1c859145555863858742a9e323aca78553f834254faaafc1a7035200baaaec1670c1d54fe224953eaab7278c4e55469835651a2506c9211419556641988ceaaaf1394aaac79d0a6d554e43284370fcf1f9c46755518466553e47b8490aa9b22f4191554b80d2022aaa4c2310331551e4a8825caa8b19f446b86b6aa8723b4a635541834254fe42b8426aa7b23d4361553b8eb20b6aa9cc2f9222d4dde3589376aa6f0acc0c85535827e04cc017553391f25482a3ec8e128fa50b2a98c051095d54be18e83230f520b7aa96c95b136554ae1098190aa532164272864aaa4f4d941e8552581ce14e2a91c86b0cc9548611b84112801547e33286630b2e1a8aa8ec857034211cc33e88d704461a944f689ef131a24ec50d8427084a073c0e888851106500c04c874f0fa6041c05f8777140a25944b9894d059a0d7c413879b13f5546e0b283ceaa330134067437190ca06bc1b8843aaa2f24ec4a35515910a544e4a18a30aa230db41e5550f840e084c0c9550d82ca0f42a85c0670519542646b86790ee6541ea3e86b6aa0b1c8c14655038e1e12b2a80c2350d2a1b0aa7fc235271553f60d68662a9f71cb426654f9a79e1deaa77c22329dd53de118814303e553d6463860ea9e7109c15f937ea9e31a54a7154efa85a502c0e853eba7d61adaa76c165032953ae0d081d0a9d302ac06a54e783a2502c35b54e590be198a49ac93b1269538e11a86c0a9c3512c0464929925227a2a6fc9c9124553763d2937ea9b71ebc9bf54d98e4651e2a6bc7210e8552de38484aca96b))) (q (ReplayFast.packedGroup 6 0x50f47bc83ad0cdb591422bd43d1ef258ccb28962c875b0eb4b30943d1ef200fc092847908ae1b2c38187010dfa3e6c7d48fa710822dd4097892b13a63b449a08d67103219b29a0c209042207cc6b4c051270919b67d288bf041211e46b38d6f0bba1b047d18d690cda164a768c4790bc638525bad43d1ef2115c3808fa90e063e6c37b83ad16ea2e347d285e309592e360dc847b08f2071c2368f9896eb50f47bc86fd1f4e1c045ba8fa89083210422b4b75913a227c7d281c71f3121062d8943d1ef21c0c7cd86f70959115ea1e8f79075a00fc23c825d12b2255c4cd88411f521c1cb158b752cd22e3422b8f9908d634fa5c6c5b1287a3de401f825d12aa281c5c68f9903863ce49a085cb1f352e3644f88a11f4e3e94b1f867f0ef52dd64989661287a3de401f823f1dee11ec237847d08fe11e4096812f043a2e347688ead1cda3a645ba880f03420564767966d2bb12e36498943d1ef200fcb30812f025a087411f8ef708f611bc23e847f08f2205440c8edd171a3ad474f8e792bb206840ac966d930a080407180df120958ae437962b2cd321047d48707287a3de41d6803f04ba255c4c58959126259842d885cb1f3659b409493412cd159be3f0881aacdb16c40bf85cb1e1e55c47cd56699e7216c438383ad287a3de409381c31f320e347cb85b90b963e8c7cd87e1103620fc1f782a52ae23c3ab15c8411f5250f47bc83ad007e09744ac89b112625984096812f2cd258aab35cf99071a06047cb5669842a232423c9669102a176430686390c463b4ab34c4791c2959962f19340ac570eb4a1e8f79007e3e940e286831e7212acb3448418fee50f47bc83ad007e09744ab8a0f12b224c442085cd2c551fde3e987f71f2958ae1d6966108fa11e4b158e96acc304240838fa32bde3e52b15c7fb287a3de401f812d2cc20f847cb4841a87a3de41d6803f04ba255c507895912622104b158f95020e1f4c2e69661a87a3de401f847d08f21fec096883f02ea106415d964982fe3c3ab15d43d1ef20eb401f825d12ae283c4a889d30fee57bc7d185c114720424b12c7fb29f318942c848418fe250f47bc83ad007e09744ab8a0f024a3e5c1d187f72bde3e8c2e08a390ffa05f44378f0f29f2210479c55ef88f611f409087ed06e553e6a7c8fa70e0a58a47cd85170a163e847cf87c52a631d5c3c154f98a463e6c580c7092c512106a1e8f79075a00fc420825d1f2e255c50787f1024a0e8c3fb9646908316c42ea95311f351fde23d847d0f9a1f441b981211f450eb67af96251f4e50f47bc87f707323ea43808841075a3ce418394f890830e647d4847b08f221bc43b846d03da3e921d6cf5f2c4a3e9cb1f87f706fe3e541cc8fa90fa650f47bc838b1f2e10f477b88c508f622fc237847d119211fc23c80b903d258cc2368f93114a0bbc3338de51602380c6fa8d3f0842107c1d681d3127258ac380823f10820f7c4fd82570f3657bab12d43d1ef25894b28964585c63e4ab12d6250fee0e641c588bf119211e4b15c84f1c3d58963fb83991f520e2c4218f968fef50f47bc847b08fa3e64b2a962b1f2a0de41c381151f2e3ea41b987010f9a1fdcb12964504ba255c507964790861feab22d43d1ef200c402193851f35589623d847d022a0dcc3f68fa3070e16dc7d447f7ac563e5423d847d022a0dcc3f68fa30f9a50f47bc83871f521c041bc8f971f32231445f84791f4e229c43c8e9f2c8a255c50787f70ffa0f842d885bd2c4a3442b22d43d1ef23ea43808f992caa592412b54f9ac7e50f47bc93b32c8e53e2b1fc74f2c8a3e4ab15d62b1f4e3e64b2a88c5117e11e4b1f83931f52229c43c8e20ac9b281c3ba563fa87a3de4b158fa70dfa3e64b2a8f970542095c4a889652c9a58ac7d38f992caa50f47bc847b08fe11e479c803b2c8637947018f932cc2591419c963eac5758ac7cc5663a87a3de412e82550e020a847d483931f2d58aeb2a847b08f2380cb28962aacab50f47bc830505d65952b30d43d1ef21bf49d9964512b2255448f8a072c8e032c224877aac8f14942918fa51f361c24b23563fa87a3de49d98955140e1bf43ba877710f2148cb1f8fa8acaf3b641f08e9aac9b11ec23c8e032c6658aaa1ec47b08f250f402796331f26506c15c964d2cca3d7c1c183951f2a3e6420e82e51c055936a1e804f28360ae478796571f2e120c7cc837d072a0e5cb318f951ebe3ea401a96612c9959a6a688f9aaccf120c7cc565b88f611fc23c965aaccb0494a1e96331f26595c7cb821508f6082423f84791e1e06440be965b9a0a33bc1608cd6ac6711ec23f963ca87b58cc79c965b072a3d7c01c83971f520df47ca96571f2e085410484792cc65994a1c941b1f36012437f8f0f032250f40be8cc2accb58ccb2d83951ebe3ce4b2b8f97042a082423c82b91e1e06440be80f917f158ceb198f392cb60e547af8039072e3ea41be8f952cae3e5cb31964d0df23e9cb2882e71f25598e1cb8fa9072a17347af564f80ae1c542595633acb658ccb318f39072a3d7c01c83971f520df47ca96571f2e5984b275663872a595c7cb8215041211f423c8e1f1bea0f841ef8cd71b020ae40c85633ac66596ab30c3971f521bfc7cd965f80ae4dbab2ec17d17e158ce1cb96572c65596e79c8f992cb6595c7cb8209042211e4b2e8f5f03e2070c2418d3eacbb) (q (ReplayFast.packedGroup 6 0x11fc23c8483061a21040a48e6c9e3f010c1d68f1f1fd63eec14b82eb27a225544b8873d0f66120c80ac30d06a1400e23d847f2c7d35ceaf783872022010c1bf83792cd21ba43e683ad118a0844b53829727a225644d884ab0ff63fac6b98661202a4fec28390089ae701340f58d7302921344aa590029ae711ec45f88c908f2213c6b950118b9216d480856ab86f259a436d86e3070e22fc464884f2d555a9e1bc96690f9a0d5c78f96a70ff55aae1d68265049e5aa615e8742ad4f0de4af783571e3e16f47ee56a5861a3ec2b51c47b08fe1d64b1f56a1860e0962b4fc02506e55a7612b93cf0eed5a6e19583411ce95a6679d943d1e995a5e505891f2b6d5a46062833905993fb619c87769f2b0bdc7f54f5f87b230ca78fcfe3070e3ef21d6c3ad1f2a3c7c23e847f28da0acc7af8fecad0f1ba41705685ad225a1423e847f28da0acc7af96871fdb3fb426c8f1cad130424b4a568788fa11fca3682b30e460a4400f801d00b2004c1498f5f2d125a1c78284d31ed55a1e021870327a2256449889170b9606040968131020e04240dc96952d0e3c4ab4ac47b08fa57bc1b987e320215a1e0679686ad1311f423f946d05660ab47af9688ad27041c0848f7d2bde3e2ab48d68508fa11fc391829128da0a4c15982ad1e3e3e0c00e801301a21c0478e803727a2256448b80591e8e03e4b47c18301055a363ab87052d171f143c34f1f88fa11fca3682b31ebe3c7ab44cf8509a63c2a78fc4df09a23c7ab43c08309a603e47a5568588fa11fca3682b105663d7c7ea8f1509a63f5ab41c7c50e795a061f083e71be959fe80b85cf202559f600980d6acf711ec23e847f1e1f0b6c78782d8921f260448756799af60cd46c056778dc21e0ab36c6d72cd71b843c3566988f611f4b33c11506e5598e1a683391cd959862df85d50ba23e2c7c88f8d0fc25956386889d103559262e58f5cac7f02a417055b781320312a1ec47b08fe4f5e3b180b505c13e563848f94a75f254412b4fa9926204ba7d3c8fd27ad3e9637084f89f2b0eb47ca89c09f4326d44db4f9f8292064a64cc6250c6e326264dcc9b180a187c64f4f9b81f24e1a7ccc6ab01ce08027cbcbf507b62fe27cac47d08fe004c39182909f2714b49d74f79920a25627afc47d08fe3ce6396807305213c3e370801d052119b63ab93fa875b0eb47cd866d1ebe1fde38484b08c771c3c2584457ab6e022a1d6c4571f4a19b47af83ad287a3de4462847b042211fc021863b0a3e14842838fa71e723e7c3ab804d01564fec17086611f2657bc7ca82e32cc6255c4cd80cf037207a47cc8483083a3e5c22a839310f63ea231dc4571f4a19b47af83ad0fee173c31d47f7a87a3de402187030cda3d7c1d684ab136626bc4ad8a0f27a20974b2a8f9907160e647cb8fa907ca1fdc3fd445788ae3e8478784db1f353e760f594e89e1f19b42f28f5e93bf25444ac895526f2247c50384eb018a15943bb44578cda3d7c2f28f9b08ae13447ce44578cda3d7c2f28f9b08ae01a426f8f0e88af19b47af85e51f360eb422b85c90c773ea41c983992cce3e5a22bc721099614ec7cf963f099a17dc3368f5f0bb6045c22b943d1ef217947cd80430e0609744ac89df136212ac284850b1f4e3ce438287c5009a07ac39e81530b0e20fc0ba86b50c7558fe390866d1ebe17947cd82151192183426f84cd00d23c3a9a0c53b2711179602a85e5095d2e3602a84ae8cdb19b45c693409f47193c9fd4ef780d213325c6c66d0b62172c7cd89a38e2612b2336d661287a3de401f8b8d1f4a19b44a8895912ae25cc4988a0f025e04b4b2489a31f5259acb369661171a3e94336895112e6255c507943d1ef200fc4ac8931025e04b4b2489a31f5259a47d3963f12aa281c22b83ad1dee11ec237847f0882113c3ba88e32cee3e5c1bd8f9506ba1f6c3ec87d502b23e8c1db85d9130239943cb89fcacef59845c68fa50cda50f47bc803f2ceb2564b39c9312c5959b6b308b8d1f4a19b44a8897312ae283ca1e8f79007e2564498812f025a59244d18fa903720eb423d847d2cda3e6422081c306c23ce47ca87e306e659c600b8025019d59b61d6838d07023e5c7ca83d906bd268e1d682210fee1ff43fd844f11b20f9c7cc84851f2e268c1ba89811f2a57641af5669a87a3de401f9661171a3e943368959126204b4097895112e60eb423d889d03023e5c1c6837b1f323e54220844f06c23aec3ed85d91f4559963e68360ac9350f47bc803f2cc22e347d2866d12b224c409686f70e063e6cb1496488cdb115ca1e8f79007e097437b87031f3658a43364457a87a3de423d84792caa115c7cc8f9305de0bb47d38f392c8b228cb15c1ef08d92e36a1e8f79007e0eb411f8b8d1f521c04b159665144958ae5c68fa90fee50f47bc87012cc200fc4ac89571262283cb154b8dacc250f47bc803f171a3c3c3368959126204bc09681c702fa5912336cf0f287a3de433682a32c2959167cc838d1f2d2e36a1e8f79007e0eb4b228f9b0e062e344ac825d2ccb0cec9e84b8da87a3de43819661007e24c44d8812f0956071c28f8f991f4e227c5c656458e2658a2b16c181025958ae09787fd10de2e329c2c1ef08f611e4450846ca68317347d44ed1837221bc2364d678e2659925bac4491c05210623e847f08f239641f08cee8cdb50f43368f78875b) (ReplayFast.packedGroup 6 0x28644ec8a070b263bf4a154f118dd257bc7c585bd0fa23c4450e87fd10de3e72788c7d11e213e7623d847910f221dc78fcf812c563e323faca0b143a1dd43fa87b3107e1cf2788c5bf13b226c42c993a91dfb18f428493fb1f0d17ce2f983830d9a57bc1d6824106fa0ddc77e8f111faa3d947ee8f3f1fa6125c2ea87d1021258cc8088fad142e28743a789d3129a26c42c887170e364ea42fb8fd70a2a14242638fdb0a763f62788cefd06fa17cc1c283830d9a57bc7888f471fca58cc5108fb09e233c4479a8f672c6628847b04f11917e1d9c46288a71e223e7408485d500823c7c7a14f9d88f258cc7ce8faf10f2120c17f8e209f3b04243e885d500820eb423f847905d20c347ce964b1bc93e7623e847f1bc13c7e808967314393c467a88fe72c6628847db4efd86ee0df41c28f5b1fd63f8cb198a211f7517ce1c280f71e3e3bf42f98f5706ee3f841be8fe92c6628847dc45f38d9a17cc78883771e7d3e564ae82789e230df47a1965114423cea2f9d6512bde52341c1837d06ee17cc7b08fb71f5a01042ea81091f2a04b40be82b91e213e5608487d10baa24ac497893113a626bc50e859327521ff431e886f0cda1e247d987c509fe3ed22f9c7f1075a11ec23f84791f2a3d947e985d505ca0c346f48de51bc617cc22184411be61a5c69d4f95a91a28847b38fe7008217543e881091ece0eb410a820908fa11fc18682b903223c640be965b2c9633aa77ecff92ca23ec41be83771fca3f54510c3ad08fe11e477e46cd81ee0eb423f84790d9a1bfc37c8f831ff20df41bb96511fca3f5477e8fb08d9b03dcaf7847b08fa288437d8f1f0fc60dcc1c28387020a3e2c3668f5c9e3f0eb423f84791f22405c1be83772ca23fac7f18fbb1dfb0b9478f46cd8b7e010437d86cb0d9a0eb4120847b08fa1f8c1bd8373003e0e1479b8f8f1efe5a8c7bd962d1256274c2c885930bee18f43368f87014223f402f96371f0928867c183851ff503deaf783ad01ee1c0c38086fd1e8e3fd47fd8ff906f60e041c396a31faa3f947b48fb1052e00fcb4482eb2c2a2564498817b8b7258b207bd5ef075a11ec23e8a211f3a010c07b8f511e6a04242df817b1eb61f8c1bd83731e7e005c00f829727a22564498812d02ea05f40458f0082f73e7451080f71e6a57bc7a8804304ea5a9a07bc0f7075a05ec41f8efd052a172cb44804308f611f49e8895112b2274c498812d025e06e4b3883732d2a1f34793c6230b213bf6021847b08fa175413a93d112b2255c4988a0f0ff61f341b98105278659c277ac74f0eed36be02187cf84ea4f420bdc17b0b7e1754b4a8353804a005c068417b808657bc0bd827506a64f444ac893101a606e49d181311fba05d40be8f27008a022c273c01d01a10d4e13a8043049e0eb4132847b08fa5a249e88959126204b40978175037259c41b986e30db65aa4142c04508ad09d614a83ac82f7010c23e847906f605ecb448275083205d41ba812d125e255c7ca825c84eb5a241bd804305260aec797817f13ae096417196331f7505ee1ea80432bde0d5c1d6847b08de11f413a86d10f9a1f443e783731dfa005c082801f06ea3f9c142829305764f44793895112b2016c4ae893104f609e4096812f02b20ed4187817b037a243a142c043075a11f423c841902ea04b4497808d12ae3c9c14c93d084eb010caf783ad08fa11e413a841902ea0dd414a847b08f24f44b53895912ae3f9c4988a0f02621ff4224844f1b5d09d602195ef05260aec9e896a712ae3c9c50784dd09a6402c7ff87212d06403c9db83751fcd03de02184972bde0eb4120847b08fa3dc4b568f6506f63ddc2de87d101ee0dcc00b8105003e0dd47b38275050a0a4c15d93d11e0a25444ac895700b6274c47e89b1141e164c25593b70c7a139c7ba866d1ed90a1623e847908320854104808d032509d6207840d0112137c78240f7abde3dc4b568f6506f63ddc3e885bd06ae0eb423f84790dd2400c7b080f70be20a541868d9d1cda315439d834d1d0103de37490031ec21b6c3718f651dea010c1d6824108de0a5418682e304b225444aa896512ba274c4b88a331eda4fec39e87430c7a1ecc15d85930b1e40541a98f050012043411580f7050a09d2b56c24f07aa5ab41d383ad052e010c7b393d112ae262c1ea824f042a11ec104847d0fc60dcc00b801f09065ac441f83ef032a060c0458f04ad630f541d68265042a082423e8479032a28fcb57c08b05795ab6af783811ee23ddc2de83ad08fe58cc0698f6103de0c3417185f31bd159d614b967527a15a260829688ad57228c3c556a7ac8e4f42b41c7052d053e767ce8f46ac8f1f442e0810912a225644ab89d31262283c2c8812d0c4a1fea9dac05b02fa020a808c5c10fa24ed27cec3ad052a11f423f84792c663ec4171830d186235ec6f28de1069a37bc39d8df107b63f5415d8f1d00fa102c6684a21acd21ba41bc837f14423d1c7ea8fe520063ec417590031f623f941d6847f08f23c7e18684831bc928861d680431442287c4ad8d73852a4f42510c3792cd21f341c395ef14423d447ad8f3f0b7a591a510c37f06f259a436d86e90dc60e1caf783572d5640446b9883f20063c7c51088431f59288651088431fa528863e687fd009a010c1d68241144221ec175895112ca0c34b1f8a331fbe3e747ec563f875a)))) (q (q (ReplayFast.packedGroup 6 0x1dd43d9873c8383041c1d6846f083a1d3c16582cf06c2114c22a835d0eea0c4c188809f0faa1f6447181c1076250fa051c39d074a028c7b182c90fea172c1d6847f061a37a23fac0430e061f3c4ac89b11f56172ca1e96a309563f1c2848fce85930bacb198faa8147010c38187cf12aa281c4a8897312ca028c2e582c905d658cc7b042c985923d84a1e96a320063db47ba87490db21ba4284877b10de1b36425881a859310740de82cb05921b4c274c00b06c106f618683ac81bf1c343ab878a81471c0c02183ad0d9a26246b98107092e0eb4120846f08fa11fc23c895112b224c44d8812f025a12ac0e081bd0fea110474c8e6d07620d6c137826d129a23f43a484e901be400c0518ef912891fd61d6847b08fa11fc7498e6504ce1fd46d84989820e1c0c02183ad08f611f423f82eb083a09747498e6512b2099c4988db1025a1fd620686391d711b361d6847b08fe58cc7b0841d133119b612e850907d725644d884aa825302847c18f3707d61fd47be81291eba1b347bf83931f2217243e986ff1f02231423d88bf083a19b4002810f1f1626243fe8a1d136212ac51181eb029e22a475d4a239f0210747bf8393118a11ec45f82091446176c7c688a90d82359433d8ec094470eb423d847f13330c34732498988f611e443d8f8d03d6176c6af844f1d5919b620e87d306c225ec4bb897313b225a450b87fd10de21e443d8f8f1f1a07ac51194451f0e19b431e864f0b263e2a094cf811efe3df41048211024a041c02083a5131206e40fa8d5b02ea103c094892b125a25cc4cc8bf50bb258cc7c58f7b0fb659026adc4df09a23c2c7c280452a9526664cc886f113a3e3cb198f7b083a0bcc22a4bf59cc210745fa8d3d8e0e206a5fac041020e1f343f083611f1625ec2df8fa8932f25cc4cb49898b963e0423d84792c663dec20e8989144620646af844b1d59288e23d8479144635942268d5c944711ec23c844b08a23ad24c4c47b08f2381c69e8e03103225d62278e0e8feb02847c183eb1efe1fd47be48418a76131a3facf370fea0e2c1c68f5d1f22041c02087d312ea2874498812f037221024bac6ff008211ec23c87fd10de11b40dc81ef025e3e3449793c1135e3e3c25585130f121f147c4484181a63cda3fac38b071a3d742ea8f9087d73cdc3fa8bf5108216c47be83ad07560f5423d847d08f23e041ce839f07d63e2c25281170fc216b44ba8a231ef525d602683d5075a0994462821108fa11e4125943d0152198c01781eb0536120c0a98da9010a0af21f5c3ad07561f6c087835f12ea262414d848307d52fd66ad83992c912106b248bf51efa0eb41d58d5b108216d47c54e619ef6400c6acc6d90dd2206a420c5b110821f8408b85ad1f1e07ac3278f87073214247c0847b08fa11e46ac8e9708823a425fac83f0b622fd4b308f5c97eb3df45fa8d5b8b923e425fad6a31ef60eb41d5847b08fa11e41cc8f81144710742418e8e9083170c7c647f59efa0eb41d58f37118a08443fa86cb0df61bfc7c78f91144621045fa8f5d1dfa356c7c585e7021e3e34330835f0cda25ec7c389d90c7e164a5fac107008204b4a10835e90835a8c7bd83ad075611ec23e847902ea0f9c4208e8f058237d2511d6a31ef611ec23c8bf5083a3e0444f846d073206e47ae81070082288a5fac47b08fa3a5440a8e928feb3df41d683ab1e6e11ec23e847917ea3d743fa81751cc23a6474983e71d463a741cc880f1f02110c7524e9d9efa0eb41d5804d07aa3e441cf87d30ff607a450b815312e604141af4e619efa2fd47ae87f5075a0eac1ea88bf11923c447c8884f108611e423e8e9d08fe398419a8c6a9e230eb41d585e11f161f6c087835f12f6276479347f59eba0eb41d5847d08fe11e43fa8c659cb6319419a8e988feb05243fa4d5b88f611f423c8d5a9dfb11ec23e84790bc2356e74c8cff1d260e640a08f810882356a5facf7d075a0eac09283d5042a08240c081950feb11f423f847919fa33ac19a8bf48be709dc368835e81ef206423640a181ee17cc79b80a11f220dec1c08f7f1f0258cc5108f7a814303dc2f98f3701421b36b198f7a814303dcaf785f31f161f443668f371f0616f405096691eba11ec23e8373002e04140128041005a09347888efd1f1e19b431e859313b624cc3fa4efd81ee57bc2f98f8b0fa21b3479b8f830b7a0284b348f5d08f611f41b98017020a009477e87fd10de11e480893c11e3d3c467c585bd0fa23bf43fd883f057e125c1d68241118a23347c387511f6a26bc36a8f1127521c5c3b284ff2d063e227dac041125e26d47ced4f902593c4624b83ad048226bc36a93a90e2e142437a87051f1d3bf602085bd143a24c43fac12f03720352050d5ef1f1616f43e886e90db6400c7bd87f51f1e3c447ce87fd142e274c2c9863d27f63e1c05087510c7e3bf47c6878b11460b947c04f9d8dd21b6c437878a9e231fd47c795ef00165a4c7ae837906fe3dfc7c086e920063dec7c585bd0fa20b94788963f0ff53c4650b804d20063dec46282111dfa1d447c380ab0cda19840f580ce9dfb25948018f7b1dfa0eb23fac6e920063decaf78f8b0b7a1f441d6874f0fea002cb498f5d06fe3e0443c82f30ffa285c4b28efd861a0b323fac6e920063dec3a786db0dc657bc7c585bd0fa23c447ae837f1f0221e417987fd0fea) (q (ReplayFast.packedGroup 6 0x206407b8177038e11242208fcd1dba176430686211da905de7b185b1117e0824108812f026204240ba8fcb0bb207d436095cb0c7235da07bcfbf1ec616c423d88bf0412084407b812f08aa04247e585d903ea3f3436086791ac103de2d8821508f6232423c81c71f9a17647578fcb0c1a113c0848ebf01bf188c09640bb83260aec0ca409f84d6028c09480a1013e0e8c381804301761c0c02185b104ee25644d884ab01ee4e147b9826d0a0e037c7b640f7808609dc4ac893108f611e40bb8fbd058e06e407b42c78b62060409842778e0636ba0bbc107008616c41d6895112b225cc498812f025a05d413b83ab02ee0d7a13bc1b909be0a1478a41778fb622fc104847d0fea176436086390c6a205475340bb8b620eb479e8f351e7e041cb3a409f8252028c2d880a1013e3cf479a89490fa6041c13b83ac813f04a413580a30142027c1c685f508f611e4b22409fac661c0c02184970b620eb4120821511920e3404f8f631ec23dd47bb82ef0e9e1f4c12e895112b225344d887170e3612ac7b585150a123dbc7b680ab0a7613dc49b84c6813f0e34b19843d0e06010c24b85b1075a090423785f3020e0b1c7dd8eff202e0bbc12e895112b224c44d8812f025a12ac0dc8175043a147c336805b02ee23f404e809f2a2e02ea163c70300861f644a282c704b92516b1982e31f711f663818043058e0bec12e45f38e06010c2d883ad04823eac7e78fd105de2894b2389591f9626c4255851f0a2a14247e68fc91f8e193ca09853b09a23f12136cf730a3e3dd2135c0a30b6204a405083ad1f823d1c7b4826b07563f541368107075a0e347fd87d304ef0a543ec426d9f820eb47b4826b020e00fc7f2826d0f9e1b2436586fd1ff25a8c7d882eb083a58541b0826712ee25a4165426d9fca3f047b48107007e16c44a8895913a624c4097812d038e3fdc1d281070b6217647fa87db1e4d09ae1d68295007e041c1d6894504ed028e09480a304d609b213bc5f312a24f4436586c706be257c13b45f392ba25cc2f94945ac665a92136cf472c663ec40508fc11ed2041c511898904da25145fa838d1ff61c0423f8b3508f6399401f83ad1bd21f6416282c304d12fd6b1981bd837a3ec23ecc03f0e021f649e84945ac6625147d84989ac663ec47b483ad042a082423e847f0b9a2622511d6331f623da41d68215041211f423f87d313133fec1c68fd5032a0eac0c0830d19d509b67b483ad042a082423e8fd5032a0eac4c4426b814604a405083ad042a082423e826d1e7a3cd41358f3f075606542e58989830233fa135c5cb04d625261c68f5a84d7028479e81070e06010c4c483ac84d30904134826b129126662848f5687d724344cf426d84da170c13685cb1ee64e142e48f7684db58cc1368f612c663eac083870300860eb41f58fad071a3eec4c4c7d31ae61f6623d847912b2255c4988a0f025e3b443fe43eb875a11f423f847907563192136c26d07d61f6426f8f128fb30eb423f8295061a367415d83a28cdb0a1479742c78fa6041c4ac89571262283c09686390ff509b61718945075a11ec23f8e071bd20d64163826c87d71f641f58f63075a25141d5838d1ec90fae3818043075a11ec23c866d07d6041c4a283ab071a3f8444f846d037207bc0978fdf125e141c4d784aa84db1c0c02184970482099c1368fa6928b11ec23e847f1d26396c1608df890830a1479443eb8e06010c1d6847b08f23f3c44f846d071a07bc7de8fcd052e141c1f593d08cdb1c0c02182ef0cd91f663ec870300863f1c7b681071082401c177825d12b224c41c6812f025a3f640dc817502fa0a1479148418e06010c1d6847b08f2227c236838d037221047ec47d98fb2037c7e783ad08fa11fc1868e5b071a238e1d58fe0908304bc14b963881bf227c06f47d98e06010c17787d91ec621044a8895913a626c4255851f1ee607bc45086a10c7a193c7b88453821e114a420c703008609723ecc2ef0e06010c10a88bf041223241c6825d12a225644e98931136212ac28f87d903de228435086a309a218f4327938b0c1a238c7e287211081238e083812d08a61fd60c08fdc8fb30eb423e847f1f9a3f7c1d5830d1cb5114e3ed8592814704a405080a308a63f923eacf9913fd114e7b380430e063efc08387cf12b20e741d2884b0b9611f423c8931025a05d40bf841905763c62051c1290142028c7a38f3d1e6a010c3818107038209744a8895912ae25544ad8973126226c44cd8a07073a0e943ea83610f9a114c7ab884b0e1a595440d8f5310de071c22a445392ca114cb4c85090b9612aa3eac10704de172c097426f883a5a6479d8107092e11f423f8479038e11242208f530d9a3d5c44e8e9f1cf20d6c13746cd8a121d343bd426f875a090423d847f04de09b44a588fd0e92025417041c185d60c1479d96511ead028e09480a1014607021f6d6331f610c461d583ec83833da401f8fc1073a0e940e083111ff21bf418287cf12a225942298fb120061b6437486cc88a70eb4189c41d0e9e0c341654311ad461c347d882eb083a041c1d6847b08fe0a5418696151b2a254420689732cca206a0e0cf69075a11ec104821108fe21bc40b880f03823fe4b51889d1f623fdc0fa841d038e0c346a841c1807e3bec37e83050f9e25444ab895512ca25cc4cd8a0703823ec480187490dc2) (ReplayFast.packedGroup 6 0x2532138c0310df225dc2d8804b00ae24ac4a8827120aa109682c8375025a060482b4271860e28920aec031021a1b843e885b10096015c009849d13a616442fb84cd02ba23f425f905d0c4621020aec09b097a4302030c0310df225dc3a487d10b62127412182f502ba01844a6415d85ea090c01886f912ee012c02b8951144a415482c837502ba415a030c099048625946ba8061059904363a487d10b62012c02b80550062004c24e87570ec61f5c1ab810d206a419482981090df20bd4121809912ee1d4482c8d75059a0dd482b815d00c225320aec0570096015481a85b1006224acb164061893a274c47e85930b2205740718271097e4f944c78060821b1f5c1ab803100aa012c2d887630eae1d243e8849d047e1c044128949021204344a889571e0e3c0c826903912ca25345078307276e28d46ba87fd0ff61e6c42b88d3104228044c784248faf012c02a87d7104a043c084903a904b16c438080130062012c3e887570ec625244ab8a0f0ff61ff4469823f0e9212744a8894d13a61b842c985910d4e17dc42a84cd12d220942fc907c904b209411f8099146a23f423b879b02ba038c13884bf121222da4b4d083218a026425f88fc92934ecc12e82ed21051f5e009803100aa015c02585b10ec61d5c37087490fa2127481a906520a6415408486f905ea090c04c8751059a0c2c0bc859113b626d44be80110daa0d7c13883a9052241420bcc5f70bf205e23a8c6e10e9212744b6896913b224144fc85910bee12fc0bc41bf86c24da44af4179899a41720abc04b00ae419c3a890db02ae25449d9415793a62594025803100aa413c084805720ce52dc2d8875121b61bf46b090b102ae433411f8f2d1e62005424e8e97108206fc0dd81c502f20604850894909f61d8c842809912be28d447e80e3040224644c989e90fae558c2c949498b6218f4229837521251d460258157219a015c833823f00aa413c08494b70b621c240188019002a127c24e85890eae13ec31e875113a6164c36587cd1ac21bd48588e65210a026474e88fc8ea352dc00a804b02ae43343ab84fb1abe015c8338055209e0424384803112a224ac3ab8f2f1e6616c4097812d0386071485890d91146356c32a878304aa1e8c0c0829321424e94a0e871f2951055e0258055209e04247978f3300ae419ca5b85b10e1200c400989df21b613b486c8d5b02ae246c495812f025a070c0c090b12142228c72d8ea3210a43442828d7282af026c11f8109093a274c47e8e9d02ae1b2c4a44157893a026c084823f11fa259427690d90ea2356c7978f2d1e663cc46b0825d216225644518e5b12624214097812d1aea28cc0df81bb02ae060407182012142264c75187d721a2141474f47518d921d446b090851cb642c2276c09b02120714287863f025e24ac9bc89d309da1b4c2c947d78fae1f6c2124ea38f8a1e0c37087550ea65074b4149498b2217dc2fc89489d3f12749bc89d311fa13ac2c88e9d0a5a17e426590c693bf012c02b906700620c1c37e93b30a2225444aa89df26f2281c5fa90d09d3b1c8c390907300be431a4efc09b0e9a277a74cc721099535861818d609d2f4e749d94e9589924172749c52d0a5e132c82e4e91899a410a747cfa10b1d39963ac8e5b2c120b7a730c42905bd396e4518dae9c1f070c9d14df990be19726d8c63f1dc133fe51c8cff144936be3ac878a9b53118416f4d778eb21e1a6b9c0fd2b6d356e1768d5b0eb242126b0c1c3273a09726afc75709f1356e181878b114642c26a8d3b3108233fe4a8895713a6283cb124c658ec613ea5fac74d0a2225147c98776966b026c28880c494471a640d686a293131a6435181ad0cc9251604d874d128925de80881c3143a24c49d1495f8e9e0bd46ba495387760a3a485c90b129505de0bb82589293133486349458a2213aa420c9d727651fd6499812c8fb30c1c0bf8a388f9f205c453466d816602d421c45f390765722237c6d90dae14ec26582c9803a13e2163c03b006e4092051c0a31e7909dea5a84aa83830a5412c40a381460e647a14177a6ea254a051c3930382010c381825d12a225944b989591362028c0bb82771e7650f4125969926f225741d688c504223cfc1d58297058e0d7c36986d10f9a1f6c13d8f51000e1294a3f863d0cc613b42848f570e1a1d6444e96550dea1cbc3c142c784960eb40058009021e09ec7a886cf0e2e12943f0947f0c7a1c1c27686f50a121d647ab4277883a51147a685c30b6a3d4c7a887e104df193ca3f417780861c0c0e0825d12a225cc4ac89b101460eb423d847d02ee1074749839304d70eac79f417780861c0c2558f3b2d32142428384ff1eae3d4c7a7870d113a1d6407bc7c50f05028e2d885e10bce12ac7a88f530fb6043c2838361083a5a6204fc1290142028c2d8826b00861c0c04f83a501ee3cf479a8f430382041c12e895112b225544ad89731262281c09781c704de3d4c1b085d90fb63d4207bc0f70e06010c2d881771ece1f3c0838959126204bc09681b902ea137c1428f1882ef010c38187cf12b224c407b839d02ee137c2688f051ed60aec136c06913cd05de2d88107025e04b40dc81c702ea05dc26f884082ef205410a88c90bb2183423d84790c72188c75e40f78e06010c2d88215119211e47b18fbf05921f3c4ac8957126226c44cd84ab102a))) (q (ReplayFast.packedGroup 6 0xca41978ad49e4f2b7c1938afe9e4729241938a4c9e3f006400d949e9b87370c2b18dc49e270264788c74f059926ce32784fa8faf010c2d88149095602244d982930fad3c3641d95929e131c7438f88ce86230a5c1884f078cfa51f2782c82307693c0e38582bc9dff02a4052937e9dfb1adcacb85389df7009400b81e7019d3be611895a89dc7231c46187ef293d3b8637286dd0e793b7e106820503e53b563a987050de93b4615d80909d831c942654ebf919a231c358816f0c1e3af60368218990b4d1c6428c870abe3b7a642c5750ab6321275dcebb0aea15cc2b38c889d773aec64e8569190d3aee2bb856b1dc53ae606e85630a692f761bc837503e92a6e15c941a8147028c7a34a9995322a6c37a4bc99792187c5ee4eaf9d5e147c28492f09d5f4b8c28692dc9d5b08941148c9e9d4f4d4469393510c323bc2752c763016a1a3c27d4ea38f4e1bd274fc23b2b453a76059865709f53a5e05482de89db23cc2764e958466123a749c19d041e53ca748c40f032939960d18e5a9cc308b42b195fe9cb7088c0e84e0f86860d346214db18fa60d7a6bac7e10b5d35ce155808c99ff4e6c67f4d618d5a1acc2bf4d5f83d254626adc46b01a53546022809282f704240bd4d298b7e261a691d37f05213486b1793d099ff00fc0964cb5855e51e2659c6e90db61e2a64dc0a905b916ee2dd85071b6132660a780d2972b015c4e04a398eb20b7a321d5890a6d19063218641287d2896023818d055e521250fc055298518fe31f845293f318dcae949df936a24024ecc1ef114d275635886b30ea1240e48189ae937f1c3ca6a49878a1612aa3fac7f5136525f623588a692d322cc35b494b81c2039447e4949808654b42554933825a2426a6287fc84e309c44848d210cfa348a484c66f0cee34a2483c46b1151214e1a58345069a36242088e16904b0c3413c47d792b64f423cdc1170b511e663ab84f48ea301a426446d590d606d421c44ed846e1054a0044bf80e653ea212c46128e109c665995c71969057647493d482af0ffc1e840df820e1f4c0968061a8420d82007c06102ae52dc00780570096015481a81090fa216c400a801302ba419406f89d9120e164c2c8863d0bee13ec82f89450bf214b474a40df80ae012c0ae90650df2015481a81090fa216c40188a1d0ff6037c4ed89330c7204b20aec0570096015481a81091e163c343e885b10e1200c400c8015093e057482f84f909f618f42c989db12664e8c09681c502ea418c34586850caa1e0c0c087a320ae1f149d2941d0e3e418437a80fd106605e664c8c9a82bb015c0258055206a04243e885b1006213b4831815d20b2383c49589d301bd057638496aa81bf16440bc85f90e424172030c157296e01840ae80df0e021f442d880311aa1037e138803100c2055c38094b70b6205746b0800f0fa21c24025801501be1c044ac8a1d0ffa21bc3c589491cc242ba06fc7d10b6224c44ec80de84e300c403081570e0252dc2d8815d001e1f44384804b00aa0054138830705da10943fd8a17143a274c49880df81be1642212c7010b6235843e885890bde10944ac897b143a1ff443784bf0f160d844a4841b05bd12fe84390911cb641d2212c93113b23e72138c7010b6208fc3e88cfe84bb017c13c415d80c2055c38087d1296e16c402580550062004c17c825d12a2274c2c885f70bf258dc821406182ae1c04007804b00aa00c400a810f021240ec0ae80612a8d04363a087430f465072085c72312a501860078157296e005402a804b0212043c81d815d1e123c1408580090e0208fc3e885b10e1200c400c849f093a09744ab8a0f0ffa21bc0868879209a1e0c3de87c30fce1bd438b8061129904362d887d10e0200c400a805500960424087903b02ba09744ab8a0f0ff60434421903c821b01540258109021e043481d415d86060bb481f8e612071018638085b112ae283c3fe87fb1086234c429871712ba3c0c7838723206e0a54030410d86ea40fa030c27904f61e644118986801f055c3e894b70b621c24025805700aa00c4009849d0e921b840868061001e002c08490351e0a3c24822870102ba25444ab9379129a283c3fe87fb10de20fc421903d0e860ac481b871b2086132c296894509d641342828ea3208d0576380815c80c352dc0ab810d0fa216c4025805700aa00c40098061206a411411f8701013609c44a8815c84e31b843a4849d13a6253447e85910bee12fc748415da766097482682ed0eb240e2030d4b702ae043437087490fa216c4384804b00ae00c4009849d00c209140ae8f0d1e16417c04d817909da276c4ea89b513a6418c499897d002226fc50b8e0f025a0d7c82c818120ae09c437c906511463a8c83085051d2613aa138c6e10e921b543fd8273107e56d4828415d82ae1c04a5b8061048a1f442d882f919fd018621282710e02015c025806102ba1d243e885b1093a276c50f894b0b221fec25e80130dc217dc266804b218a1d6483e82ed0c4a28e2212c27100ae012c030815d12b60be4512427180ae012c37087d10b6200c482a817913b624cc707842482f316c40258057002605e42c8415d847e090c832875920a5018608686e90dc2012c02b8031002e004c2c486f912ee01840ae823f20be414c82a90590a2210a41b9939f02f22e520aec6f90e921f4424e827102ba) (q (ReplayFast.packedGroup 6 0x35ea91acd8106663792917c6251c8d488ea00823301a5486e61e834d1c29481e34888a4a3fb387c850c34d188d3f4e6238fab867237c2762d16701f2433a700c389078937066e08339066e30da6e0cde5069a30c2336c1ef01a50f1636e86d9118622f41e28ec51b820bfc174870b1f7e48048f587070152229c16e8317063238047e982ff05d247ac36c8fbf01520b7418b91df053619b2700c48d06860d143b78c829b8322f41e28ec5091a230c3858dc11c3a38042418707114e3eac9074e01917a123470e88c324021c1c453921b1caa38046c787391ca60f9c3f98ce51c7e05241d34e01a40222f42468e1d118e0f944278e529b8322f4762848d0db2230c6e087070e12229c7008e21066e120c6f992030f5e38bc291850921ee501c9034e018e0e1db443c90a1241d370645e8ec5091a230c46392010e0e229c6e088751c421ce419b8e571be60f6c1f38e0119d2410e13e81569b831c1c90d9201117a123482187391b821db48f2c34d1871410e45e848d208542862418e109d8b1c1c7625045923e2cd281ec34b18153e4e81e8c389d8b230c45e88a70e163b1417f8f932142395443c9044a143230c45e88a70e163b147c982ff0f72428420984112862479472b8ce90c6e39428f2c879246a4dcc15d90670b0a1504863c4d32459428646188bd114e1c2c76282ff214221e4860ce21069a3122065c0cb2446143490f40cb8a12147c91740c789be4182001c0cb0006031a850cf93208b0aec83384df26e53e4e17f88bd208a3e4a7cecf9d1b1d411617f88c3117a21d443c90450922532411b820301a60244883906701f230647cc829d08723ea48f2504585fe410c43a4fd786f207c2762c70b118622f4453870924223f5c7df9045117a3b14823d4c901a53b168238ec51bbe0cec76d4ec5a08e1dcc762833b1fb141f60348e98a0eb0d0419e8dbca08f0d143b7833f185d3f5e38492111fae411615d84df20b140f61a68e109faf3f5c43a8e549faf1c2481e86d91fae38aa81ec76d2079410e3b69036a02b405461b8349183140f6af190379c220d246c1501586960d346c0500b835610da701cd930eda360a43acd93069631221e2c6dd0db222f480a870710ea1234385920d09060f1439c8e0305ca3efc8f980a905ba0c6418b8fd39e06011446688cb074e0e7c08a802f00ca4eea701d20d247637064218e1e878b405438388750e16483424188bd091a230c45383c505ca47cc7d491e3053637046de43c5a41a48ec24188bd091a230c45388cb118e38747108d8110f60e9c1cf82a706660a6c91b90651bca478c7948363078a380c2248d3f03c6076418d487590ea098415d8fc9a0ca1c247d3c4df244921d646188bd114e405443a82e50e1647cc7d491e31b823e9c7e4833b1fa53e9e17291f31f7e02a4a6495a720ca0a747d34fd3a67a36f26e0c8bd06860d1419f8dc12992308243ac8c3117a229c385923b10ea3e4e6c78f931f6b38747cec34718893e4ea188491046e393467284091f1b18dc72948758e12489480a88c3117a21d42408349066e3f4c8058fb51b2635ec21c843710f61ebc91b8d8506f245ec2ea8d872712360c346923109ca362a43ac709244a405445e878f1f1a478c7c99431092208dc43a829d1da2419243acd931b1a306443a887b285a15e44f88a110f753e4e6c08333053a379483287af09a2534c9154f8d918622f47d491f31f26124410184391f3a3e327c9cd8109be3e4a80ac70b24314046622900f866a37ba805cd811b26110c6bf5003a276142489b4fff9ff6487c28890fa9ff7148c28490fe9faf484429185090a2a43e490a8fd7242d3fde28591409feb02a40684feb9c5e38142218e109fcf00740454fdfa63e4cc428591708cdb1b6446188bd1fb2363c6e388a71f7e0bfc1748713242247ac28485151d2e485433692169fbb41947edc04501a119b6461853d0cda13e27c6cf8d1afe10748fe4fd99b1e371c3b98dde9faf14f4a034fd39b263f4c6bf8203035612447da4fd3888611246c094c91a5d3f3603484ca9f971fcc2068e529f93377c2268dbc9f8f1f4c08383609f8b3ef49154fbf9f7e0bfc17e91049f7f43e418092189f7b1504a694fa98db21b5c7d44fa79bbe114469b4dc1868a30bc2288c089a6737042288d329f271b6436b88bd20ca019ca858953062e3e9c8fe91f31f263e7420e83491c053ede0838db09f6b364c697844f1b013e4e72a8e0b1f26110ca648e1c9f5b44f418092f49f5721e472a4fa9862e0a3400e82dc9f4f230c21a8437062e02c416e4fa1862e0b6a7ced4c91f260d2c7cccc0b186a11246244f939a9a57d472a4f8d8db61b5c1dd8953003e0dca7c5c6fd2d39210601d88409f0f230cad54f8585ea4fca051c0a1014534a60208d289ef70a7c9da49778df225da7bac2232be53ca6b0f93da9e473ca47914ed58e3a3b52753d4a11d4d39963378e649ee700ecb504987807a261a0aec47b02b91b3637d86cc9ee311dc7cc4f6f85e6590a7b6c0e72aad3dae0d295289e270bd47894f6791ee50020abc16502ad0b1e02182c69ecb1124b004f63844655127b0c23928113d7647593929a07125c6814a33848628ca0fdc47903f526a647289a89537012454d4f518bc2588a79ac8ed28d53cce35793609e6310142364f2d85ee0b8c9364f2986620cac56a4f279e4e) (ReplayFast.packedGroup 6 0x36f263fcc7f06860d141968c4ea0a301bc147494b811e252a7e2d3b71b7a134c9154eef854e0a6c8284dc78c4218b468a408f82ae0f146e39423011e3bba7decfbd1f893bbe1c482bb20b63ea424386d9119a232c62e8319240608640c48eef002a482622c82dea0b74824a5a4eef890e23344658eef0112480ca25408f878a508c6e38045090e0aec46688cb011e1d127e2d05b1f8a13449b5c30126d5508e0ab8dc705761fea692d32f2ba234926decdbd244948ae8f782e924554cf605580d0a40b481491249219fce01144908fe7119a232c0228a132b3148c691291050a1648c291bc0650c21481618090faa0b743f47fdc3012455317662e8345065a0cfc60d47fb8ff64cf41a183451841023e20a808f1386512a7e4c2191de703a40684eef9186232c45e8f2900ce0fec0444e75a4660c048804dbd85d247b2063c0c709c2136c82d40c7818e48826d1cda306860cb419f8d969a3334646958eef0c563bca065c0cb2462489428392369b4739d46de83291b453806039828c8ee31dbc3b88dc89b8f38040ab83c50dae22f4a1187091b8e521439c82b119463f2482e83011ff61da463f95210c72300a3b4c7af240a1da2a42c3c502ae3804a1186d70e121fec62e848729a5371ea118dc70562101438486d718fe1ebc7e4905d06023a643b48013268e3fee9c684df26d5371e19e94230db21fec62e87af290a3a7c6e3866d01824dac8828ffb05d24e2487a5485867a31743d78dcd0ff637642b1858308b25212a69c74520ba0ff49ae8768a98719b4a7180d2a847508c38485810a824172a11d4230f723f22a11d0612466137c3849422a96b47cc1739104a90b48cc64883011d2e4402a35c0d126a303a49a8543f88ca034a9dbd06524530ba4829520986020ba487a4ec9a4663244180831719364402648d23305d247c2644cec91922154c6445207a0c248a49104ec98682157c76452059d32004c9a34eeb918622f49034d199dd634943148d189dd718dc3188eeaa407083c9db831c98bb480c615832718b9480e195833d1b4541d6601832b19ed3afe31a95cc98ff5a6c63f832918b939d619d83271ce91fee83a933d18551da63d78ebe82af1c2c3b487fb129622f40ab8e1d092654847268ce522f31ce47c64157929645e436b88c70e72394c38482b30c7233940428157188a37f419a83db1bde480c3d784cb240945e636b894b057a1ce43848e5322f2482470e8493285b18cc726520987b637f413e9010a2f3415c901917909ba40dc904542188b2119c23283f11c1639546a68dfd08e6068442b88d327f7208c0ac943e9f6b3ed46c74f9d8efa08623fdc7fb0ed23e74206840b1ca64f6e31c8ce49f3b1da470e87691f3945e6901917920ad4f5630e8cdea737034c0f78e9ea43b07a40694333a43a0ccc1a58c30a70b18cc6215373867201f46684ebf9d82131c00e80ed1d7e54bc215831ca6db4db413c4f85861a3e12429c853187d487660c83391af53f167e29426a0bb487482d84d120b9487626c84df2439419e0c4860ea06f150403984ca9387029c490c1db01a91ede11c938a8ed31c2c1e2843d0db222f446387b7206e11642338465092650041028207046e1da439c870912420acc1e889c30f72419c7f3952f1fa648b41f092f197e20ce4668522d9bc20ce46194fe7802a3f9a833d20923ba16143d78fd305b647a41868f0799a218dc6f649c3a41a478c78387af05b6270c8f9905f861a3342783d3490b0a48ca4e1cfd305b60f848f9830d1bc124869ea87b91242270c671863319cd270e3dc858703064182490d20320ae482497885848ed321d4048939d1e0e1db4833876d0ed21ee438486d9245a416c83085850a5a1ebc29e80d305b6417c80d90530136251401e89c312de2484b48522d854e01f460c5067a0ae034c87b80f918713c1e9069065054e35fc6978d8d1832215c78350378f6e1c2c46390370e721c1c9ed939b20ce0acc8fe8dc10f5e4dcc66b80851d3248b29b9c34d07b64dca916ccd71c2648b425b955d1c2d48b6421922ca6e74e1461950678e161edc81b939b20ce3702863c6331c35419e15e87070f5e09fc74c93fb10864dcc8639066a453134c91453fb8e7247f29f9c6151c814f569ea9224a7371c2490692030f7248249cd87092406137c82b53db8e7218e48fe53d5857a419426984dd245648cc9e1c541278301cc74c539b9f7a48162689204a5e315048bcc4d3240941561ed8cd2a06f1edc4a5c745117a231c409884e8f6f1edc3fdc4052bc51ede1e2870b206e0aec20592e3087a0f541c587090f6e45e426f90348f6f1bdc21e83d5071a0e2c1ba870912964bc43db87b902fe4e6c19b8227090a26944e7863920aa091482d84970f1e1fea9cdc6391c3d1fee6f887af0ff638da978d17b20ca05fc9715037878a1c2c1c6838b0e8a252e384840d081e4e6c9e0894b069218bc31a8d871b1a17d434895c3206d252e31786351c2a386c2fa869125e240da3fdc17f20ce416c82a85d5008213443e981070ff614e44a58a16a78348948bd817f20ca3f1626d84d11f8a48ca9dbc42b016254ba9dac42b05bd4e8e31b8e4ca73b2fc41a58cbaa73732ec1a48cd6a70b055c971536184264d8c9a8c0a906394d1e10381e52663024c18e52f18eda3882971ccd7069a2fc2501ca03188d48d691a83370692))))) (q (q (q (ReplayFast.packedGroup 6 0x25943558a33059a0b2c006809d08e6215c29b89cd116e207c410894c92471ce48fe88db0e1237043d78fb50aba1e3c3dd8a15139e16048b390cf1d8a4c4461c850b09a614ca2aece13069a30ea0bbc55d02ed24869c283391e0d214e31c8bf08ed31ebc18b827f1d823d522aec8bd0773307406942afac9a25520bbc17718fe1ebc2c086dd011e086c0bb855d0772093c63f82f705f60b8c1578f59010a36cc3d78c8912410abe3d788cb117a0abc429855126921edc6e643b985c60bec17b8c7f0f5e160463f87af19120ee22aec17718fe1ebc04782e305f60bdc10d824f0dba0d0c1a28c750aba1da44298f59010a36cc2c08921808a233446592f524ee02a418c8a1312c5214e3d786dd0db2233446582af10a602140c781891b6608642c0831924ed214e46589211b9a4bd4911926e8ed31ebc63a855d0b020ee636b90cf25ea49dc18b87090ed24c44269932482ef02e4047824f0f1e231c1dc807502ee38746228335045637bc3d78e3501ba157c0818923139214e425a84b71c8e214caae8f5890a71ebc71a8c4501ba157c3c7822b00ea02e40818923139214e425b8e47096a231c83387af1c6a311406e855f0f1e08ac03a80b90206248c4e48539096e391c25a8ce50b0228420bbc3b90436023c12788c71b821ebc4298f59010a3b04821858102ed36ce02280a72932569a0bbcdc10f5e3ed4185804505261bdc45e8db305661c2439c91fd1f52411c1ed92bf1f7a010c0bb50478c664e2c70d5015a6ce040a7ded2472592097638d825c9f53081c11893309eb3011446688cb1242022c7f3806300ca4eec38383a69b9b01140458fe700c60194ad3952f046a56ba429cdc10f5e231c6e68417010a06248fe8ec10c1e18844294dcd881a37321dcc21b0772387462283351bde3d6439c8e530c7218cc6728e4d1ec218847234f59988a1ebc05c85811bbf1ebc71a8e1d1bbe102c6724ddf8abe0374115878f00fa040c49189c90a7212d425b8e47142322f446386350c1e39344c1c20527150ee66e087af0b0237043d78fb50616086c149808f049e1e3c6ef82bd0e0e1c2439c8265062e09f413f91fd1f5236cc76088db104618e47aa92e3049e1b6c37b825712a225947ac8fbd03220e8c0aa816106ae0ee41b9898308362844165874f0f753ef60a095189bbf377c10d4dcd9b9a47f27dac5770aba30ea7d4c73923fa18e49718f758462034a7acca33012a02ac166874f26553d56938927509a642026efc73923fa102c6e6c63925c536ce6fa834d186536ae22c82da986b08842278a3a9857278c4d04b179b4648d46c749fd8346560cacf487590ea431426890bc90eb137c26c92fe8f9f137c97241fd9f1a33920eac4ed1a9d074e0e981fd03a90ece46188bd0f9d086e0478fb507660a5410d82fb26ae0be47d4910c8437086c19987af129608fc45e8c451c6a21d424684932802393411985631a9a10f46228b1708b2119c7058e552a3a3d8a43ac21b188a0ccc3d78e3501ba1aac4a5878f1856353410f84070812339472994210c6e50c4726421b87660ccc3d7830b129622f419f834b187630ac6de89fd091a124ca008c430436158421e845908ce30d443a81a110ae19f47b1950713da27bc4c6893b2a7e28d47ba49fd867e0d2c61d86ab052a1e3c4fe4d7f8cce3a7a4fec40708120fc49ce8a031866236c23a88230c6e57646218981286227f422c8467186a215c43a4c2b929622f460ec46529910ece19987af129622f41d9848d0926500410d8233087a0ccc185894b08b2119c6158dbd183a0bec17c8345183e30a461788e12bd9307660c8fbd1b1a35fc43a867d1ec6068442b89ed29de51f44c68a352a7d0ece80a904706661ebc4a5878f080e10241f8845908ce0dd41d98d8f1b9a34dc6ef8ddd1b5636cc17186ab11a654fc23a882326d50ece19987af0f1e36f490482fb05c64d5c17c834524563d647aa8fa9224a30bc60f8c1d11b644341d9953f26d7215caf852099832361443a8d7f197636446be821f0d56037446a84730342215c9fd5047a02a11944a55015929622f4a188491046e40f42049014a07b0bdc17d82f9228140566c68fc9997618dc6c84fbd983215946c24c2b9b1e37346158ddf1b6634dc6ec82fb0ac6215c33e95069f6b252ca1f894b117a411a6decdbd067e40f26decc09068a34ba199cc5d0666363c62283311bdd252e3fd90151f690f1626580ed0639055e70080730f5e3b02047c6d9117a0f140ab808f1b7a252c7de952104c23f2482d8fe72411488e7f392230b094d867f3934924471ebc16e4fc9917a488a7dec94b1b7a055c7e482611f7a4d8426d8e74a6c34daca13534788520e8a7e4c3c502ae36f44a580450dba23344658c7f05662484901934726c23f227e2c343068a31da7d0c343068a3202779c2e923d13b260228ef3008a3fd418e4dbd811e055c1e286d90dae22f44638dbd1d9250041028fc51e061c2c82d83171f420b74214801d079e0a42744ce890656328a7e2cec9117a500411b870b271a3f1415393b70306332a9dbc2a7068a060c5f7522b985a0d146ee503787d2300a7e2d5d724193b263fd8c7f1e060c5c130905a9b7b023c45e9223011e055c36c86d712963c0c384870b1b7a40dc7648c9b1f893b2636b90370e161c2418b8fc49b7b1c2c38486d91d9231fc18b93b709ba) (q (ReplayFast.packedGroup 6 0x4c96aad8f6ca4670bec91952f590aa068c4419277aa26073a2b9c8d3089a089c2b992f4a46749dc1719232a5eb11341f38a3a8abb157441f86372b9d49d60d093faa4af38a4923c63719b148d61719082a45b0b6c82dd35720b548ae63e92238652316a81ecbf306522fe2711ce11066a379a6cdccd1066a335a6ccce1b066a37b260fc00d0e6e307a649cc93191524d620281fa830b24d40c24d9788520b6a6cad55126b611a421e8ced2b8a33e2698c6371cae3d8c6a74c2f8abe15ac7114c21a9be040a60fc00d0f4a307c60dcc2f1836308419d8327189d308661b832f1861306e6178c1918360ca46104c2f985e0cf41a383311bc930beb3c83410656365a60fc00d0f4a02446cc8dc3207a307c1938bf30102034c382870b2719307e00687a51b3240f439a8dc30f4630246168bef043a308c06980c31b2a366c6988c2f28621dcc34188d308b2545460f4d958e6a370c3d187a50ece1e043df8d94a4130d8c9d8503d801a1cd46cc87a506560cf465e86391b49369e0b883d29b3300343d287352216366431c910e9b3318e465d4d319a620cf41938bf318a2316c6068c610cf21dcc11488d708a2030c8a0951508b23132698cc2f1a62308c6048c290ee611440618da69a630cac6cc8da11a6203043b984511b4f450422c8da69b37119c1d94d95985e36545f78c25184630b4604868311a6114410e80c32a2a307c22c9431227a15546144d95865632f46cd8d991b4a34c4112855901821a0c46984512a2a44f422c8d949b871194aa84da78d6a369c5f78c251846307c81e85552b89369e195822d1b863654ae28d98985f369c1958c2e9b871ad42b78dc2a2f3310c1988deca21f2fc41988cd0a217364462383311be1431633d80bf22c9417e20394429a6f417c69b5081a94e1ada833ce891ca53ed67da8e4ca0bf353419e8c12a08f327419e8e4ca07b08a41128c28a01f280c19f922a9fa7187c6eb4ddd9bba0cf46514fcb88ce1e227decfbd21ee0b8c8874fbd85f20b9c8f44fb5993a0cac7414fa985ce43ea7cacfd31f270cb41a28c5e9eb30cb41a28c4a9e0f3c1c1a283391bd93c1e62d832d18853c1623487889e07300c1a08d0c8cc3080c3304ea987ce0f647544ec5a9e21e226efcc7f1b8137360b585ac9b6718e466b4dab8c6631f26d1c6331c510036382800c991305647824b1784461114a754a118c6636ea4b1c8e527d626a2491c6870cc5241e34a8906910f31fc6e087b9988a1ec68078e1c8ed72c5c6d192351c3a0cbc6f7476999ca18d472646f7822205ca2bbc62b0c6e39022b9c887134115a63118e488abb18cc67144b9a69a44d48958509225d003636f800c843713448614177861a28ca04ec5c9011f142451b400d811e086c0bb86d9001a1ebc04e935718fe36ac81e409d8f5e027445e8c451bde0cd470e952119ca101424991791c990d462028e1c869f18e4729400d811e05dc127800d05f60be436b8709229e0d3c2c09166869f13749c68fcd099e4562006c58100190b1e0b883d0801b023c10d8177013a1ce472987090e0e311471a855f0db21b5c3d8830b05261bdc463800d05760acc7e6834f058e3dcc4a8895512ba25c47de835107ce0f6c67290431bf90b1e1499155058e442a1a7d257264a0b1e644825c801b023c10d8177013a31142af830b052608fc37b878f1d8a0b1c12c895112b225544d88971140e0d4446f800d0ed23c0c1a780f921a242dc9fb8a371f961de2006c74f001a1dd21a7c4051bbd02761a7903d26ae027436c84b90f5e36aa25cc34f05f20bec04e84b909264d242c291668973101404e434f917a0274a908739069e0aec159849309721ebc4908fd2897322f4a008207091a3f9c3b5434f813a15a437b82930e120b1c12c895512e225644d884b90e7222f404e9521069e1ebc7e988530f720ce49b993f71bcd0d3e3dc87090e0e120414986d90dae1ec4185834f0aba03e49fb942521a2172451b455d8e1240ac26f914889731ce445e809d2a42157415d82b30972231c45e9401040a0f442498fe70db215dc49187af1fa60b74916896301fa15cc6214963a5aa495c93b83e120bd248e45e9401040e12343b5c6d90dae57843d84577a21a459c7da93610f5e446c18685771861157604e855d0ad3101425c455d8dee1c24163829304b215744aa8971013a12043b580fd0ad230e23b5c6d90dae433c7629311069e134c18593250f6215149fe8c388abb40c48a784dd22ce16042a084bb89a6456225cc4930b0d09e62028492813b027413c935718fe0c5c3d78343068a31d419682f905f60a4c37b86d71f9a248c4ae89510e12453c02193d084f337043d7855d0616027414986f70dae3ed47e689630e120acc13c8f7312a2257425c876b0b023e4c9f89250897337043d78fb50b023e4c29192fc84f337043d78fb50aba0c2c50884bb097236cc64482789b6716048854a119b821ebc7da858122a9258e36b809d1b821ebc7e682930dee1c1c15d8739056647f44b18a11191325749d74a119b821ebc7da855d06161dac2c0925692c74b2c4219326924744343b5915890433e544a8481f803e022a3b5c4bb097209e204ec24f013a0bec17c938d0e12137c8a7409d9b821ebc18582930db21bdc7da8709058e09644a88965124616047c9876b27fa4e2427c809501d20b343b4831c801b) (ReplayFast.packedGroup 6 0x3a0e31b8e8287f3355c199823307f250026efd4fb1bbd3e563ae82da9bbf1ecc1998ddf1f2a18dc13c8f069daf0074076952e993b3b5c1a08c9ca6af1e944905353801a24828f0c2791801463e2339430a2f30bec17c90eea21f013c049500fa01e0bfc1729264a01f497c17492b8a0170ba48f54e4fa6a651826eed5d72ba936f617d82e3231d34de22f836b20151ee654783e116991ec652a83e114851eb61258249049a56923b4cdbd1a6d0fae8078ddc833b06743b4873b07d606743d684ed18351eb60ce83eb0f5a45e460d840909251eb61f58635221d1da60ce87ad07d61da427687b88ed31eb41f5819d066631143d8950b0ed137ae83882a323c12c863178e3e833b0fac0ce8b2116250676727819d0f5a0fac0068b210f724d5c3108deaa6af1e843d188c726d6059ca6f860f293e00842654deb9c2e30fc19a8dea9c9f0fac9ab8e4f16254d5e0ce8e3707d639043168e089c47388c61c510b913a1e2a727c19d1c6e390620384929c6f38dc72786271c8138de3168e369dc704d40c84e5187ea4faa71ecde1066a30ca71bc6331c792c869b0819d96420fac58d8b21033a124c1f58405221d2c8631c94a70f5a394c3d1800d16422c74a4f87a1118e53bc2b44e33a6ae379a706c7bf0d7934c62308d309c1338546f48335187934c63cf88c306d634c26fdc2050c19193627281a510b24f94326858906ae3b8a4cbc99708a937b633c8e2a82db0f3c1e6816d051934c69b9843503660b7258fc67b1c5506761f5819d0fab2c4c3ea8b1b9b362fc2589d3671c3d1f5631b8d98833b1eb41f5800d117a06748858e53163e2c6c6238ce71c9e1e8c71b8563080a50042468233087a353ca3e84671c1a395ca8e8d30833b1eb41f5800d117a1e3c463819d1c9a310c6f68b111626338c8bc87a3044a11dca4f8e330d561014a00848d040a08cc6a5947d08ce382472881a111a6215c9f98dfb02b2208c3ea45998b3218320cec8bd183a15dc31b819ca8fb22f422c937327ab080c24853738f3e230c21b8439049a0dac16e8029293d067646e86a50f5a0fac0068ce517e2334453f8a8319521e8c11680db293e336c2b193d50b3206744f686b70cf633620cec4770f1e231c4e49525033a12d448681550c2115de9b98ce70aee393a9b9d37328fa38f2887d10f1975552e0068a3aaa8b0a4415e54f3881653caa7ac8152c09509634286c0a5e31d4c3c24eeb90323baa751c249049a0f32707c75d193525f646188bd12f9307e7b284490342567251dc71d0e7924863a987868f5b0fac45e87b30666377c49087ad0826231c40a884e924324841f587b31bbe09e4199492187d63e5445e87b30666377ca908920916f1eac75147ad87d622f43d983331bbe548497887ad116e542c3158f06916f0fac3d688bd0f660ccc6ef952125e218c47ca47ad9bd20ce461e43eb8f5e1e9460f8e350d56003458a8b1928ba509445e88c7188a037445b87ad19ca54848218e1d1bfa11c4115936b1c8e057c7078e5307b6187472682390d824e4c9ef86851caa3534725844f1476068c1f54e0f917a231ca7a47ad8f4a2c5458c945d0f5e1eb470786231c8d383e46394ee916f1e9460f8c451c7e551460f87a5284a22dc463800d162a2c6470748b78f5e1e9460f8e3501ba003458a8b1928ba50943d488c3117a1e3c4638e532a963394a9090431c3a37f41ed822b11be208c45b86171c8d4f461b58436916f08e49c5855108e21aaca26955d0b461f8425a8e4b0a7227444e689a7116e121442a843d27a23952aa5c7a5183e18c472955479a9a113c72a55458f4a307c71f86271c9954b666e861519bd3fde9798ff725c947468e885b5237d54a600d802901a9383ea89945c983f509470794fb2a161ea43d6800d118e307ca89c40d100a5812a85c23b2bd153ee3d287ad001a1cf2a7cc45f086d529ea538ce70c5e3902a53c6390c5a337290dd55d1f9a3d828fec40b1ec1383ea5391fd1c1e386a0cec8c30f1e07fc0ce81a30a6e338427185a30cc947f6a5394250f521eb400688bd118e307c31a86270c664b8c90d91fd29eb105c401884ea9e705240cb4c1f983e0d3457f8b030de953be2cc94eb8c1a18240b784caa9bf12942508608a9ab5a04b2c54b5849a12943f686f4a94f50943d687af117a231ca9094b519c6573caf48413040a081c24694a70c1e39163118e44a96b509445e95210f5a1ebca5a95e908260814103848d294e18d4a7a95daa96b22f4a129521265e1eb4a1288bd0f5e231c202848d2802081410394b4a9a70fe4ac38a2784fa289aa5ac60f294f132c00e827f2bc152662029400a90b1014233848ca8fb4dcc2bb8cdca84f2c4458986f4a84b1e943d6800d0e81508e3198e52a8430fd4a8d53f783ba03529f9c367079d4fc630d8d88a7d70d9ca8d53d18f0e229a9dbcd910c423622724d3b71c9e186c72453b78c66188472253afa75e18849f953af9c7218b4724539d8c6a38f29b9c6310c52338a9b5c599289924a64948102983f293c52686f49407280c729400d983e00343d287371835315e3108c56a6cf311c19a8df0a467188461f4d999b32310a648d233192139ce915832b1ce5307e60f9361917a417a6d2cda5067a0c9c62f4da59b4a0cac6165179a2f236329abc33118714d363138ce29b9b183c6e68608a66302b416e53279ed6))) (q (ReplayFast.packedGroup 6 0x535482a8ce69dc744d428292d09d7f491c7164d31a28249bc17692189a3f046c2d44b87918e1c94a758cee8f731ee468f49079d7e241c5c34d1784c21e1a3dccd3107ce1ee25c3cd171a4d2a365c3863715193b4e38287869d9f499c83c84dd24d9345e3168d169a373ba430f8d1a97f718d467349f993f252845fd8d169d9718bc5dd4885a4ee22124cacf63132a54fa2cfc9370d3d06c60d8859e9a3f347c5534ead8eb614f427a48a58d162292746c22d1d19047ea2a811f266a149429093089d5334749694e9b8d12538a746c0bf0cf6539a743d13101f2426a742c4e522b509ee02f827a9d07053c0fc4e81840a1b026d0c8090749312e6d08c4a9cff1a24a7e4e7bacc63b3419a8e809cef31dc64b833718a9383631b8a429b4338341a68da09ce3405435b4e6fa6c60662735c1e50479048609085ac9c1b383474d4e67824a0e8a72ec0450115312e6318c4b18d131ae6358f9707ce0f846314c6b990230141ec8c6a9c1b0ce472c4ddf91ae3bf26ebc6932a79371e10186c29b430cd472f4c4b866e312a51dc7bd1475241e31c890682f305d40bc4d95822e17aa682c019004e033a656ccaf07b632b267dcd0507b633ea698c7b907b62a2268fcb8907b22d6268ec1ab1fae10da68acdcd19d9340646f848499f3045c0a94cf78a1646fa2cfc6650cc6167c3514cf59a020f6c6864cf39d52595a678ccf10c4618e43178ee899e3371c68d86151a3d33be39284c699db4cbc68e4cab994e32ac5ef4ca78c66329a655c61b1795329e3108bc294771c1451d4c9f8eb613e23d0c0a7014a08620adc7a102b6067445e8c9f0f4a417c3fd4ca1abee034a64fc7a102b622f482f8c1a992739741958c26991f30a42ad8c24991701b42654c7b814e4fda638d23520c9317e3ae82dc98b30a748f182e923b5315e6ed861b1bad313e05882188f431e84aa54c15982a188430a8ece982b3b4c3168eca98234d8c771802e8f4322f40ad9521033a1e946088c6f0f421e9445e9521182a0d041948c56982b1e9460a86211cdd3056195862118f11e863d087a3118e102c90d4c11833a22f40ad95210f4a31bc608863318b60d047394c118f4a06741948e73033a0cac19487a1001a1e7c52d8a5d0dea231c3148c7726d6187463c40d583ae03525fdc61d1a29241e31a862f1dd919e601281528c9b3cb490b82e523e10fe6107843a844f1164a18415ba9f6067445e815b0396089c195832717de5214113815b033a0cac1968c03064e2fbca7d81cb180e370c5f691e102b60674113832b180a0cb4601800d29f6072c5fd867d11a61dcc326947d17ed089ea7d815b033a072c5f9833d197a089c13c8cf4844f2fcc0ce81cb001a0cf465e834519ee089c45e9484844f08b43d18cf30ac622f467c82271956365467842278f4633cc2b180bd0cfa3d8c4f7893b162e51f467641cba07a0cac1a08cee82b753ec0ce815b039630446d28279001a056ca7d81cb18220674113832b1bbe419c1fc8ca68c9b1144aa093592c2d0fe664f88d71d5a1e8c45e8c8b192619e43b986b713de286c1fc8c1526b65544638843d2c2d0fe66458773193e19e446b8ead01865454a3e8c70844f53ec6ef815b03963044833819d1b4a317c13c94fb1d0a53ec74688d70f4639fc2b182252b22067473d867901821adc4f8892700fa040a0e5c19d0c7231ba0add4fb033a00341fc8c7f18de31ec113834102b618dc739415b96562cb4a4f87a31cd6037411288c3117a202473485590182056c4838d5282b72cac596949f1a62398c23988091cd21e8c73586ab11861e3c0dc84450342034c6278e6d024e072c49c898d13922784486864d0a6e056c73884e31cde1a1c2d1865c989f39a445e86911dd61efc3619165040619d49fc8e70844f31ec0ce94fb07f231bc63f800d189e089c31b922a844f0f9c46f822714a2294ca4f87a318a6230c45e88091a623134628843f090a26944cf899d131a193462c86871c1a229263dc19d29f60fe46378c7f001a230c45e832b0652296c52e949f0c6e31f44048d3118da3e541608c7b120e303a63dc00d14b62974a4f8c73033a22f40dc844501a6030c8888c8f18ee1a4477591190f7e19d43618c7b04064fe2647c0c3024e19fc86f9119072a228c82d4c6f98de317c1a08e7698df0cac1948c8087f353ec0ce88bd07f252146d243f9a31e0fe2608c19d29f60fe42498c110f3e50c400688bd183a51f41c48f950f16034c82d4c11880a0cca1fccc11033a0fe41958327117a18dca428c28884708044c9842298cf10142464c1187f253ec31b8da10f460674195832708ee003445e878f118e32845368a6b191e30a4469949f0d563074202947d1822500463782052a82215c9f9898f18ce208c5004da18c6e377ca7d8fb487f353ec0ce88bd07f2119c24684050c6e368272ecc55067a36726aad17305d245ea1fccddf29f60fe41ea83e1117a5004102800d1d06355431b8e5c9aab231c75193f3293e18dc59f43f99bbe53ec45e83f91cce18dc6e18d549cfb58744f64e67983a355a1fcc3f9001a1e3c10e8e830f4651f431b8c5b1d0e39f472e8e6711a6215c35580dd08ea49d21fcc8bd26c23c7c1fc4da198b60cf46d04f1f9b863c7a9b0c1b91d063c7e0ce800d117a231ca3e83f11f2a50042468ea3040a0f3c9f9837d1e3e527c01480cd1f79) (q (ReplayFast.packedGroup 6 0x47442e585b9262d5a6e3a7877aad33014ca0d56958486026447e56938f8a1e2284dc6b10d6659da690c7011a42426aa98c1090b82164e3e88592a2eb010c0209174a6db1c3ca9846cf8afe56942c046c981321b1e36786c90d8e4db416646cf84b220844a886cf12ca0b32410c82104b15a46700968981e24f02b40c1ad046a1a240fa5679840a5002408c82f0c11200e40888030de959de39084c6aceb178c4d1567391d61a1c35e538f8d0e4e3ab12c0452c4959a60b396658462064ab31d6472c62198aac1d5831105598636d8ecc93af585401f810713ad596e1f8943290d706d44358436882b105411b848eacb31c8477b56578dbe1bc440d563189461c34b185655ab321f843ee82150c19593620781968b47168c41994ea9bf704ac4178dfaac934dac4675523841e19926e3c1b52a45248e47586871b8e248ab23c86310ce1bd2b22c7a326f512ce02a84b28057006401581528cf3005433c56438e3e20cc37a5641809e0332b1fc4b10bdd58e647886bcac631d5c37a55f5809a57d2b17c1eb2a3158b62ed947eac57176c1375625815600bab11c0a501564dea4dec3071379587e08b802eac1323d435e5601905e5132afac1e929d10d7e3ed835eabe723b424641c18e060702af8c8f12905258e11789629ae701240338d72abdf200440588b6abdb11f441888ceabc7207446383b704ca0c8a632c0b518c9578611c86beabb711ac45655d98e6a1cbc37a5343a6860a42aebc8370c1d5736252859b29795696a1884592b49568621695a0ab571e949c895ab063d569624987a508121014aea95cd0dae1c8cad295ab2721575637086d90e8556060d0953f2b02583aae9c7012c61574684584d1211156760d0959d2a7d3e767ce9390a3ab47548df850723915736a1884930f4a0fc422c95c905be572e18f937f01da0a3aae4c01d01d20a3c9c855c78fd21f9446755c59066233c3f48610ab8703a49bf55b58bae540a8b1d16322de45442dd916aab5703a416f55a99d321c84645807327210ee647b83b8ab4b0c7c9bf806b0562568e391959707fa0a3aaccc7df0fba233aacbc2b12945564e09c814b2979564647793d8ab131c1439e5587905a20ac37a556d91e61024a2f55638b0e562aaadc165047220c4a5c8403032a0e1cb025557881e102c3a2554b880654324decb35137a2512821c8312085550605c81f0aa7b1de45068002aa5f180c03884ccaa5b20bc30755258dfe27ac3e98908aa3b117cad64e7b8dc21ba473d55158dae1b6ca758dcd1cf716b400f84ca9cef39ec73b540f894201a4043940e89fb1d5c27e54fd898e33bca7dc729119d539e784873c9f8b3f143a254d5897e0c8c3d78ceea94323c436041a9827e04cc23f94bd043206a4a9a5485ac3600bca5e8067064551f61248324a8c30064010808c9aeb17d46ba85eca8ab01b426453fd82ca06427e2c2bd0e461cf2766c6e30e79325e64b8ecd069a0d0471f4c97992e31da651cca30682394a64bcc97068630f2766ce151f8a3b3276cce1f1f423b629fcc61517754fde3718c8aa7e71b5cb3b53eb899a01b49bd53e580d202329cec75f09e94e4e3aa8784a6e711942038e94a6d71cd4397826292271cc439b8262826308e4095c8f12715020e07c82f91226020a002c131000a04aa9b0c7210e814d6e38286e10eaa507439f4f799ef209529acc2a31ee54ce67b38a15840e4e423ddc4e50f2a23543b6867310aa1eec50a899d139e192c0ff8536a66b0424083928c9ef700d47bd4977807225da86ac7bf21a933e60f58cf89e5b1d9c796459990661662491c85f124548de476948499130f84644512f84724e4a833c79d2a493dce37e8f729ca320d47284d3790ca34da163c83b058d38063968e008faf05443eb46418d4e190281ec6a72ad9190e3558642821b1acc086472780d248da0abc72702ad15062a08ec09a371ef481e45038a3a140c8974bc9a7fa141628285150a3a140c8a34817902e419a5e0c04901ad2a9668d8eec953f2a7c5e48aa4953f4cd454f862517814cd631b861d153134c61828d30a65f336431a8e28a63f4e7466e42ef85de0c1c17a91ec85df444c17790faa4372f1c5e9858b17710c16182921aa2c31d6c27a4505a2c2141428b9308a2c3453c27f9160860b0c24179830521e9486e90d90f905de444290dc30724354b4e0348ec0a3a7376c6ea8625199136b66d694b30b9616d48e952778e1e58a28adc50722b549d62e0914a81af1c4406b526d8e4e0a2a7e9cfd3199a18746634fd38c6e3f4a924cd910c66363271cd52d0c4618bc71c52479b0236441ed8d7ca46b360465d83e71b2148ae906913505da499290dc2f5061247aa90ac5f5120d47862dc85c7266d476e70a8d450882381a8b9d2110a164852152c2a50532492286ac70f1241244e489825487bf0f941ef8df487770e9c1dd83a4a093435482090490b7a413a86ad1730baa16fc86a5173a17e170485c51198fa61ff267cc04d0bb633e284dc7d10ff9419e4078742a0ab18843168bb2a07b1c7438287408767230c45e88a707662024a4f4c5798ae18843198dd4a02b405431986351999405666486391bb53f5e7eb931f0b6e4c5a7ebc5b50b924ce27dac37b114d3e5e87d84d321f904863f681209e5b1bec9134e759cea0bec8b382f91ce93c7ea6a8cd69dfb091c12f802e9dd7) (ReplayFast.packedGroup 6 0x4dfa431c7c10f921c8c12484a32b0e1bd46d888cf10c627d42bd869888df003c291846f2111163e291851d001e4a2c292928f0a224a242d885e70bb64a4c94686f90fa23e948448ceb250e17e42c79241136f0acc03389b5808e02322c7c71b093a1444291800f2512163c29693891f0a496a2c7c5110a46003c944871b00be13044dd89b712de26d4687858f24b618f463246c7801e148c28892890a3a4a2c6759287037a3f0c9c489f524b60bd436387430e821f243e088cf2bda507441794d924f6490418f829b061a367a363c09905260acc15c924123ea017c186803b0d8d3e96291800f0a4a4a3c2ed928d0bce4a4c3e885b10a3a4a2c288928909b24a1c9a0853b0e42496c74c93c1098e007492085f709ee18f42c789db136725bc687446f8a46003c28e928b0a224a2423784d9250d003e0078fa509b226ca7d2c7f7160240ea4d9c00f0a3a144429289b31f4a1f6495385e523353e968cb85e5253126ce95085e523311f66237853b1382004c00a8fa50995003e007801526dd090e26c8b012125003ea5b851d0a2214943ec86e1001e090c2eb92a1254e479c94e42438fb21b84288908d04864a7c4d9929723cf4a949c049b389b2003a121c00f0fb21b6437094b70a22149412189c1002613644d984cb0a764a842f192a293674a642f1929a8487003c0bf81090fb252dc2d880390a221f4442096a12cbe47e48fb876323ce090c04c89b2ad431b64370965f138247e4952c01323f714ec265508d801e52dc2d8851d254a04240bf88412cbe47ea4d9c49d00ba17e400889db0b21003ea5b85250fb21b644d985d70bc658a4846800f138126ceb14908e8fb352dc29287090fb258a44d9908f0bae42324d9c7d9296e5a842eb85250a2214744d9929f09f214ec26c9296ad431494288851d0fb226cc95084f90a764a723ecc7090a3a144429287d925424a9c27c96290a76423c94ec4d925311f66a5b85e302121c242d8851d2cbe270400787d923f605fc42047d9a96e178cb2f87091382003c26c8511253a1f6495196a125354a768fc96a123ed26ce953929d13664a92b59c64f0b595ab638387092525592613e8322aa9720c4aa5490f82b2243c64455598822582aa2dc1a1089207424fec67713f9105647984149b63239c3e096489a1f0c3478940f78e0a03da139c97304821f4c083894d11fa09cc6d84cb799ce32dc6878341180934ae3589558996f32dc6738c05067a5ab2693c3f1051d344e37186db0e8532de65b8d0f180a341e1a08ce6996f3014b598d27045a34b46738345067a34ac666857528b632dcaa8845b087a341c42b95091a25516e2ba8d2d03723d8ca058d2d19ce32dc33e945b11ee2c5c68396b588b2319ab59cc0519ce0d141a08d2b2b4a343ab58c7e706e55ab691b8cccad5317d44d985f0ad4f124c798849094770acc51d8322ad4b33cc695561f808e587ab51c47502b22462b4fc3ad053a3c2ab4ec20d086d19ae33584e52ad71adcab5864aabbb1024246554191ee12329e8c86527a13a362b78e8caa7b0fc4245547d88b210142455367841a07c2627c2d9015a313a88dc01505b12a4e1f882c695232a4c548802e8a33146c28c914e86bf043c1af50458eae13ea79bc7330e721bd2051c0a31e6d1bde37b8218a0231bb436f878a85d74414175911a9ff3595c1cf4f1f8a2a5a7275bceb71c5e110c7024eb7889a10fc75b4eeb9dd63c7a7f8c45f05b13f962da85c922d53f5638287831f831b8436c873e9f6b1b9436e873e9f631b9c36f873e9f171bac36e87829f071b5c2664f698dc257727a3c24b28f93c7623f88f50f4a233a71ec831079d37be1b283ca9b83230c21b4d7b8e12535a177c2ef24e64894176914e99d714ec83e43ed81f20312064c0390386032219bd04512b106f66758ff9037a0c0417483ed1e8d06f61d683371faa0a6c6758ff908fe37bc71e81bd1b8235ea71ec47b28ce58cc7f885111e8d37be19b8fd5075a0a6c6c18dc1866e3f5471e847f08f237046f7873b202138f61d6847b08fa11fc23c8de51bea06f41d582db05b23f04374969e9bdf11f423f936707b638f219bc47b19d63fe46f794672c663d1c7f885111e3a3ec47b48fe5065e0cdc23f82db06021d241c48f8b1f053ec66758ff91bde58cc7a3830108fe11e46e0847919d63fe46f796331e8e0c041d68f1d08fa37d41338d8108f611fc16d94671fe214443a48f8b056e3e0a7b4c301066e0cd47028441088654f278ecceb1ff237bcb198f47060211eca338ff10a2211fc6f34def99d63fe47d881bd05d237bc7f2838b1bde3f947fc83891f0628d404f4def88fe11ec6f184791bca231445f843d088610746f98fb51f8133ae23d8209042211fc23c8ceb087a59447d881bd05ca28846f28de31faa10742208fc11a760de4aa080a099d737bc78e8fe52ca206f47d883ad042a082423e847f2d460b9c17180a11f063f041ca83891ed206447ea817d075633aab51c3ad1bde3c7414e805b1fca59440de8fb12d460e247c1803707161b2404f56a388fa11fc7f29651037a378423c8de5075a37bc78e829d1af6099410a82091faa0af41ec8395032233426f7d651037a3ec41d6847d08fe11e454d8f83052a0b8c6bd8de51bc20aec7ea83db1be21cec6e08deead4314ec27c4eeb89023baab4ec4a72742145c289916ca3a3)))) (q (q (ReplayFast.packedGroup 6 0x81c9bd875727290a3623a882313fd096e0b29050848310f417b8fbe8103090460c808117e1090603f807d197505be41d8da6813308641e7818f0121003e00785230a224a2428e928b013249041aa92870a4a4a3c0b782410e46465418082f504b6007405a828d033a4dfa12dc523001e02649208511251214749458355250e096c033846e84b7148c007816f232a02649208511251214749458355250e0bd4391828d051e096c13742f580720a4c15982ad056242248fa927b00ba0bd21aac53b27810bd60be808285df1cd4ac3426f98ca536c27b425b8a46003c28892890a4a4a3c28e928b02de026492082410e46465401c81bd1f8618f432786550cae4cd4946826f0a7a14ec94382ef0b0e1f2446783c32bda49ec3a1870b2d5a47d42e087d10b26096c42042ef8e4606f47e186b90d76233c10c83c909b24144159908884df195c32a87232712327c2c0857f26fe1f2435d9343119e0f2410c4241a32a084c035853f060e3a643279287251a15fc34286890c1617e42dc8d71017e325204cc00f0a4605bc8ca80390a3a4a2c292928f0a224a24120826f015e14fc18384f92712193c370925b266a4a346458099093a4a1c02f890512da343a137c523001e0994177826f24b614449448763016a4e0c16e426f8a461474007928b0a224a24177853d0a5a09bc943805f0e361264120816f232a00e40de8fc30a4a4a3c04c83550f92343c4b689b9120a130408293350bee193c17a43558132148c28e800f2516144494482ef0a7a14b4137928700be1c6c24c824102de465401c81bd1f8614949478d0f061a25b44b389b9120a4dd42608105266a09742fb864f05260a6c2d7874524f62134ae342f5ab8e16ba177c5230a3a003c945826f250e160400785230a224a249c4925b0132017c24c824102de465401c851d251606f47e18525251e1f04687830d12da259c4829375266a09743278293053613d49ce927b283a5752137c00f0a46147494581bd1f8614949478511251214ec74c801d00e213dc32b82190d7623fa0b7c523001e1474945851125120bbc920826f02de0bd4943853b1d32007427b4307815e14fc27b42f5801e148c13792410a4a148c007928f0a3a4a2c0de8fc30a224a242c786b902de3ab4183928d0bf2319492d82f509ea1b842be42f580be1c6c29684c1136626ea0b7c00f0a4614749458525251e1aec35c858f037a3f0c28892890c9e195432b8689251a05bc296853b0a7e4a1c088871b00be17e427884c102a626ec029895b276647d20b7c523001e3f0c0de8f09251a163c28892892712496c17a816f250e17e41aa80af09f215f636c86c708dd0d567e181bd02de4a1c088835509e2054c33c8cf10026327caf686f689e306f47e193ab08df136484443558c124ddc41794a682df3c24a7e8e99191605bc10c426f801e148c920851d251606f47e18525251e1444944826f0c7a193c32a928d0afa0d549cc92930fa216dc2bf852d0a764a1c38d805f0bf23a3c26043558a46003c292928f0a224a24920826f0c9e4a3432a858f06aa147494581bd1f8611bc47f852d0a7614fc27784f1250e1c6c02f85f9098226ec4b7895b122e1d14a7382930e163dcc8fa4917801e148c92093911a1e0b7492d48ff8a461474007857f251515f63e0853d0af911be0de8fc30f9215f429d853f250e241c9d584d92ba109be120858f0a461474007928b0a4a4a3c288928918ca1a6492d874f08de245c3e488950afa4a4c296853b0df24a1c38d805f11fe4a34b30826e929f1b6c39e48ffa50e12643e888fe922f003c29185112512319492d874f0a4a4a3c2c7869b03da1a6428e928b1d5a09040de8fc3060e4a3424e8917119e222c9ce92930a5a14ec37c87d1250e1c6c02f88ff929e17e447f84c0922f148c00787671182229c1cd91f5061a28d2237c5250a46003c947858f0d3607b434c876711ce11bc4608845114d11be291800f0a224a24292928f1f8606f42c7851d25163ab434c88e70946233c3af84fb004e36c42c34307ab8e09ba177c523001e163c28e928b037a3f0c292928f0a224a24124872305de4a34327826f1d5a1b6cae387e50f921ae439e93f50d310bbe291800f136e163c177830708de17dc25f88638bf24a1a3bac65527390d5632b81d90d350c1e00785230a224a24292928f1f8606f428e928b0e46163c183877510c6148c1aa47758a460d543a143078a460c1c1aac5b72d590c1e2888523001e4a2415691f5060e067415887230492163c2518525251e0d5439e877511821d7c13196470dea1a643ef96048eeb06f47e193990f990d561498523001e0ab48fa8f7312aa281c4b8895112ca14449448525251e3f0c0de851d251626dc84480f9060e0ac493d87230492128c3d987c90f820d542408483250207b43ba86f52b321f362db92928eeb148c00791f5060e1bf428892890e921d8c3ba925b10de257c20d846c85df148c00787230492163c2889289094606f47e1876701721b4c36587cd0fa25ab494986f5291e0e6c3ad875f05de47d49cc87430e7a206c14987b310de0abc7b9446f801e148c844803308de0a4c15682b123ea49ec9ac80f912a225644e989170b220024b47446f8e46148c28e800f251606f47e18525251e1444944846f2946218e3a087c90f82218c3af87632bda27d6147946d00d6) (q (ReplayFast.packedGroup 6 0x69633384731f422dcc2ac80dd0d561284252905f16fa13947b581a513ca27a448c89cd02aa14d430589688a4f29747d08b7316e2156437786dd093e128425184a5045a3a14333852b16fa371c5ae85270a522e3c46b88570d6e27bc49d8a1b0d5e14c44e38b8913e22afc3468b7710361fcc43f8509260127c605f945a938f149c7d08b730d5e14c435a8a5d16e215645c280230036128439d857f15c2023403f90c28d5f3a143338a5d1f422dcc5b88559045a14a45c788d70d6e27b425284a30a562df46e38b5d01ba1aac6ef961d0d5e25a625b8b7a8d5f2074a6f4529894a128c2958b7d1b8e2d743578e850cce29741168fa116e62dc42ac8b8501ba11fc4748f3310be1a2c55f88cf0cca2ddc05f81a1040608342948b8911ba39c49e38075024a049c0c98a8e8a5320bc3098b7a8a4f14ac5be8e850cce29741168fa116e62dc42ac80dd0052006c25184a512d2149c29489f111ae271a4f8ca5d1f422dcc5b885591d0a199c06e822d12d2149c29486b71ce227b44e484d31d71271e5c78f330d16033c5bb85b522b9149e7d08b7314ba03745b88559045a3a1433389690a562df435a849f094602e405f8abf0d1a2ddc29387672335149e25485268a573a143338a5d045a3e845b98b710ab2037427291d30ece25a429589c581822c0a4b4c9c5138e27244f889690a6d474e7d08b710d6a127c25190c5233715fc5e450c58052006c0684e858d6a3e845b9857f1d09423615f89949d0b29745b885590052006c25195fd16fa06b455f80cf21892e165c28a5d068a2c0a491cb7114ba00a400d84a32a02248c55f80cf16fa02fc742505f8d1206b27d0c7af0942128c078854e9d83083410281f49bb720bca6f4db5894212946d5c1670c1530b625286270c5e18b430a8aa117be58045e14b2d8f46151a0d6c1ad0cbd284652e8b0306562cb24eac49f0946047c5c947ed8c6e187c3f68bbb105e2eca3f6c61f29be2eca396c0f1115d10c62858b9284db0ff4246424f87fa20c41e782052809069e0d3813903e905c620194ec813301a44ea905f08fe474c6da91e704da05c447788cf01323b041038091011a011c8cd417182e2417c1368dab23a636d421891e708fe275403484a1012202340b38015008a011c0258049049e081c11b818f047208c49c8860d27821cb49ae80992762233c3f688e92492284451c846d1f7d2846b0d82d308523efc3e3908d26f65aa46ed426d8e523e847e6935d2b19093e6d591d3049e09b46c687211f49093e4ea905f08fe474c6da843100d2023400a824f1b5630b483e95671422474c6da905f08fe275483e95671b5610c4034808d002a093c61683410c6630a28d9d347074d05c682f817123f1369e6d38c28985b328c616424f91ee553c244940082e3093c8e9905f13aa4d747d080991e3a36ac0b8924884db18cc6c84171a0be479c9ae83d523a636d423f89d51f42026446788e911ee10c4b0d91b302e209b403484a105ee0be417d92411472450423681a90121093e8e9905f13aa4d747d080991e3a36ac12783f52029093e8e98db520be11fc4ea935d1f42026446793c104da093c6d591e724121f1c1aa8d7b1bba12e46c15209a412562a6d5d1d31b6a487c82f847f13aa4d747d08099119e23bc78e8daaa4830f549044dab81220fec6d5833d068e431c70f4dab99024e1419d8daaa4630cf419d8c7281334d747d08db508621d8404c4fff9ffe48c290fd05f23f3563483e40999b6a10c48f3847f13aa0262218d40d2d224dfa04cd69126ba05c48d982df085e10c404c4ec39a7e0d1c60543fb846e23dc1fd9400990f321c1a38ec29bb747e46ed862d1ba147e631986271ba5479e25f958d0ea1474e3a287211dee417c83e958d29b2536c9b091b30db20b7c1fb9208a36700549f2519b82ce3a42760d58d1d820c8a87fc8cf0cb23f4a850c897111a233a2cfc59f0d4542363868cc4a0bf02441998c1b20a323dc82f4fd3ab8e16b27e1c8f529c53e96ab38fcc9f431ca441d8ef69be337c431c8cd09f0b0feca4e4ed982ce588275fc5230a16401a747c67d0446541a736ce6d21fe00f490f4e6d8076010c8a34dbf8e5220bc77b4dbb8ca221b26dac7a325a536c63a98755119d369e1a08dba9b3f1f841d2458f8b1e1242501c2050426553424843eb87d6280a6b8cd83068236d260bc44b182d3316a2e86f50eb24dfa651c33d068236fa640cc81185a0cec6234a358c5228d23f7c8b90fdd327e418960698ef33246ed86311ba128d666286371ba526e6ac68c9f137126ee75f8e288913568424488ce93734e2418f49b791e253fa405c7e10b5913c607584f09003200440586f493673bfcad341fd83fa39324b8d3a319c906a611881a9032925be103819492db3b646518fa12141259e1fa935c92bf257c8d385c92365257e2e585cd25cd256eac69388922f166c2f849059fa6474a47fd2c10b6e4b1a3ddd1c10b8a46f2197c7bb06620cbc63b47bb9cda0d1c62a46f78d461a7c363c64f0be106c60d8869e8cdf117c049465586464e44006c00d25e113e63ac84f8818b026c062459397060d2c52d458f840e0c8a2beceff01a1155e232946289d3360c708834718710b3e20e84e9059d13e651c82db015a0c8a278c4f326f51306417860c893b088c33786b688df155c3dd43c98eb23a5a17ad5670af6) (ReplayFast.packedGroup 6 0xc6c14793910c6a081c53d84071ecd0c6e47b87a500521bac20296b506363d9a146c28d0d561bcc14684652ada05d41d480230dca1284252943128c6532420288bb051e280c308893f0f2a18dc5f2479586962b9c30e8af08d570a3437984650d562a8ca318405069629f2379cacf068a2ac2338c1b7034a085c14686710942129437985f329a60fc43ca8953159e2f1cab6862517c9254e1a5855715591e561f880290dd61e94aa08f6708b20c6e103831a8de72ae4119846528c6101456d834b2a9e2d5a338c1a5036e19c455c8a890d57119420394628ce306941f894d3036e085c146867114f62ab411b8f6706962b3a338c969034914a61e1828e88e71e2c82d420b846657a20dbc1a5042e06dc10543fb8942129435486ab152a36ac5d2420b851a087c7d086ef0dba1bac37284a1094a082c5838b250d5603741fd94d315f211d413c94270ac63d8c4f689f708e65a8c4868a8302aa057ca908b0d11761842239c4a3094a068c0d08b0f1b8e2bf21fdc28d041606e4014801b019a199c1fd80bf16090fee56b94bb1f422c1c06e8b25043e1bbc36e86eb0dca0d2c58c95a5284e158c46b8e7100f60a741518a8321e60fec379420b851a3e8410595a508e614a419e8aec8a53199c294833d15c914a605e821f0ac60cf425184a515e611447b189ef1276516c7328add1b8e2ba2239c20b2b4a0a3405e81b90052006c0668fa12c3214a42398635152914a65508023093e006c250808b00fa4094268902688e7087c239845101ba586405e8667094612942b188d71ec639c44f7893b28b6399403e8a9d1b8e2a2a239d5a517c21cec3198bea84170a340dc8029003603343338fa10416534c1a286dd0dd61e1405e81b9094612945d68be916ae11cc228867117a6371c2948b6d17b6215c74782e9132919c623a80dd0d56087c0d181d1127224ec48689ef02b23984551953317b5082e0dc80290036033410544738ab22e72105d4bb0dba1bac3c280290946129482d82df1b8e089c0dc869e836f069410b81b9036e271491b84091f6906de01486eb036e3d9caa0820708ba0b7ca6e41b7a46e23b401486eb09461294105849108ba224416f81b72a465372105c7a508fe081c10584732722233c1e186f2851b0a3453688f92b4a19c460e8a468ce350c4338846714ed19c6014801b0372033452794310dba1bac437878508b214a647c823b00521bacb5382df2976416a146c28d14e223dc338802300521bac372801b149e033429495ab05be5374103849128021e544518f311a4d1e561c4905a8a530a3453886710d6a008c37284a3094a371c22c954f2a82081c9c8879512a614a434f4795aa82104c4e38a72851b19c452382231f42298c33388e10ac21adc4f7893b051a29cc4798a4f0f2a296450a843d2bb9285625284a31b8e29a40d1866714591e56333879493ab1dbcb0b428d949e0a3452c88e10cce19c452382231f42298c2b086b713de24ec3caca15162d0a3647086670ce2291c1118fa114c6158435b89f30f2a1aac52789d5067e292ca69828d14a9275625284a31b8e29a442a89d514ed28b672d8a158186297a4eacf351c1919c6ab6867114e525a611984652a79085e0d2821712d1271ead28a6d11ee531c706496992d23a7c53684ed148618ac2988a6492d325a453949c588ce57ca4b4ce9f14da19c630e8a671b6a383210bc1a50ce2085a49fcbdf154218945e146718ce2249e24f84a5029e17b2491c76f245519c62348923035a08cc01186e5124e0a3ca028670924f08cc01486eb127e500424588bd08b6249a49fc0292bee083c11986eb183a11945ee88bd268a249e16f831e924706b411984692bd219c637786dd103600a4375849f0036128c25280d10f16275408f8b9917422e7c58286710fe64cec18091628d5f14249944217834a00a400d80cf042d14c624f84a5102a17aa295c8b90921149e204943288e700a437588c310c20c6e16f937e842f149c23986dd0dd614c432f878711da008c372852b036e117429495412a9e254c50a41b7805a008c01486eb0dca56ac16f81b7051e53741038217042650041e1831a8a5700a43758861111e0b7c295954e8cbf128c2528df88a631b74375878a8a4f11cc24f84a3023e2b8c19e8b0488e73e8424f84a308e6149c36e86eb246e1e2a295c20729b9149e08f8b9d0f4a1b3c516447388e61ecc36e86eb0f0e149a294c8ed08ba4f54a384527893e128c08f9237174111ce3d986dd0dd6127c251886f0f0a047c1a28b04834b06943d28b84834b3e845b98a5d094612945b881a516ba371c5be84e5218a271424f84a10946454c2689146834b149c5c08a5d1f422dcc5b88559170a06942398b8f1246431424f84a30f8a047a239c1a50a4e2e0452e8fa116e62dc45c280290036128c42b8fc3157e033c10f80bf0d0611244f8915f127213944c68e930cbe2df20d2c527170229747d08b7316e2127c25084a3094a11cc5c781a5043e089455f8a8f20be1a4c5be8b7709ca12a497d84b71b562dea239ca5d16e200a424f801b09461a543438691157e033c5be8b77017e13942549146834b199c2398fa116e6156406e86ab0942128c2528857034a2afc05f81a1089256044f882bf127224fc4c689e1121a249c7b5815502062df4749831f0cca23043088b7b02be2d3413e807f15c1))) (q (ReplayFast.packedGroup 6 0xed433384a3094a039c5088bc3177e088c6e3868b16c62f3442b8f6511ae112460f898d024a28a4a3987f111052846073817b0c362842518d3050bf24bea406c49f094212944064a11893e128425184a5179e371c3458b6917362f84224864b1396142c406d2e10bf24b6a073c3b502f6039c5ef8bc3138e1054324880d139629b405f8b9a901b127c252844f17c220344f9c5f10292271e3118aa081cf039c1da817b138e186c5d289e394ce3e8419a8b389397128425291390bf244fa4e3c61b128f192437786dd0dd61b945e584150faf18d454c45fb889e2fac55488150292103c1d345338d4e08044a389ff13c617ea073c1a30c7a06e41da817b0cce1a7c2998bdf17862e6c3eb81a50c922cfc20a8aa1043a039c4bfc55914d91f5e272864b0dde1b7437586e51421192e25084a3094a4ba42fc92ee8a67068c24f84a504461f5c4bf8533138e2e7a299c2230346155429986490c9610540738bca8a67155427282230346239435b89ed13c2272c4e485329397127c2528bcb138f20344fb464b834a192420a8b468a67192c32388b50bf214ca4bfc6ef005a008c36e80290dd61b9400d8a99152213942aa80e7150e069447286b72ad627b445a89c913c214cc2fc864681cf139423b8f6d0f3a039c4e5864313c617f432347d78446068c353849f094a187c5e58b97101a15542f881250fae06943248b3908123db40738c9f13a25a8c5a847d78aaa088c0d188e52102197e2258b0c876b05ec33384a1094612942f994df0c16376c6da881d117623044638155041a081410986650a9e271c50a83b5130a25fc4cf8a31154e2f545d789f315a608740d18f71168e069461a8beb0fae2e7c5ef84e50aaa197a4f9cddb0942129430582130946537c463854f175e0834460866517aa36d4553881d02aa28541da898513e608a45ef86931d9508a631582290fda1a5c5cf8beb0aaa57fa518c17b094212946da860b040a08345188a4b0c6e18a454b8a592b7a29ea52cc1b9121d292e0bd8a31094212946da860b040a08345508631176e56f44874a31a9be207425084a50be6376c6da88bb0c1608144e38155142a0ed44c2899d0426128c463854f041a230433286670dde1b743eb8a311496296440d86a10c722a5c54e8aa9152a3dac3f984e51d522a2a52cc6930c7229ea525cdb514aa292c3498ac094ab00b4011802900362a42525c631172528c6a6f88bb094212943058205103a17cc6ed8db5138e055450a83b512fe267c4c2820d094623043328213118e28c425084a30a9e00b4011802900362a445cc8b91043a068c5238f71165d1f5e34887d69463537c45d84a1094a182c102938b0aa220742f98ddb1b6a271c0aa8a15076a25fc4cf8985139e267410984a3118e153c10688c10cca199c5188a9d155228b454a4a318942128c2a784a50cca08745238a31149630d4527d4310c91292e5d88f6d17ad291e0d28c351a02112c5924a3196962cc459d8a2d89ca50ba50ac4a1094a36d46ed85f3151218e45ac49c787aa271a32fc9f3133a197a487c9870942129430582130946537c463854f041a230433285f30dde1b7437586e50c6e2b345a98bcf175208740d1847519120f84353890f12fe039c4cf8b3f034a3404508c44b284d261e6da8ddb154e18cc55047d79b6a376c3eb862f10c718b455347d79b6a376c3e8cbbb0c722a5a3e6c4a3094a52b40e78b631b8e2efa0e7c2210346073a31fc85511b2220a239ca31134e30d20bdc49f094205ec239837f0c7e4a4c268929a8c7f05ec23981ed0c7e1f341c587d7087a049443186eb0dca052436e86ef15322b1c508837f093e12944c391f5223e4a3401d87d105f2574a4c3c4a1130e1344890850b172d284610e8667093e128c31b8bc30d0a1a445cb8bbf179a068c42a88d3110a4bd43b3884309711f5e239863f02f607b4431838b06fe1284252860b040a537c45d8ddb0be6052424f87d709a249eca0087b88faf261c2508023093e4a1c8fb912109be1c0c28587d72115261e24f84a109464a2426892948f9b0dfc3e64863805a006c0a9837f1b6a2ecc3e6c7cd0942128c252862109a24a548fb929722424a6c38187d1299a261a3e6c49f09421294431928c88e705eca39863f0dba00a43758b0b0f9a069432482dd08ce11ca3e6c34114c9164630d8bb682f718fc1cc838d0702127c25287cd142217e450a91f5223e465493d803b266a05ec0c0892b13a6164436582a12c7528563e684d11423127c25084a3252a4a1c8fb9197224249f48ba87031a5250ec0bd47cd893e1284252928d09a24a5a31fc4a50c7e16d42e587cd07320e048ce47cd8c7e17242da849f094a36b41bf92aa8c7f127c252863f1b5a0dfc24f84a50f9a4a3231fc49f094a0e641c091950b724a3213bc0430e06141c13b863e940720c41e64361883a0d849b4944493ef05242f849ef835610ca4e3c48f0f712526381894892d3129424f8953829217b249fc4410c911b2601d86c8916323cc24647778e9a14243bb479586c60f341e588c12d391bce38182588d57230445c884e84f71c6c13d46719182229a32fca2b11621272324c1a51421184634b8819115917ee2fd8648851b05040f842178942128c3d1857b0a8d06de343865e834b069410b81b7051a19c218dc0cd20b50a361d480230dca0a34ad28dc3159a) (q (ReplayFast.packedGroup 6 0x55440e8db51bb6199c1148aa114f62a5c5538a9d152a0fec46e86970aaa139455488552c1a26144ff879d150e06941ed95e284531284252860b06ae199c1148637159a2edc34b8be10ae7081410686ef0dba1bac37295bd029e1194a3994270c921fc43b9857284531284a6f88c70946129430582130a9e083446086651bb6199c5ef8ad317aa2ebc11489ed13c23daca7c8b6e91a7376c4c386350c722f7a431cdb51bb60ed4312863914f61a4c54b462597761a4c56943b58c5e36d46ed886282f71bbc36e86eb093e1b9425184a502f62ecc3128bc3076a2b1c82f8bbf172e210410b8ba509ca18bc2549305153216e40a091b6908353c45e68b970dde1b74375849f0dca12945e38f8b0eda235c8e843b582f62ecc37786dd0dd61b94441817b1766039c1ab862d17960ed43e6ca67172e02fc254849f094a29dc89b914b073216e4873462582f6189c5d943b5887a1054324844f179a203c207839e82f705ec1da8625179632ac5e688d3087a199c24f84a3094a1a4c3428ac7172e2efc42a81a314ce087c05f89fd2b061d9c3f888430be20e2c25c462582f60ed45e6843d0cce14145e186930d0a2b1c5cb8bbf110a068c5d284e5285e27a44a1960f14cd141637786dd0dd6127c37284a5102a17c40a487d6876b10f4333849f0946129445088a30d2e1a4434585f1158e2f0c5df8b97024a088c0d1850521022394233864882f705ec32483b51796039c1ab86ef0dba1bac37285fb0c722a622fdc149080e0e720bdcb9702f62b1c1da8bcb0bf62f3430b844f044216c40738667094612943128bbf1b8e1a145b18bc310ae278c5d285552a122c32312c44f0442237c1ab8625186a0f5442192f5024a0e72312c1a3089e088424f84a3134a26844a08a1b0f9a0744acf8107108245ca30bc44f0442237c333863707ce2f0c61a8685134a26845cb8bbf1282267450d81a303a250bc288959e8bf70ed43488caa876b05ec56380e70cce0ed43248617179a1a445e18b9711ca17ec533461786ae113c24f84a5102a17c41cf812507aa1f34ab48c34876b0a34a188bc2851b120441f894682f71a4c56b8caa81cf05ec1da80e70c2e2b1c146869319562b5c146c625179a0a3434c956d0c92113458648d78282220e3178a988d3341545e5428d976618945e686ef0dba127c252828d1796206c3f992f70b6a4b9a146cbb30dde1b7437586e50c5e2a6420a8649172e2ecc34c828d20be2efc2728ba51f42085c5a14699893e128c2528698851b08c43128a230519189634b862517651a6697785b525b9189637586e50dba1bbca788bc30c562a640a094f1178618a45e5849f094a203c6d6461781ce05ec4e586170d321894560869717411896073817b1396185c34c88d70c4a2b34293861d15a518960bd80e71396185c34c88d7110621bc2d881430c4a51cc40a8b9e91af00b4011802900362e6c30f8a9091071a64560866704621a340a18b9b173251cc0f888d710aa1fc40d5888316be565451446999736184c5c946198c322edc30f8a968c33184c30c8aa08c2f05ec07389cb094612943258ab114aa16c430986190c2e1a645ef8be11542371c20a8ab916d12956558817b01ce272c3258a550c4a2b6c30f8abf177a2a3c5dd4abf82f6039c4e5864b14aa2ac43128adb0c3e2b745538beb028608c40f8820d0356065455f8b6e95bb05ec07389cb15ae295256dcbdf176e2b5e0a7881528e51896312861d15422edc5f08143046207c410681ab032a2da455fc4071573110c3244ab182f6039c4e58a550d2e30b42c84a55959a184c30e861f158a2b4c2938a7a9397272c52a94f1155b18545624a559396295430a8bbc94ab18843118aad14aa2e7c5608239081e05049b39490955b272c31186ef0dba127c2528aad15a62eec40d8aa7028236b2556c9cb0c46192c30a8a8f952e1054324844d16152a2630a8bb49507142c98b4a4b893e128c2528a110eda486c8ae85232609284625084a3094a28424e5c6931396188c53d4a11a65a17e499149cb8a4e18845694527893e129440a89f681cf039c3108526901b101ca19464b8c96272c285880c8a4f039c1da817b0a4e329a2fdc68b177e068c33380bf0ade4f1c092881928e5149e2938bcd0d224152293ca670a4e10c45cb452788a22c32218c0bf093e128489c84d1226d039e1da817b0946039c2188bcb0bf62ecc3488685172e2f345df8527110a2e94272913b017e299a442cfa1042e2ce45338339178d149e22785268bf717ec32f85268bf7127c2528a1114964b8494091a70b6e0e1c973443181ce05ec21885fb110a19242258a7d8c2a2c2a53bc49f094a3f948a585b722a129c60079122910b50cc2048bbb080e186455345fb8862039c0bd86910bf606943249433047610245a3954f17ca0ce453945fb8c4617ea218c0e702f6192c4e5880d0a1610c45cf88150d0a1a4424f84a50be2049444285278a4e1922442cb9903462e8442a8667044223644428301160910c64068a4b0862192a525c4a514e1039e1da817b094a039c52e8a4b0c96272c406850b172629c650885b50b924a0c8d7838725ed292e0dc84a3094a29c45dd8bb70fda2a5c20a86490882292c5b04a718372128c25286130c322f7c55084150c9211045258b6894bb30b45d94a4b9b8e1a6a508c49f094a16e42e592e081cf) (ReplayFast.packedGroup 6 0x8e01180db1736043c01180db01c22f0c36e86eb036d043e01180db01c22f0c24f84a5173605ec44e89f281c3008c06d8011093e128425184a529be182c6ed8db5142a22ec46088c7041a08141098bdf15420f84332854f179e2ea45cd80e109ca2f8434b8acd121e0d5c40c84250be22da41ca838f2566123c49f40e190de008c06d84a129be128c252860b118208343328db51542376c5ef8667173615cc34f40db8d261a4406d80e1021e36d44068ac7179a2e5c324844f0862299a087c0e101b61a14348869300221bbc36e86eb093e1b9425184a5021e17c41c794330c9206941148ddb11e2213c54c8ac7172e2efc4428831089e2e945a884e507b24aca114c69101b60044252849f021e17c41c780e12866069432486930dba1bac25084a301ee17cc07287b90f1612e20d2cbcd1552376c31c8bea821f1a4400887f1102a0e141c8810f17d618e4554410f81c250cc32480db0d0a1a4c333849f0942128c25288d901ee17cca6f860b0f722304106843701ca12e43b381a508e6218a07bc6ef0dba1bac3728a99158e185c5e540e18022127c2528397072a17c206dc0110452036c24f84a5072e27da06dc2290d0a1a4406d864b0a4e18845cf40db939608a411c80db1742113c32488f9080e123a06dc9cb045208e436e86eb02f61e0c10b80f72a9e0384324844f1761008e06d80230452043c1da85f91726192c3108bbb082a19242258b0a8bf3043c01185338dba1bac5c996ab02f50ed608780230dba1bac56294f1172606de3c5817a821f1854011c011036e36d45d9862d1796008c56387cd1b6a10f432f810e8047008c24f801b0942128c82f8841177e2e5c10b84a9174a139497d84d9216a0ae404641b78dde1b7437586e5036e376c4418bb2836f1f4431683b51795036e6168bb6802306dc00880db0bee32ac3118c2d1542073e2938bb6836f186c00841a590fe215c42a8b64821f105432440e7869a0ce40d28649150e13b45a340db802208a407381b70c2a036c3488b9281b70d5c3108667093a1a4c3428ac1173e2e645d094b902622d3c2a88a5f02be11d442a81a3043e043c5c88fa1042e2cbc5ce879701b62354299410f843e20a40af847510aa068c30a86a901ba12dc81e8919121a269451789dd13a224e42ff90670a72043c3ed8b2f116606942278c350c7e073ca0181d10072592a24ec615172506de2fc8011036e12722fcc011036e03dc3488f8b02f7127c25085fd02f6191c28886430bf24512323c49f0942128c2528a3082f7148c284817a8bfb128450885fd0a16189626891588bfb127c25084a5262e17e497f40f7845208e4375849f0942128c10b88f52716298c30a84b714ca1a443428a6909ca05ec97d852301ee284224ec61514c906de00882290bee127c25081b70bfa127432386210c2a1894098879d1f42085c3d886a71f1617e435b869324362ef4525876d0a164bfa3d8d4f10d222ab23cecba30d262b0a353c5811f421a9c34986b7959e0ce455a46a79f1617dc24f84a5177a2ee4525876d1505191e321817b13961bac24f84a10bf245142b5850922aa456445180f6893b0044375849f094202fc0bd849d0d2215ac32185f9228a14248aa80f722b1190e24f84a1094a455c268914a893b00440db849c8bfb1a1424ec61517463e8410b8b3706722ee20dbc0110cce128c252849d1b8e1a140db905f155a02fc10f80dd0d5212842528615096e2d845de91571e9206844f885fd2a2d12762ac8011045208e4070849509ca05ec0608a7d0a5a127c25084a30b62188425b862525f64c84afd85230f8a284224acac90d262a22070c559093e128405f817b09ca12dc070914522aa14243e29158845312842518495042e0fec34986850452188c53d8a9d152a290c25b84e5017e454a24ac3fb0d221a147c582290c462a8c5548a9d0eda28442728a951f422a1c19c8a4287f7188c30a8a96845300b401180290036188c548417b8942128c25291530bf24572070c0e117a500460bd801101cb36d401680230052006c5488ddb0c722e7a070c339069a069459d4011894205eca6f88c70946129430582130a9e08344608665142a11d41028155117636d46ed85f301ce199c11480e1271615441da80e5152e2a7454a8a430d22087c00840e582f61284252860b040a03841da94df11764e2c2a880e70452285423a81551b6a376c2f98667043a03941fd80110d2218e45dd43fb89421294305820d0946537c46086651bb618e45ea4011893e128c2728e6d0021039625094df118e128c252860b0426153c6ed8639175d00460d186a7092a00444f289e9139a269c48c955501ba294c53987b1148d0386073817b045206e425094df118e128c252860b0426153c10688c10cca285423a81551b6a376c3338495093e1a6c2d883fb043a03845ef8bd5175e15542728e6d002227944f089cd13da555435b8b4711ca0692070c155093e128c31b8bcf17521394736897f03461a9c10e8475092a00444f4891901ba29b2008c1a3048a28ac32388b5021e58d432189db01c2039400843fb848a125424f84a315422a9c54e8a9507f6237411181a30aaa139424e8e6d13da2784486864701c2039408789df2c6908a66da8ddb10c608a43178aa10ee718a455342298942537c46384a3094a182c109854f041a23043328a1508ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x402c90c4251848e092c07a8185a1f20b9c8f540f585c60be4888408990be22a2011caf504a22a140118ad901122d14202863709262cf2044c02315b209a45938089049a009c124801911e6104c52880f51d2a2acc06680bd221244a41d5911c81eb008c56c8a5104921cec5a08269164e093436f80270dda006407a84672ada2d243c28ab3019a1dbc05e910d0756449207ac24700462b6439d8b4108261b7c01386ed04960064233956d16921e140668922804709445428269164e05640448023093a2ca4520824907ba0b0c16280f508ce55b45a48ab306b20d6c28282a5024a14ac0c2435b84d22c9c1288a8507ba0d64ab68ab308ce2d240ac849d165209241cc88151666049c3409181053206121acd56d156609445428023048e483c1cc881522ee049c59942c588120b0a07ac24d048e0924125920124f2497c07a92448587094424f8a8484d30fc4126824904a70f341e588bb2cf10946126824904a23e14593425189da101c1298ab3093a2ca479a8b4910ae2d1411b8f671682236c0448023048e1b7c376824915ea1e143b78881145226347b2825123c60eac906425181122d1411b84071ece2d0446d8023093a2ca479a8b4910ae2bd43b78881145226341288253849a091c0a084650739094657a849d16522acc171953e81eb0b14161835b06b2094c12882688047008c044c49d16522bd42238445169211a4559402380462acc3f8824d048e55b42328b45074a053c59987f308d22d22011c7f1049a091c0118b4909422a14233839f074a0f5420283f1024a2c9c0ac8ad9150a1274594802100322944044807b1e3603d2250c0231e6a2d22011c1b9093a2ca41268021004e092400c84a1094a2a1410e8527024a10245018b2715ea14ac0118941145e128c5a0873b15b22944066808907ba02f403d90208a57199c33e8e9f1679149e3f884090a0b093412383a2894b13b425044a391aa2752250c7f1049a091c5a287f31666127c5428149080e0e8a24fc6391689061610e818500451276126824b08b210cc101852b0869125611a869303e5123e39182b328f111ce21b84330ec2326a218c4050aad0ed62bc856d18710d5e025808c84370ed41ab84db04350fee008886510d257621dac3572166135485b435789b2138426f92fc851b17242db931484ef17142e185b3263108ae111867b0ade02fc7384229a0de4934269924a842f23cc246837d049d073e46188a8836f20c41e841ad918222a20d2cfdf292a4c2c288915082e33abc97992e50a0e4be20a9c0bf2291039e475912e805b116c4f7402991ee517a011c4492955006e2198435040622e4247401189421294008801b29be182c45d82050d82234a00dc01b005a149c0148011003600b4af88bb70c2a008a016c023003606dc00889688053186c011c01b0022127c252802312a62eca011c023158e006c00886ef0dba128c25285b10c4e2f0c74f82390d821924a5088d1117223ac1108bcb0cba2f3440d8bbf089e1a043f991e125e9008e00d8011093e12940d680230052067c0168bbf17662f0c33480e701ef473c8de85b92629039e0a0801a81cb08c40a08170805b0504008819f035a127c252802d0c26473c5e7858b2376171c98a402d804600440cf85908053006c01181b70d31008e008849f094a050c2f6401b80221bbc36e86eb0dca008c0148a991786006c0cf8927179618c45d9401b8022008c0148bc31d3e192437586e50dba1bbc54c849f09461294563801b0b6217ac2f68531179620641cd839307320e1c1f38bcd089e4ac49599279256e480413b92b4803700a456386eb0dca1b743778a99002200b424f801b094a2ecc0a98127239e46f406dc5b3237500a600880290a620fea014c6230c422a9a011c01101b603942988028802303dc011861b01ce004407b89c70045039e07b80230c36004407b8cab185a073a014c61d0c3e2a9a008c0110052039c10b40298052006c0d2421781ee127401140e781ee008c30a80e711ea085c00880b90052006c06781b903de079c349905f29fe553c24a879d14ca154432484e501ba12dc11586470a6a137c61040e781ce3b820dbc62127f1039e00880290036039c0d2c693019d039e07b80230c2a03dc0118623107e2ee40738a6481ef06dc0dc886311a5008e0db80f7002207bc011864917860a3465540f7802207bc52780238dde1b7437586e500462a6407b81b715ae06920dbd529002106963178bb281ef1bac37286dd0dde008c54c8bcb0c6218dc5d98bc30d221a4c07b8bcc8047004405c8667004606940a485270d221a14a39869317962f345df87f1158e237c0d188550442113cac141a58d320044014952903d63f6cb2640e191fe17242da92d68047329c5e5852714b9004600880230d6a0384655417b846207c4087c20d03290386011861b0046004428280e081cb1bbc36e86eb0dca1f5a008c0230c6a1284a6f88c70946129430582130a9e376c6da8011040a2304106866501c2008c35a8aa7153a2a5446e95bd14f603941118a59034615541ab866b086e216454540e1804603840bd810f1b6a06943158772834b1fb454b417b8c2618745dd410f976618a45e540e180461ad46ed861b14b9036e35a86ef0dba1bac3728619176618ac54c40118046004424f84a5072e0e54a398dad0fda2a5c6da85331765) (q (ReplayFast.packedGroup 6 0xcac19a802708ee2bfa010c31b0046057c19c832b066a2c540108afe82bf009c0af84650581057e4378a4d2022057a010c021048e092400c9619080a5aba378c2392acd19de417884e821f08c4a7b8143021d151633b854485830b0452646efa64a11c2376c9f91d4e2a92375c0711d791676403859d0bd51b9e476881908ce22a2372c61703e51b7e05a876305b91b76118948903e11ade077802e8d530fd4a7646a7846205040c945458346524c6158c34866f1d5c38787211382004c00a84cb099a13ec2a2861f0c7e4e94467873d11ce4db2004c2f901f200dc19b935880030004004812c81ab013405380d48d33176c2d5423f847e3de233dc6850d82081449b46738e460924383884927325664335c76109e106a639294fa802300440d446698022331232fc01110011976008958e85df0044177464b8022587a324c0111e6d191e00888028c870044b3146418022589231fc0112c8d187e00896428c330044a4246178022557a309c011122517fe008936a8bfb0044ac345fb8022564a2fcc0112a4d17ce00895ee8b8b0044aec45b9802239ba1d9c011076516de0088efc8b67004460845a3802222da2c9c0111da916460089534826f004409b458b80224fa22bcc01128b915ce0088f868adb0044aba4565802251ea2b1c01129811556008949e8a7300449ff453580224f82299c011147914c6008941e84c70044131452b80224d92293c01126c51416008878c805f004401744f180221bd2271cf931d11129625282e32a7112968f882e722011216242935489474e2413791612b85127e43b8778893b0be417d914e890b0be417d917088ef119c5914475842605040ca428d8b8a0a32238c673145910562a88f1e87631b8c2d1435b8d6259521acc85f1149070602181c0805b20cc016430f80861bca136c8f304d909d613a969e858b1e94b2442c391ee4f62152c6ad1e3905a60b48dee84cf02a4ad042518f4e13c2117c0110616008ca5e416f88ea4fea0aac45f1a3900b637194ee805720aca89402780460554013802d06560ca42348a5a804f00ac013816f155d00ae126824b005a5294013802b06b62af2015c027148a0934125802d294a2aec0158023049250ccb2d8f35080a518455b8a79045e2aaa013c267049a092c01694a5004e00641288a4d093e0b12133c02b2862008c19a824d049600b4a528b5b004e0064066835915fd0946a18802a845f099c03d822f083a41aa117c0230492092c133807b20d105be6828250805700ac0aa82e505c60ec20aaca4d005a008c19a8f23246e2bfa015c02d004600ac91b8f22805700ac7938022805700ac588802b054a1a94126824b005a5294011847704922bfc557835b045e23940d0923f24b20c3c0aa8201134a12141ea83ab02de2bda152c02b049a092c01694a515f500ae015824d049600b4a5280230656295a015c02d004e006406682c306b22af45658f3500560a921acc44504a10b0e19480228583008c194832b14b500b601182c3005a0b041ac824b202211c4937402d882a0b0c016802306522d6a238c24b048e0b0c1ac802305820bec8f54415882a093412584330356341220ac35904a20b0a1acc415058600b4126824b089a11441ac89ef157910561618023005a0ca45c542c38586008c19a8a4c87f323d43db43b18046091c124824b23d60c348ef434991ea4f7a161caff005b0ec4123824d073e0e740159657029e0b0ca19954106921b7c01386ed049600643c280cd07f234c422882a500590fe658e8a7f0c6e2c421d8c40506350d2618d8a75080a55045f3833900450c6e7918022805b09341258451088e2d9c0168aca858b0334128402baada00aa161c24d048e101c79a85fb1ff100ae1268247081210541ce839f102a00aa152ca790c6e2b420b7c24d049205bc37886df0dda1b9ca4e8a03153d08b60b3952c82bf091c013824b00320c6a011c023054a057c24e84a30ac61284537415f8692008c0af82490496586ca06831d149222f453782072932296c1a18a4c82bf057c1a480230492092cb0d940d063a22f4103822d15be124412386df004e1bb41258019183a119c0668ad50f0a416a116c023054a057c11682c50496092418e82132c36230c46588bd281a0b0c23f82470dbe0af483e94e70c3654b45bc42c588161034546422dac36092c124831d040e56ea0afc02306920a941fc834d02bd0556126824902aa0ec457b83f30795057e20d84810946128457782c501ba08b416182470492092cb0d831d118e1e3c461820f04261eb45aa815f07aa0f6c15e8be320fa54b430d8bc482bf239423889a912c6269433389cf0a7214dc25a84e30c1e198c5e28bd11052057c32043f980460d3412682490496586ca06831d11860fe45b544a385860924125940d17550a96152802306922bac2508bd90492092cb0d831d14d622f4103834d29322dfa250c249049650321a4c0230492092ca0680230496092418e820705263ec4af5834914de0d1c5c143498692164a24ec2a500460b0c250849d14d512861528023058615e42b28ba6893f296c52b8441148912762b08a6086b70d6c557844115f50d6e21f844b15750d6657f8b8b088e2d6a162cb15170610fc5b542c381e21ebc7a342a58046586c124958d0496503418e8207117a57e2011caf500462cac1a08a5084d3) (ReplayFast.packedGroup 6 0x298e0c781890431298690882e523d92956639832918a10b5e06682d718fd14bea6892e4850b0be417d82e305ee0334142926f1fd245047078c9b0dc21b643b0887f0e860aec29790ae850b033452a828528620be417b80f50dbe1d1c1b780ad22120a5416b87c50f7a296489e937b0abd295617182f7019a306c44382bb0562296407a90791ad229549334a598f7a1d1c3ac84f90162090216bc40518b90a1606995511e09033614280cd05ae293415e8a5906de3efc52fd05929a2297626f921094b30dbc17d82f9228242bc1b7852fa9a21f3a1b7c723004e1d1c3ac8705003a02c416d84f106de219421b42d7850a293c52c88870a5e293414282d71f7d296629782852c16518c7f387472b4e3efa297c2850a5e293e0228ff48a5f033414282fb05f214bc4438a4d22820b5e3a3875901620b6c39d82d68a5f582ca318fe70e8e569c8a04457a27644e4297913c850b115c06691eb05ce43e417492191ad248445268285057a296482c428588ae03348f582e721f20ba490c8a4f2c16518c1424a4f9ad2484444387bd0f8a485c5278a5b899e484a22bc0cd05c603d417d926f1ad2499c5268457057a41e452cc72314aa55042468a5791e6562252ac8870f8a1374326445785f60334171926f01ea011452a960b28c6115a52acd6924ce221c3de87c50c9a293c2679268948f1c14b35873c819b2934523873b148e0bf417282f7019a43d417f91f302b61f148f88d6923da133c8f78a4f14a713748294a4f808a41f4b1180d08f431e840684a4785fa0b9417b80cd21ea31fca3180d2819b009c06696510eb20b6c5238a4f14a221843c085fd10b12946382878a949f291c066875905b61d1c058815b004e1c143c588e902ba22dc38f8562948f0334239c7591da50b5e0ad8241804e1cc438287c3116e13c2066ca4d048202a47ed8a51048202a416c8c9b0dc20bfc17b8f8f148e009c15e9065149e03340e5817d22f6546402681d708e6272c16b88fe819b294c0668527035651d44e5859094a7004c02693fd0521293e12080a905b2326c37082ff05ee3e3c1018205040e11cc452917b02fa072c11880930026293a528c24101520b6464d86e128c6122c04995a70406004c15e8473149f0d8c1484a4d9836550462e4a47948e0bdc17282ff05fa47a4906946921ed292e30b8218949304540174a47a4020b8c17d82f924be4ae4a349128948b00841b680cc94875864aa08f671fce284a1b6c52727790b5e1b682d7005d290667f9614947b30dc61983db188d28deae09102946b223c4674a31aaba3922517c8bb118e1f2a516c74d1fd928a66798cf52d490f460db83d10e3e1cf2062c03b0189288e41794ea8c8f191c4064a1b816602bc4694a158c7e198a170c7432baa233c23d82e0942311ec1fd88288abf323c2af85751b95280e303956e93b701340c3818b0f42276c06781d7116527fe35f86bd040a3aca4fcc2610f1527de103952a93e711f40b2821893e304d40a2822e93db052440a964d13d32a6c1d344ef89de219ca91854e93c70fd4aa449df8e1e19a24eec7090e85276e01087a1009a164406749d58c02194432988290d5a15024e8c239139f059c0ca49cb80de01ac10c49c7841e50449a787a70a991e6e2ed879a9353075c10c49a79c023ce420093b08ae71c8c24787c30ae613c441a8828934311e41e183c1091226360588218930f105c0cb49858e0a14cc9c9466b88f2093c46a87e70cd525fe4bf818302fe45da4bfd057030240d24b4c81b0dd61f743ef87c10f9220a2375cecd10351ab635686ea8e4b1ab439246738d5a19ca0d4c6ad03510cde356833692a71ab46d849478d5a43fa4a1c6ad1fa524fe35690a089131ab424440118d5a004249bc6ad189d249e35696b092471ab468f49198d5a5712489c6ad29cd243e3568f9c8f431ab43d0490d8d5a571a481c6ad2b3123fe356934291cb1ab4a7048d78d5a4d6a46ac6ad2bd9234e35693aa919f1ab4784415d8d5a05723f3c6ad0fcd232e35695ae8b171ab42c5411b8d5a046a2b6c6ad0ad922de356955291671ab4a2548a58d5a4eea442c6ad197d220e356947691031ab4794487f8d5a5072298c6ad0a61218e356939890b31ab49d248558d5a4f8a420c6ad27590446356811090531ab446742198d5a086240ec2311dbe0652406c5fd109d201e35686eb09951ac621483631a451ab635884db0d62134435646b3829233b2356c6ad0d6641f46b08ffc9007113c4b146b18d622c043564751a79e4f12358c6b30d621ab43a88fef09aa35847f948018dc61b6c3a047f58c363ba23ebc71b12991ab6356909b1ac21f5c790473f8db61cfa356c6ad0d661364270909b0afe3ff23f8d3d109e1042e158810a8fdb03e461847db98022ffc30e8c0486bf0eac1af47d789b2135479247d18e0244623e6c7d305811ee69d480410fe91ec63108ee689cf0114273808c8f5b0074046479d8dd21b6c3c347978e1e1e1a3c7c17f03951e3600984e68f0712bc256801327951de646388bd0f561e9c3b9c6f3109d1dbe2bc865c8e4b0114ab946f582925932379c813100a13c2315cc77146a374c3158ccc8dab079404944778fa61be443c874f0ffa285c4b28973059d0c6e15b943885831bfc2e7851f10ee240c51b415f86e60e0436a4021804e00840af8a7508ce0b020afc0210046))) (q (ReplayFast.packedGroup 6 0xb9c89e4a57819a154c15687bd0e62280c52c87c501ea2a6c17282fd203a445cb2f84dd2225280e12f8027281a4e4432e80ad14d9154e2a98887246e319c9f98a568aa70334156825f04c2009c4908a828453408489584d3225903d606682b7055a2a6c12f8d6901ea2a5c3de87c52a821cc455994691d9e034452a801d2c46132c1148a5f061a15ac2a98c5280e301c450140f59ad2033415b82ad1536097c1728a970f7a1f14aa08731156651a406980d1003a029cb1184cb01ea3d54194950119092ace12f802726a25034536865c952f0334156825f28d62a5c4434ab1a0ee498c26e9260955b254c3c54aab846207c2554d13705ce499a54ec2e925d92a5e21880d286532a5c54e8329087e3132553cc6f0c72072a532c40514c92426484812e94cb10c491b954114c92a963c5885b09e12a8e202848c94f7597c8a7448d89161234103954c8b1f506c00a83770812056c7e083230b1e0b7c1078a7a85af0b5c1bb840902b60c8c18f858f041e29ec27c4a95804e2a5409c865c954305fc84f4a9f953a0d1476d84471d612a76636844719052a664a9893f0f152a5e1a0832b1cc6111c73c4a95804e0c8c32e8207260d29965328a9506563a2c2288d56952b304c2288ca48ae7056c19180ed063e02b410380cd004e097c2d985b70ae605a45148a60952342bc17490788873499c17492e481eb10e443480f4951f41a491e817d22fd297652e8a54951b0c8c32e8213015a544416f4a8ba15e0c048114a89a7122f22543c04f285114ce2418533068a35ac22884451db63ac443087f0950b4424180924e95070c8c32e820f063e1cac27c8369084929f683c82e720450fc61f8826d2a82526a53dc8b9086d29e617f82fd21de05f48184a77804e083c10385fb03e11cae38896128a531cac2944a75860203e48574a73832e072a537c53306820cac73c84511aa515ce53685b68a6715cc2994a6194c20bfc17e913494db28e40c2c1af030929ae17492670a1249aa534ca6906863c0a534cbf9068a3432514ca29068a31aa533cc6b07ce0f841958e58878f09941d687e7078e254c2784a5594aa0d041958e6894cb0d141968c0d08a23182530d12906024ae252ecff70602400a3f8c80f11ce229a134c3e1195a111467d418585a603d601382610fe1033607a8185019a09a40548a6105fe29747ed905894bb03d40c280cd04d2298417f8a6714b929860c280cd04d202a407a8fdd01ea0614066826914ce3e9a449c70729451a5600f86188c9b575416f40cd830a033444993511d9219343e2869494b7248418f4893819a009c44987c505ee536c2c048cb840e07d234ac7890b0e160406880d3046a1a54a6d80f1009a3b0446583c891270614066864d14b61e944494a5b8c9a0614066935311273bfc7ed464d830a35a407a80c68b83079c0ee82188a5f14bc19d833d0a6509a607a8a6504d115ce2268c16848302a412095188a67303c2288c828a5f34cc225844d1a71061607a8fbf030a1d64382968b0a5e0bf407a8fbf019a11fc01391010ae643ec580901b0a66135c87e95a9066e152a2b9c0f50a5e0bf4880857309ba406a2b9c0f50a5e0bf48808fbf030a033423f80270c9a1e942b985c08c9b009c17b85c1ab1a41f426790fc8a6703d45348fbe8a5f03d47df81850eb21c14b4580f5019a14ccac692170b8214bc82c45c1a0fa2c0490984cf242114ce07a81851f7e033423f8027062e0bdc2b990590f8a14be07a84e1242d0bde3828759112503d617d82f705c603d493782f9228214bc52784df215d090605488a503c201bc2c540f5819a009c07a87590c9a1e9412083c90e0a1f0c2999391041e296a299c7c30e0a0f243d28759004e1c8c27888b70356034a27ec70d2215115e6b88c228483033432687a501ea1d6417c82f7004e14ccad593912b1a4424168820f040e0a54aa787050f861f1412088b709e21c7c39093dd09fa115c61283411b6d14ce066864d0f4a03d43ac82f905ee11fc01387050f861c8c2788903121a450c89f878b10de14cc42c88a9106a123c8118037054634842de85c1226e179487245738f861c143ac872309e21f9c3e2848f056615cc3a182df297250d2449c78508fe0c5c391889294bf4bac85484d325bd294e3c288938e7a19562fe85308c9b11cc07a436f9a361fec476858e85c3224c48142d7891657cc103865481eb0b8c17b80cd29b603d46b4926705ae50349e092690f8a133c32642d785ee0b8c07a8d6924ce0334a6d85810c9a1374267907920fa49a2142c28512423bfa142c05101a10336066828505ae0dbc23c88f714be3efc5298e0f193602a436c876110fe10141704a5f85ae0dbcaa7820311ee009c38287bd14a61d6416d8a5b916e13c438f815d0f15294e16b836f2aa20a14069818486df294c17f836f050a03347df82e523e6326c37086d91c1e3e3c3b0887f0e860aec83284df29a24892529c285019a0dbc7df921905d247ac64d86e10db2383c7c0876110fe1d0c15d8a5e86df0b5c14280cd0f8a0dbca348d690c9a298452d82e514a60aec04c84cf23dd296e142836f1ad251a453082d70f8a193452d84dd20b1296e142836f28d235a453082d70f8a193406682bb0132296a1b7c2d7050a06141b78a59183529a63828d770309299e0288ff494cb0b9417f91f2830b061417282fd21e9) (q (ReplayFast.packedGroup 6 0x2b0e561926505c64832561c2fb1de52b0604980a908b60b6255fc04513861c92533c1cb14ce31ba55ec09301523fc255dcab50c6631ba52cca5905c60be48894ab9885a0b6a55bc90d28dd2ad6739834124452ace7ac8ab2865b41d41a2832d17e52ace634832b1cbd2aa6173903895471ab42664a9f8026270c4e54a9d85f23fea54bc15b11f620a2482d44f05d2577a448cc7105f648a23f8c8910fe105e6482833d02f12a5610389f126f92a463bf88e90f02223c545c4d710512a166d3833b067a31f2541c0a7150623b4447847f063e4dfc0358a5e95074fcc00695ca94fb01ac147433f94ba0cfc8234a6594ca0cf419f8c0294f7007434a4a79ab1a03c44d04a75867a0cfc81b4a73871605fc1b749a1890e2682537c0d308ca029a536c46d0852508222bd23108ad22be26688ae94d7239c46a4a6597de0d146654a618f4a0c2c011847f11de17f44144a5f91060a3a52ecc29068a37621e1c3c3105108f611e84190782086252ccfa923d9040687e82e723dd03f607e810120360b8c80e4a578816064241bc7550d632194278469580261a52115cd2b106e13c20ffc1ff04551236358848c949b029c1ca8389032d0f2633783c88e1f1c3c6d745a18616008c23f82d1085a00bc41481230b36168441e4a0383060604826489ba8ae060480c4839809e3fd241ac581043516fe2df85d522d51b7653486dd12d916f687390f10b7a43aa3f8c89b10511fae3ef83012bbd1f7ea2b90208fb733dc8e44795a1ce43bc28490e88ebf10ac0ed846c8dbb18dc07f458f89e216dc48681228aa7154ca27817f05ce40822bec5cb0b9a171c98e4553a1c60b9c8c4452f8e2235da07ac15b01e9135e41c883509e112ee692834502f305e43ed44b78b0a4d2473a449d9b7a3552246c2df09171ba41b9443987320dba21bc58526923242211c75f10510fc63148c968687067c31a80ff993a0d0c07f43af893a48120b9c30b004611fc169842b09e20864695817286df45e486e830122f50b5e16b93cd2be10ca67f3808b1472011c9a342ff92da18e453442fd907a20a2172c4f9063d0b763ac84f085af536c134d3490b0a129207fc34518f9033621580b11471029e06680a701fe09a4385941b282a00547278c5f05ba0b643b095d508f621fc526426981fe0334053943908fe1c2c54d941b282a004c72782690f4a0614ac68e9905ae154c54f8a8a85af0334053870b282a03fc23f8e4f04d21e940c2941b0026563474c8a9b28720bfc17e914f097640c20c2d41b00a61c2c01394a3295e1c8c0c2867311de20c446a87f1074228443b0863f0fd621b2134c0ff014e033438594151c9e1d0439187fb0b1e12320b8c04f0af903fe06680a72872523406b8bc1002a03fc3a381710f8a29b405380cd02e21f1406b80ff002a1d1c5e0948d28720b9417e901d2226137488b417181fe029c19940ff819a029c06b8013178250e423f81710f8a0b5c07f82692b1a3a6452f8329214a133c851432989ae137496d42698e22061413442d78e220b5c1f894ae81ff0bf405380cd02e211fc68d80d700a6004c5e0948d2872009c07f82692b1a0c7c9c884f91d321d6410789f70f2a4f4411485c5147d09a63e18d1b01ae014c3888027294652bc3918831078e2354298895314220e8431f87df10d903fe05380cd0e2205c468d948d06ee03fc0c2d4a307ee52ba0b8c0a7019a1c443a0872306de4fca07fc31f272213e41078a77084a14ba07acd77063d029e07f80cd056e122caa082ad01ea1cc439d815b014e31bc0b88a9b151606140e58e4f0dbe2974a79964e830b393c36f8a6107ce0f8403e8c63058e1e5463c82d9003a02b4266854f140612dc63a417181fe033415b80f5014e2984727848b0e62550454d8261004e05c41948a6f1a6e06ac2788761086e0e0c36e8a79039505c624580f5019a0adcaa080a701fe2a6c17e82ff206205c43e48a61004e184c453839b14f229ca0b8c2fd05fe03348b384dd14f503fe07a80a71c9e0afc06682b714c2122c39d815b0e6255041568a9b04be009c9c8865d152a036410380ad01da05a40c285b318d60d040b88a8b150a29d403e80ff1e8a3d0465b8cfd195a33ec1d583af0342108a0b8c34105fe0bf46b18269206201f467e40a789161cc406682b72a8203d454d825f14b22a74a688a57201e2a44541843909a629f406980d114aa007405380a5015605c42668a6b03ce07ac9bb91b102fa072a52cc0cd01ea2a6c17282ff29a2295c52c48ab8c2622aa52bc0cd04be3fd2514c5272a9115ce2288d108a674b1426e92d4891703d406682b704c22a5c7278533110e1b7ca188c670916299445e88f3040e1cf4390854f269216147d64533819a0adc07a8a9714c2393c1568a9b04be009c5518a290ae614cc46388bd14ad2a7e2698a028a6703d406682ad152e009c12f8a9b056e393c5308aa3145214cc545958d0646322c26c8a0294531b8438e8733151a0c8c5148191840e084c4f881908a67033415b80f5152e298424182ad15462a6c12f8261004e15cc3f88533152a15e469b8a9e8fe3009c13187f0953b0334156825f28d52a0e7d782e91fd129f654e926894b3420c26f927294af1ea43b94a03a5da0c0489c4553a5ca0c0489b40f5819a0ab454d80f50aa61ef43e287311406296452b965f14db29f45548ecf09ba) (ReplayFast.packedGroup 6 0x11e4053804513862b0456182c3046e1194ad380ab014a4ddcb2c84368587221c271832d07c22acc54984ba82e705c44438173082613b419682e905fa0ba40b8888702e613b4196841305850ba60b8888702e613b419687390826082c39980a705d20af45728d5f06fe0074127829085d3221c4798021014e0e5cb20910f0156213c35588c70eca17f20b9c171110e10140b8888702e60ba41bac2bd046e11e49f3944115e50ba60b98aed014d05ce0b98171065a0bf40b8832d02e60b0e05381cb872a0c020b9c171110e10140b884e302e2221c23c80a702e60cb411b819727ce51041ca8abc82e7029c0b982ad15ca357c054889103062b0a0b9c171110e029c15e8173009e2b020b9c171110e029c15e839506fa241412983e1156505c60b882bb1536072c0b988f505664e440748fdb1bba1cc410982072672503405392030e761cdc36082c313e202ea161c15b14f62a6c23f8021014e022c023836f030232dc421848512062284278881b05a612542364173839605c4159958d153605cc17442718baa1ee20b9ca4f281905c60b9840b02e60adc39d8737039605c41588271271a23d4053939127b215ec1098207240656a4ad2838b071a0dd499f848506de2a74a5b8495153a52dc2d880a70d823d742eb8aeb09b211b4305841b1962037c890417382e2072c05382c302e62ad4114c2ad072a27dc9c841738586072c0b888f527b215ecad495a508fe1cec0ad87370e62029c11482bd271a416c13e827f062a2a7425894b71382123400a8017041a0814ad08173092a3d7423642298396029c156939104262b3c0b881cb11ea4f642bd82ad281a4e24b2f80a7072a0b0cad495a50e760c0465b822918d6210c1a08397034a3422161c17104e323d4069875f014d05c60e58171058609c4158958d0d9d09c60b881cb26720ab437b8ddd271a3d9c10394dd040a080c01496190e761cdc3988183196e241c0108ced1086137c2cc8485075e13c4a4796750ec2285451b86e704e11bde0b886258052034a174c57f190a39d20b8c171014e1cdc0e582e905b20e549c694f3014e0e5426f84b3075d0ba60b881cb0e76029c31282b7271a29cc174462582e2072c39d80a705d20c041ca82fd8dee4e32174ccb70c66342c1a08c0082e3072c39d815b014e3bfc6af817105b3065c1589391040e084c05d4171839605c4053873b02b63bfc6af80d303de53440538ad9120d05c639d8737039605c415e80a71cd6056c06981db272e031e23f80a715c2031cad484bf0f9203c4a6d821904ce181c41441718e76056c0b881cb8e76056c17481cb1536416c36f82d914ce23d43e5857b1602295483e82fb875e3ffc17d82f90c490b6605396191fce0b620e5c2e905fa072c3c7840b156b1cec0ad88f50f9615ec39b82bd2782293657a87eb8962065a3c7c73b0396586455d42fd949a072e3c782fd05d2029c1c4839500520c040e542fd85fa1e3e174938d0e76056c2708e750f921e3c6ee87eb030633b40fd81ca8f1f029c1c584050f1e0dba3f5c0a720b62ae49c68ddd057a060cb3d81cb1052116441d8f0e8def060c6ee42fdacbe0bf2180c3010fd50bf60538397072a28d439d83890926485405383890e6e0e5451a82ad06fa094c1cb84671ece080c24988f708f21cec0ad873100421a7c37b86a30c7e547c57782fc954f180441442e98e760ba415d8a4318de034c053873b14de07a40f781e5008a270c15d8a430e6e1cc4010836d017600940558167142a2c046ba86210c5a30541a08c9494df2a6c5808aca94db1d9427842e994de029c17487c92986299e39d8aba946b1cec553475f8cda538a174c73b02b61f2c47a8ab505d22934533873b0e62056c3e588e905d2293445f88bb014e58f43af8a3508be29b42058abd95e60af251ac2310daa29b4009840b2a890ba639d815b0f9623d455a82e9146a299e648856714a928d6053963d08be034a174c73b02b61f2c45d80a707120ab4027837d157a0f34533965f05d122667ea8899129611e451a4b0f81620b7a2cdc59b0c1528d651a8fd4961b0a8c62c4b0b84ce21fa583c9531da52c1623c80a91c1e122251aca3528912c0e38295d50e8628d43c54affa82e12740c08ac29407029c7b4891324590c0644d830114052bf6486886c8e071bfc3818f2d24752bee2be91d695f302ac2a74af79a32166c6924af5953a4e32579c72311fd2bc690382e31ea92bbe481890d0be12bb61ca819692271c14ac493f31132223c4894aeb82fe137c1b78ae989620eba573c2ad26a216da572c97f05f6280caef4ae386c611b2570d05d05f621d2558c8c7117a213a299c86510d21922174cab105d214cc84f4adf8e42575a56ec47b10521ac642a86b095b7232410a860e95b30e342fa4ad78eca187a56ac8371a552b4e09e802e818f031c17d8ad195a242f426d90ce95a3137c27093108fbb219421d448d938212c400a8017091a56841d188290fba1774305883c953b0ebc2698a9d075e134c7cb82fb22b12b3e1be83ca845308a418092c5213e134c96544cf8202296426784a4959b357c5224acb81723f9c4598d5f013d22ce02289c31fce22cc72e4a37946e0bec17c916c89ff13fc8af42d988b20b6255cc76115712b265378886886f153c21b48b3942622ca563c2c719d92b1620288868203040417182f92229)))) (q (q (ReplayFast.packedGroup 6 0x2c2ca6e42fb950a157c2ba855b067631d20e5c1710632416c0e580ff05fa306c23f80c7014e575410b8633150a23d411c938b0af6243c22b93892b5203a4ad088cf0e861c2417d4319839603fc60d847f018e029c18c8f75153e0fd4af243198f4a3bfc6af9391281a081c1098a4f03250c06103821301da279c0c9421781624ed20e5c171014e03fc0638c1b0396377417e82171086224c24242ff81323c3424742fd9946320210bc0a701fe031c60d847f24064e4410382130332065402388e483971e9477f8d5f02f32914022819682e3031c091c0a707120c02063c17102f210240b880ff018e124c19f863514c9031e0b8817911e6048c23f80c701fe008405395a50f4a1cd439780910396416c9c6866b2b92568443f88291bba20bc0c182a71992186c66341cb87123d9c10b8207295e4e420bcc1cb018e03fc053817914ca0fac31b831902e2031c07f84931bba29d452e4179818e072c82d815b02e2048c07f80a72b4a05e417e82ff08b25754190c2df2b561c8cae442ff94f256a478642fd818e072c07f8171024602449c695a51bba0a9c80a41cb81fe029c0b8837d0712124c09180c7039629947b38207272252bc9d8817882e3031c07f817305fe024417e938d01fe05c44a542ff85fa03fc0b980c7014e0bfc6ee831987160dbc0bf809127190bfe17e812301fe252c3d28173018e28fc0c18181028e4e34a4b836e85fb03fc0b980c7039505c639a8aea824703fc17480c70246072c82d412381fe306c0538123014e03fc06381711bba02449c68a7305d30bf419e832717e505c606380ff01224e34153818305f9048ea0d84592235031e07f80a7282e05c4091847f05d20e2c17f849d018e121c1fe8abf112205fc53294dd281a03b4af240c781fe05c409182e905fe505c4a587a529ba503404894d1041e081c06342ff814e11fc054826710fe1e9418b831919421fea174c2e901fe029c0b8812305fe23cca00832b14ca081c23f801d01524d4457f832106830dfc12742e981fe029c0b8812305fe23cca00832b14ca11fca0b8d5f05d22b92195c20711e6008439a872f0f4a53749c8866b2bce1b5217fc12301fe505c053894b02e61e940488eff1abe2b92091c17101fe505c0538c1b0122048c423838b07fa2c1424e946d11222c340bf82fd997a0cac5f7417182b603fca0b80a705fa05c423c8487157e0bfc77f8d5f068229941a1889102fe12721a1cfc1014e0e5c74b4341877205c217fc17101fe0ee41994171814e03fc60d847f02b63bfc174894b282e05c407f95d5014e306c23f815b1dfe0ba44a594172b1a5034ad595a905fe2b8217ec15b01fe505c053812308fe3bfc6af82e915ca05cc3128a6485d3284c55f417382e60d0419e8cc282e72fe419d8bee82e3528c069870903ca076c063412381fe0ccc3128c1a81ff0ba417e812301fe1ce40b981712b1a0acc4c3938d09be2ba20b8c2e905fa048c07f8171096e160409842fd824603fc20b8301014d0ba60538173024603fc20b827905d20acc90e898685d30af49a88045159909e60108a9b055a013c5439351145103fe091840d04f20ba482d81230e721ccc0b9847f02e203fc24995e911e612dc10387af2b1a09fc339884f105620bca4788ae81ff0ba413c8ddd02461ce4399817302e2008453486350306060431780ff271a0dbc64b88f11fce011c323808b0f521a52174c12305d2082c06942e982e229a4053812302e611fc45982790e721ccc0108ae51abe07a477f8679117a1ea43234279804205cc0918739055a09e4af48207064615e43d488c72b1a05c4249858511e62a6c399884f0c8e1f84b278b87043509e613c8171039629a213cc173014e0ab40918171150e0bf40f7834314d1048e13c840b05d205c409182792a6625b411c8173014e0c046ee8843090a1c1c4b6815b00421cf43168723192e0c8c074856486032a6c57642e9824609e411c815b02e600840538eff1abe02ee05d82130a4e0c8c04382b1032d09e6091827905d205c40538a6903960c046ee82bb14e64e32180ca6912da029c4218181087212120e5c0a707122a6c0e542ff80a219ba174c0a7024605c49cd82fe8247056c0b9817102460ac41918207042603a407682e9082225b407f8171004202ec3148137192d0ba617484050247048c1a280a7060205c40b984592ac612da1cbc45b01a50d16053943f0603048c0b9817106020d14159958d096d0d16174817101fe25b40b894f307e10c060ad817302e2029c1748301056626cc18f845f1ed23a5a180ceff1abe065a174c1710db9048e053817315360ab417482fd02b60c8c103940111da03a418f82bf072a27dc0768213240656340b8846506fa11642db812306020e5c1a28af6872f301c5f68c0117fa2fdc601856113290bf62328a8685d32a6c053839502e6056c156832313ee05c4534830101fe25b4053839502b60ab419180e9063e56840768213240611fc010804f150e2b9c1be845f08d605a40918e97152e23ec48686e10c5220f4ae68c9682e705c4443827902e2221c23c80a702e62a6c17495e909da23cc7f382071166416c25b8ab90dbe317c2a78dbf10510ba60b982bb05662a6c0b8888708f2029c0ad82e920b6377436f82c3046e3da450184b7266210ac2a793772cb10ba60b8815b02e60aec1598a9b110e) (q (ReplayFast.packedGroup 6 0x241a006c0a7018e1c1405d80f518ba1fec44c80cd001a0ff44908a82801b033407a80bb014e031c44c87fb18ba23cca00820726fe231c006889f109d03d606380bb01ea03f41598705019a296a07ec0bb018e029c443847901fa13b448940fd81ea0aec05d8887092611e405380c70e0a03fc54d80fd11e657a4459820702f2119c0068785272620a43ab8dbf0a9d03f605d80f50576221c24980a7018e1c1407f82b315360b0c7de80bb159103d608080fd0176031c38281230562105c07a4123820203f405d80c7014e0334091817105ae0ab41ca89f7063905c608094db01fa02ec0638705014e19b413c82850b0257c415e934927822bc2091c101019a03f40ad8a5726fd040607e80bb110e10441ba812301f903fe07f961281fb02ec06380a7019a040423c89132bd2081c07e937f08ce003207ec0bb018e03f408080a708f2244c20982bd2bd2081ca85820b019a034c0bc80bb018e1c1401080a702e2119c1bf87790f0a093c3ab8f390a9d05e605d826882e302ec196897f05c6513c0c081832071040606680bb018e1c1463f81010562296a080c0bb18fe0334a6d8a6901fa0af49e094db0176031c382817105f2040426884b114b105c6142883481ff54ec22e888681fb033406382ad01761c1452d80cd018e029c156838901761c14196888708f2244caf4820b040a0f4455980d3014e0e241ca82fd0aa60b9c54783ab06fa06048c340cd818e11cc05dc0c701fa02ec06687c51536129426d8b0114b103f607e905102e103f60bc80ff019a02ec06387c5014e0e2425280fd014e05c424380cd018e1c1416c80c70f861f149c5818e85b35374a0680ed2b45063e174863518b60c9c61440ff82f2033406387c302e2500410394dd05d2124c05d87bd0f8a1c1401080a705b21cbc17d8395094a063c317864701fd0bee0bc80cd018e1f0c0b89401040e537417480bb0aa60bf40c0818315510b6631c8da482f305e4202817082f3033406387c302e25004103847901761ef43e2802102f20ab425284db09aa2964080833726f64f020bcc17109261cec15e8ac702f1063e3ab937b190905e6063817102f2029c23389f882f3031c05383950f8605c4a0082030052124c398873b08f21f1437487550efe1d5c4a9883d2cbe547c34f8907043618042f640cd818e05c438280a708f205e416c80cd090e243c056818f147105e616c80c70eb205c423c87bd0f861c140108f67040a081c9c8872309e21f9c0bc84d7079d05e60b882d91ece08dc0538021018e081c9c88723040a1c143ac84f102f2063c1904179a7221c8c0b895a508f2031c3de87c300421cec0bc891919d90b6606380a702e21c14a9d818f88ba36ba0b9c4d72a3505c606380a702e60e540b880bb0f861f1416c818f29b6537425295a9040e0bec26789bf0d85063e3828759031e223c6d742d9818e029c0b9839502e202ec3e2873b05b25374a0684a505620acc13e8fbd01fa27c463542d98602031c0b8873b02e60b644f88a3a8603031c0b881730f7a0b6453d959a85b3008406381710e621c143ac84f102f205cc3e284b1043508a6109896e82e705cc0b880c70f7a1f0c3828021014e08a416c94dd281a084c0768723294657941e3840f1c7908a60b9817104525374a06820704260ac4a9b4229814e05c40b982290e6211fc06387bd0f861c14010875909e21f9c481840b074508a61c48a9b045105ce0b981710176031c3e187c50042029c18082d92872536ca6e84a5040e4e2c17d430182e205cc58080bb018e1f1439d8301281a0ab4158827d094a3ef407e8c6a8603029c063817102e61ef418082b105ca11843874301814e0084063817102e60c0439887050eb213c43e1847f0f7a240c3f383a286031f0c3de847f0e0a1cc43ac84f10fce033439d8389055a015cb2782e527222a3410980ed0b410be64bf82f905fb226c3ef417382e202ec06387bd0f861f143828021014e05cc16c94db29ba5034ad4821301da1c8ca5195e5078e133c1c48e3c85b311fc3de87c30e0a1d640c795a1085a0054172832128361c8ca518673078e0fdc1d1418f88fe1f0c3828a61119e52a20b9c1710176031c3e28173031e536cad484ce831f008406381710e621c143ac84f102f21f0c23f87bd120605cc3e280a704360aec53d832882f311fc3de87c30f8a1c14ad480f12b162b54a6a41738e6205c423f80c70f7a1f0c3828021014e0ab417292032722503416982d10852084c076858e82e305c460d873b018e1f0c3e287b7157505c651a8c1a81ff324c19e832718a902ee1dc80c70f7a029c05d8c1b1dfe03fc7ed87bd1dfe357c0bc81cb1eea064a07fc0a70176031c0b987c50cda582431a8a848177031c3de8021014e05c407f8eff1abe02ec0bc818f05b105c60638d690f8a029c53780ff02e20ac4ac682fc82e3029c06380ff14de35a43e2817129b60bf6ad4821a82e3029c06387bd01fe05c477f8d5f08fe1cc43e1870500421d6451c84f10852240c1d14171855a013c1e4940c81ff1cec06387c5014e19b4b048aba818f05c407f80c70ff613b43a241cb84261df41914171818e414406381cb081e05c405380ff018e306c0e582fd20b61cd4477872f0f4a11fc18093910ce6213c33b883129aa51e45264301840e084c0768199136a065217ec7a51dfe357c23f830102f2) (ReplayFast.packedGroup 6 0x106e30d86271b9d05b642a83fd04b600840b684ed0536537460d416d87fa065c42a87350e5e106c0b687a92d3220ac82d878e9107082410a819890570504069441b804223bc0cb8167281220bc260867704121f8420d8f508f530ff40b688550f5200343c747a9804223bc0b39409098219dc104875d0fc217123c7d3f11b190a2e125804d015258cc29388a484b7081ca40416d90aa0ff40cb969907d20924391825b0332081c14587051a361d04477829b29ba1f343c7816c85371d64227428b87fa2154276894b07fa065cb4c83e90e46096c0cc820710aa23bc14d94dd051652e44188387870e213a14dc19d07fa21540cb969907d21c8c12d8199040e1cd4477829b0f961ea43398073109e20aca47854f0afd1ea647795e50f5252e41c386aa90ab0ff40cb800d106b052471b47ffa9ba54123fdc81507710ff6006833b07720cac4178815109e23cc477894a87d30ff41f48eee8ff3514474345c78b8e310a3fac8cf09e1030e06180c118111f6e3d787da8fc7135c56e47df905e13323edc0f106491f3639189f48ebb1d743b088628f77083c19247ad82320dca365c7ff0d961fe23b8c15115a5171e623863717e1151e26f84d1212d146647b8e948a031dc47ec44878b46151a07bc65b0bdd036e8e780f70b8e036a20ac5010aa50c1624384cc860752fc45442fba742105428c931b0a3a45320f2c2fb060607943d64285860a0a121b3c3671b41121ea1b81a883cb14848ad41db83ca076c10c41198232121a3dcc94b2722306a2b4c7b90ad2339a3dcc6210c72337a3cac7950fb6144429191b68f63108c27a475b884613ea363c6c70be9108e3ad84228b4b169426047ada292143c98147a991aa297a2d4c5a91b5919a600686688f3f35dc242478f88fa20c44a947739e7e148c7f047658d263a0a3afc6391b211d4ea96833a8ea3239c454473f88fa2a2a34ac9b90d291c3e4358c648def51bc6d646e7807a1f3236ed68706e50f26a6d94670e590ca61e483288dab1b8436c874087bb00344dd43c9879237d41ee8cd68d9f0e9c57183a28d9316c4b2746c39c560ed4714469598ca21ac9eb468d801a0caa33cc00d1c5a18e466c466f9c5a19ae3108e268cd330e46c1834b1c551976371873e888733042218cce8c531c14b3687408ac7158c7694625938a1e2230bc5f50be21a142d744e9801a13a2120d67b048117e601089de8b6f23bc50845b3804219a2176c2ed0d91020e151808285f7154417d42ff85660bfa0afc7e302bd1676345859c8b43586c32e42f58f3e0bd2250c4a10c2514d62ea9524890b008429a429b8536121221ac86508690f7e14d83de89df1e9c277459b82ca278a0e0c00d038116663c0877f004213c2190c2650641163e118940e891311e4244457d88fe243a041c03701050bd647a82f48aeb1124ace45638ea6235a1d9c02707650676006819c8ac338546c383471879157e0068e328abb0ebc70f455b81e60862196c32d246914062e185008aa715f43dd44418042110228dc8f72885140e05680b111a514062e48afa89ff4e4426ac9f104510cbe19784d489c717c42fa868d0b5d13566dc8c27066a3672267c0150f5912ee013859115550c0e17d932922ca142c98742fb85f60c0a0b6c7bd0f861c8c0b644b79d4617e224ec4d925751256486860c891b14249674487823a0862242c3ad053a3c52239cb35141a4f12227c72f11de113a14dc29b0759116e22d851f0a423d5a22dd0130a463d4a22bc7b11dd90c9e19392bf09a24b221efc3df0759113e177877285cf059caae88c905cd10d61b58434888f141430644418aaa29b221fc5ff019910ee21d90290a1240c221dc5230a16432a21cc6270c661fd221bc11b12850c0e181945309fd10b63c088e90ac6098c695442ba7821c8416384c6883718fc2aa8828845708ac41444138bfe21fa1fec3e920ae0a748ee4171851605c414443f18a121d421f4c29505460a8483643e3874611841b943e19c9228c4460822a87bf0a547bf43d79c6e3b6472443d1816613da1a2cda31c590cf619e8cd686770cec1a28ce287930f8c1eb8cd287734c7c317934c875f353c2278e56872f11044ba4375881e27b21b7c1412c990d8e43080cc868b0cec72243438272052c017433f91be236472b433d99d2113c654433b8c3618d466f429fad2e4efa14cc8c115ad04d60a28135005d0a5e1d68299053e0a5c785433787be387c1eb8dfe85330eb478a82991efd0cb61968e1f07c6339a196c3e507d2335a195c55d17f6573a194cd8119760f646be432789b6135495d4321875a220a18cc6e10dd220f442a4303a61e514c8a643018caa52a205bc20d016e14aa051c0a3013d0bee28d85010a26451a17cc46d05e30d8ca1042eb9206206a174c5210a2e4032173c9192bae13c2171c16b0b3506ce05b8617036611b216cc5fd14210b5e088811b0be10b0e236836308750a1669882eb05e20c0c8f942798dae1b8c40d42698a4e00bc088819481ff1d8416d40f581ea03fc6ae84471add093e02e805b249905b623e84f109ae1f9c0b6420b8a063b8a0bcc1792005063e40a89a282f314449a541718dae59f2091c71f10790406ae482da81ff10fc2268d6481fb3adc75584471d8d03d62258451088a3ad2066c8e9114d031e3bf878104c62a2a05dc2470816097c2d940a7829e))) (q (ReplayFast.packedGroup 6 0x280e00693ae835306a4266443b8876280a381c703244d23fe13283ad27fa522447f4a29899222da38ac8bf2af1195e37c877b27724ea2295d6370435149e28f894887a3195c1e84325897e0c943ed8cee891705e47fb444d8e2a58a2225c527026e06521d7c3af089a112c6bc44298852122c6cb43d3a89a39221e0c0210a560f041e9457d983608bc2be465b8cb613da50ad0db0a3e4362509d0910a3e423a508c51f0a12471a501d0bd216a144481249f5801a2c4a3d0c0d303ce1e824f9c19d2c92221a4f6c27d2b19144e2898c4693c70674443847f1051144e0068fab1ca50ba61748f530a263d3a4efc00d1c11271ea6e8a7d063d270e0068d3b066234ba4dfc18d012126d610284948abf157c6c149b3892e126497d41ff83fe3a32190c3210521140e281813685b31cd416c40c788fa031a23bc2f308ed263611c8fa48b571d542d545a582d61692332c3f30cc909361268a4885bb092c16e43e187c20caa0d9c01d03650616b3d81848603346c1804299918e0a6216cc8ef05b1031e47480c692d328c419543c7849a0f1a3c9c70712d1190e38686428f231e443c9894c930f20cca3f4837906e56b24c1c00d1be6312419c8e5492eb0c8c172820f28e125be70891e51c551dc63b8857692b7335c1a68ce48d870d4c069846306e50ed61da86c29243310c2b8ce4d069a386a044c8eb0d0e02222b7c95b0dbd0ed62b883b50ade31122b8cc430ae2393248cc27d058d1eae45d8e80851b176c1464549a6f615243d584cc9227019c1ab4289a6ba1cb4144490f8c12182c45d89828fbb23ac3db431d890a0c7410787dc903f005c40f454180d215022d4c017008e16a2457c3c51e7116be2f588df0b5d0f16a6d83c48993535407680f109910dc6242837102990f1645793c10dae0f12482c5d92cdd23ee14e829520c1235e46b832291bf36542fa48b38d2e22ca465c54d138e232a46cc14b0a0a1fa20a6c22f063904ee09d814d0d59138e4578e0085af0b5c271428d921a0a3246bc9f12a1d234eac68580916f536c632872c9167102c483455b897e4e7c79c43c193960f042ad48afa9b64f0424293f7063907c6107820703e122ae117937e85133804144926d00d6153a452c47d12a51ade07586b6913f153407590448b47168c2c041cf917a073a08cc119124d06b645d81ac913718b430a8ef083271fa40c94835a546142c89347e983c6076410c45ab911a1fa46dd428dac5a1944553890d0b5509de13b828c8f77059c306869591761a52376c419273e1bb2146c28d263a16d499b4435804e10d421985790f751a5646088c70455115e21c84568ccb0fd404845bf8242367c2d645bd8c7e199212dc69504b5159e2de85bf24ea454212dc25b106a3d84006856702924eba41ac00d0ace20d412d4807801a38da3fcc263114d1ab63568219100e03ac01741538ad612a40a947eb91d20ecc3e547e391d2227a2b9cde507b6378226bc4d72a19159e0cb825a8a8f02b44c644c78ace15ac62143cd879a1f8c65743cd889615ca164c4c709921b84164425b8ff2096c0b682bd0e621cec3f584930e0a1ef43e288f5004222940068eeb0a8e097c0b4847d058e031c1e6829b0f1632cc44d875700fa121cb3b8c2f1eaa42dc838902b21920c342858de68ff3096c0b6873b0f8a1fac45287f9001a214c62348a58f8a23d4a7f80d2914359dc266801d01de41149bd425b8d2a096a44fc021115522660068eea84b7096c449c00d294d22460068e22905b184c9e9425b91221fac2bd882d04b619e4449800d1131226e0068d9a91333bac16385689127148425c868509ee007474c82ae84b71fac47a825a91231fac47a815b0f9520b624987ea8fbf20b43ef4487a6f6121c07784cc8d9f1b3c5f847e3889a32e2367cf5f186d030e0618d35017a308a34ac73b02d913e60528af8879b00843ac87e309f10f2e05a8694816f0f341e584d704261d5c05b4547986e311c1f38bf08a43151c36785210a464b62367d1350a3e44ca07ec0fd1fd5123644886cf0a3e1232448d2c525b2141c96847eb82da1e3e39d868c87c70f8c1d346cfa586143495e4547a58a4b0c292912a8887110c661449d905e53d224acadf09e2187c24a442b920634f219bc39f2cce0e9a157c547093a425214dc7a50b4109669f59676831f0abc12c416d831e18a419b802102da063c68d87c5092604ac103829b26fe306a1f4c05301ad0cde0b688f5031e1c143e294a309264e2c10387b886531d7c65d426f866e491a12dd3df01a5063e006816d04b650e4384818f0e8a1d0438f87232c0a0fa413796752be109be38487410e421d144788cbb2cea1b0410295d70c4636220c7c25b0e121fac0b688f504b61c24a1c8493001a0204a6894b7096227049ef801504de0cb41948c9f031e1b3a137c493213e408460d84e90a4a144484e90990d0a09ba12dc25b02da124c4a5425b82da124c215944104b608e40cc89f302c657943dc442b82da22442bd8493001a02043c7842b06591e3e2499095213e13a429185090a3e408484c909d0f1e034a448c16d11ea223e0ce87ca88570ca4418842b2c0a3c3440a8e3890ab380c6c747a98a224b323c7c68928251d76a4788b728cd1bce40a84ac87fb07ac069407180e2153a0b6c3fd10aa13b40b6894a8c37092c3ae86f28837106c6ea86151ba1) (q (ReplayFast.packedGroup 6 0x206478882f0ca20a943e0882908f22b6c3c181bd0952277a03ec8f1105e04acb048dfb040a0824350864f2a5a0ec432887831052164c5e4407980ee0754a5383b911e238e441780d300f219fc3178bf100fa02043d195670af6081c10496091bf6591441486590d41020667480bf0ad633943c4876d069a45b48b3834b19ae1aecaf48cba80fb0ee403c862f17e201dc06981d5010215ec03e4081a96e054a03ec19d294e38e441783b911e201dc06981d500f218bc5f880bf033e12a4010807d01021924414419f88f223144f1407d905e111c4148f012ae206f203cc077294e0ee471c80d303aa23c44178cdd187a15ac05f807d00f2067c21b846f088e08fc4144447804220bc42f885b10ba3734261853b0cbe111a237c0210be61e9c29e84478cee3b4ca5b8ed1087510de3628c96833f1e8cab3815d0af6082411d91db2c121fc489e407983aa30f406988f1105e01e42d2819f0f46559c2bd8207041237ec4a3937a833f390c34180bf0ad638fc3c4876d069a0d2c8b3916d1c2a361c35d95e880f31a84b1c8e9f0af6325a03bd4a7077223c471c94f1046a067c4db8e9b0cce01dc3178079086e559c71f8447187a2c24299834b1b0d111e11a9567088e00ac400444791e23a6ca7882352ace38fc61e886d0ec2536c19c8de8886f231446188f11d3608d4a78882f088e50dca75890d086e322c6e64447905e23c474d9515161221944348dcd0e4213c203cc62f1c76390c2a888f1105e01e47188447105211fc23d8de9264e381a223ce311c7611bc3e08e3e80f323c4417956700f208fe23c8c9680ef0ee4a5388f11d3608d471c882f19ba12a403b823f2ace0674414833588f2278a11fd515095a06f403cc19d105101de66e84a90772529c4788e9b19c253c4674819f1c7220bc46188c500ee336ca8a877509ca12b454c9309066a1db485a8ce50e76024203bc3b9294e26dc71c80770426150ca9640779c72529c41783b911e208d44db8e9b0b6e53c4674956719ca1db45f88789118a230c66e8ce1150229fc0cf84370a9e131403b8079296e3f5a03cc0151c720ee411a88c3118a529c4788e9b086e337453f819f134623648e840778952529c71c882f011612bc22390bd23a23f5c98b809500fe01dc03c83fd0736163411f8ffe8b6f231446183070a7610dc30445ab8d7e1b0447a8580869315fc1a48580866b11bc672873b010107562d58ca9066a35143138d4b03aa353447a85b71a9e57c430a8d47105e5804322884c8b6f0cd43168d4483ab075469f834d18150cd660581d51a7e0cd41a68d4c866b16ac65481d511c2102c2db8d4f0b5632a460581d51a7e0cd469d88e11212067455787310f6e08e447a86f107f21b042b28d4101a65a0c3428015004a03a4251936f0b420b14247843a8b6f16dc0eac5ab195207543b487b70b5654cc65447698c66352c3b495a510a1242648485ab195201d4605807f29e634ba484cd45181601fc6978075121216ac6548d450c4e47f46a549098c2a351a452c087045d206e23f88e91052057413182812b5516ae2d5881a91371f4c08389088c93216c42e864890a3270c60545ab8b56188c6a345ab981616ac6a68851069a34fa428c1750c72353c11d95e9106f10242cc45ab8c72353c41788f1181616ac2bd884d106e3a7c3608d3f040a081ca9693c1033a0cd41918d3a909b302c0ce8829054a11e469d83351a7d20de2d5857b105e191439794ea8c8b214433385ab0af6350c6a085510b1219446a484e50c8a27944e68f6d1a7656942dbc73b11c116ae557819d105e23c409586bd1bf6082441485b70b561f2a17ac8f52ace4d7c17a89b4903718d46a547b78c66352a386c86308551bae75f89991e991abe0de8949025119ee98893030a1a4c3a330c51f0d5d16f638386ea8b3302440b645978e4247ea25dc19d1156306a22bc84d0f921d1221cc6850b2e19ec36088c10cc10c461d68fe306223f42171c73b1405057e22b84391135047639d87310f861f14013870d05ba13c42cc881b2c621d540af87310b321cec38687c51036375c1a28315001a1cc42cc873b0e1a206c0a782dd004e20dc3e28dd70f8613c43de839d05c60af408e84bb114a0dca25dc11d1192249c1638e48823b009400f811d06a612ec40f42e3829e0e7416e8027106e13c4b4283c712a620f449388af05c50d16205868c82bf319c39d815f08160ac42428a5682bf1cec398815f062b0ab415c825a82bf034c006815f0bce079435e834482bf00346338027073a057c0d8d38b0f6e081ca6e8a5682bf034c1a281e50bb21a7c0d885bd02be0cac10186a884830c54120452f89921cb216cc759056e035c00a8a390a5e1c441bb87a5004e0b64acb897514a1296e252832a948f1f1431487c5081a291a52cc017003e0232181c303074903ce03180f294af27d452ac00d0c722c6a526caef0c2d29263048cec91c300347618d2e90ab5464b1794e28f5f034c7628586839b087c05f81cc8a03140442a43c3ab1a1ebc1e147ef91761fba46ec8dd11c129163e790ae91c323847294a3fa2d24c5c285932c94773e0c4e043af875e3b742288d6c946f00941b48a388a0b551c70e42d78bea170428282d6946b2dd471046c78d8e3192518d01f001e42423f2c6010e521f9441e45918b220652453c8bd1186229a47dc8fb1bd5) (ReplayFast.packedGroup 6 0x5a3441a403ba24e00ec03980bba52618ec00d924324ee424c02d800323fe467c0bf808280e7006c921800323fe00340e084df12b21344849891f253633ac06b403b8036490c00191ff052a00347e880f9212649dc94989490b8613442e585b5255a4a6c8cf92ab0f8a15042c386b90519006e006800323fe006c893803b0176424c151807312b20952039c0bb212601cc26c929a80e7247c05d909300e603f627092a880e701cc39180fd252613349e0801b224e02ec84980f9001a000c8ff8fd10fb24f0c2a192a300120314957850f0f8a5a0c4c292ad105e269cada88290fde17e207ec01b224e02ec84980f9000647fc151800d061e256448f80d709ba4aa426983552535035e893800323fe4a8c41a80c481770acc22a401b803602ec849401b80361c8c7e880d7253601cc9e080fd0efa0ac42948e0126ba5a440ab937f03b63bfc1338489021a21fc1e186d90e8a23a447a821705f208f207ec0d7253601cc39184cd0036000c9d888af0152399c6af919e81af134c058401b8006006c1d240bb8566019c4f3401b803602c6a6892928037000c26f9093144a0e7a001c0bb1536424c00d92af0162449c007800324fe03e41538c2281ab597c18a40bb8162449c54d909301f200cc1569243033a003400d92af000649fc05d839502263dec06b8911122a27dc4b2891d0646343c59a84468177003493f9285090630dca1988b12c16171a05bc4d5064502c6a0b82ad0162034c00180b7074211944438839033a0c7a05bc0d30162006c957839503d64a1495688ad10fa02dc00690c11ca902de00185568163000c05883a1009e006c957866d01a2034c41c92ad0156029423292a30a1a537444840b1809e006c9578003072a4a1406880d307fa20e405585192bb64ab44f792a30a1a03f200dc0030036449c02780b1074202ecaa0933d254605cc94980b7250a3f4406a835301a60ff47fa8433029e4ab407e88e9039e53944a185bb255505ce64c95768177006c893800300fa189444340b78a0e0ff495640b18036449c0588d69252502c600d9127291a129c05883150f1102c600d8d5b224d006e00680bb016e02c4001927f02e64a14241801b01f2424c1558057110e582ca1888b10655006e61b801b138a155c7cc4173816e0674058925d000649fc1ca81131536424c07c80d713ee4dfc4438c3108ce08dc18693f311fe490a05dc0b700060fa41d08fcb129502de05880b90e22000c12380bb02e601245e082ab016d05ce0ce8253017602c4388800324fe091c7e8909301f230dc2419285072a044c54880d702e6166ca4487550585094e05d800324fe146caa082530226521c06b90928177000c93f80bb0a36550408980d71536424a06bc0f92cb902ee06b80b101761cec60d40bb833a000c93f831f26fe52c4391820701d201ac849828f017603e436740d781624974001927f04de28f407c90930556490c18680570ae627d2058c00324fe1d6400680d713f211bc19680ad01620094001927f001a035c12f84252a760b1414d89c50e760aac51e80f9212511be3ac800324fe003468b80d6865b1d1c001927f001a035c156805681af1d64388824701ae0fa400a83a10e8e28e4ad0821708b210943c28a6104de05cc19640038006291c954965f08de424c26e9292800712bc84992af071e0e248cf92852ca6449c26292930d9205fc0e18309001e0014496891d01f2000a262c4af0987137c84944c18c9e3192257c2b508a91256580929288df0aec22ac09925362c04224c4d12525111e95186df24b910de47688e9129510d64e595e4885f1b843ac89c68773215c2248e8e87633dbc20e896b133611521c2c5231fd10df6465940686e322ec338436b912a222c48187f4862b0adc18a418f8dfa063a1b4cde71c560ce461c431da3aa28448de850d236d01c6109807085cb0cdc1cf8369085e14e2170c60f0c1622ec460866312850b660238194854b16c4a378276847f3c3477541af91d21c1c444877f0f7a0b843fa419f80920ae49f2413782be33b409b950e82d75634ad441538af64e52040c73b110d015e388805726ae0b9202bc7110102012402b815307120df4230825b0e560c720a9c08100ae014c02487110042054c12d816b086a0e84b0988090af225d20b5c08104be015c024815304b6014c388816b070a0dac2429613085e1d443a2416b82d60dac3cf416b886a0e8444e961282a71c441bb82d90869020638883710eb202043d2878681031c441b8875901ae16840d78a37084a27e203ec04f1fea013c388835326ae22aa03cc2b10a5101de03b80d300fa01e403b94a7077238e42c08080825721d421d84d909be4bec2889144810323c4417812b2c7237ec10282092a5a1e0c0ce88290eea19445e4893f0d4101f603c8077294e0ee44788e39105e0084069807d010204acb39820504125454442819d0929020647880810d0e1f0441781532a5a182456d816b1285054e4179515095a054c3e2882f2a2a180c73d84f5092a1bac0de408191e220bc360820504121304442819d121a171203ec07701a6008403c94a7077223c471c882f00fa02043608205041254b4260823f0f82067a11fc7832a2a1ec473d878b023d067e47886c1041220a448688670b89020671c94a7077201dc03c802101a601f441786a1010218240a9c7211445))))) (q (q (q (ReplayFast.packedGroup 6 0x71c3d983ad03b61ddc809962f015205dc7dc41db875a401c802962f012a02a47d9830d1e21071e05c8129037a0c3c4aa8a0712ae283c0d8870301421ecc0e390171f9e59fc3e886af10f6141c7f495f5200d071e3bb851f093e3bd4804943d1f7506c61cd81b108fe11e40e3884b03b61dac1d6826526e2096a0edc1c7109601340d893e515b6076c1ef820b0292106a105c8bf04121b04267962e838f06c445f804d0726071c9f28adb07be133c42a8c5683b706c404841c783620e4c45f8209052e220c0e385e91ace1b0431541c7875a099423f847904b61daa0d8c1b10e7606d646288bf11920cd20d8c399036220ac0138215119a22fc10888c919e20d6c3068adf1a7a3d4467c86430e2906c610a88bf041223242f085e70c1a1b0440a86b2835f0a0c26b41ab838e17440b9c041025e50ec255415f800a055ea629626827708c4afd4137832e293c0bd411d823a050422f836f081e27a208ec141035611ec11880211096065cad980451fea547429988e4822700842b685b8821b013c1d340fd8dfe1ff206dc0db1c49035e10592d50f5244c2063c5ad0b4e51fc52c9610818b009c407843e807711fc3bf878100421efc40d869509921f1ca6d958d145214bc1e48281036a11843ae401b8036008c06387310e76022c3e187bd0e0a008401d80c510b220f4486890300520b8a01dc01b0046031c398873b01161f143e187bd0e0a2a6441e8cb3001a00ec72480e70ad1006e011801b0576031c398873b01161f143e187bd0e0a008406b80fd121a56d427889530fca086a07ec0d70f7a00840118731011610b400d82b70e761f14382810d09e20b743ab87550226243c5968dab1312321452d8d6907fa03f42f8411380421c140118731021a13c43ab801b0f7a022c15d873b0f8a044c25889c100263a6417a937b2a1e1a32089c7c30116008438280230e62043427889530c0e1d543ab801b05620b7424280d70f7a10b439d87c501fa044c36283f914ad044e4c480210be2044c34f951f1b8e080c798849100e5044e0f181d9027504363de802100461cc4045842d196503f61c6811c81af1f14b04802300361cec1a24029ac7e17aa00dc7050f8a006c3e1938b040e008c1fc86c50e621cec01486e90b66295a014c7050f8a006cb0487c30f7a008c06a873101160084278878b09fa043200dc02301aa031c01187310e76022c3e287c30f7a1c1401080d7018a216400d883d04b21ba400683e08037022c010870500461cc4062885901ae031c39d87c50f861ef434a8d2b0eb2006c5968c85005203f46b484b1160212940cb832a8053586401480d314b503f610d848f090a01ca00dc08b00421c140118731018a216434a87590f861ef4695842d01ae031c39d87c50fca0f1400d82bd160241f49bd8251040e500407e811305d609dc4ef4113804617ac2f68399023903f601089890aca295a06bc7050046022c3de87c300421cc43ab84f1121a240c06b87c5018a1e2c11580fd0b3a0b8a086c7e711460e7a07ec8a1113e1e6206bc75709622704a81878b002a17bc34584fa818f00843de80230e62031c39d808b0f8a1f0c38280c50f1621643ac80d71dca06c206bc83b0e76003472440c58eaa2a9201dc15f07f233c2011c7c50e0a00ec3c5808b016222343de802106021c8442d88c110be06bc01187c30436008452c8091099e139c173875b03ca00342d782a51c4900ee04587c50f861ef438280210dc21ba43ab875912a657544188847105e1f34217816d0b32121c26784ed01e61ee2011c08b0f8a1c14580803b2c12540c348816d0f16008caea40b18f861c140108859119e0bbc3a1403b9602022c3e287bd0e0a0084b2f84b11382540c01d8013002a005c0b680c50046528c62b8137016223ea011c7c30f7a1c1401088470045031604587c30f7a1c140108f0d018a5754581878b0d2a06bc49f8302818b022c3e187bd0042211c43f881107f6104c4a995bf15f9022e23f84790116306a058c54d1909022e3e287c304124e2c23f84790e7601ce00689f50c66366201dc03b008711e423f8c1a80771c84382874302da211c3e187bd0042008e2098aac80370f143e187bd0e0a1c84271855b097e22bc158952f0c020f1c1e7400b90961d12003c6651969000e00384950006136c9544007a12603f4001c01b2486000c8ff829500764abc003895103823dcc94994d1224d001e01192a300e6000c8ff803b255e1bf400d9243052a00344b2895d13a6097494d87d9268214ec949925d00861d3c78982cd224e001c0059413104218f416486d10bee1654955864f255a170c2934023818a449c00191ff0036490c01181c10161008e062912700e6008c00d9243000647fc14a800d1fa225444b2895d1466097492e929b29a24a4c26180a9008a3544b2c907d013201a42a1858f0115031601d92af000647fc37e801b24860a540068f7312a225549bc8a0717e901ce00191ff00764abc37e801b24860a540068073224e003c7b9895912aa247c50380d7254628b406240d78036490c186925d26824a6c121844881771bf400683f1038101ce00d9243061a497405480731fb6424a039d4d1252601cc269929a80e7000c8ff801b2486534494981c112aa281c186925d00764abc37e800d26824a8c3bb85090672003461c403b8f8a1ebc89380bb0076) (q (ReplayFast.packedGroup 6 0x9d43a18409081e34446038347199d017602e871b053a2092173c70b056e535a16bc00f06ee1c2c16b8b9525210b5e54d800f06ee137c848409d83ce02ac3278fa301f60c1c37482d68093175443c809d203e28c402442dd9426422216dc04f29d10b0e2e6817f006a0b0a167c9971f8d057e0bf815e81930c243a6809b2856283406442cd85524d7215ac5d3056a21dc44d9281223e0c240ea42c98fa6533a15ac039006a0104812419f91ae106204ed01f06124242030c6f90dfe4b92024c03d0da6195a019c1c30072041c3e9841d00c204ba003c007001f0adc0114007871e001c00791c32cbe13448df400f871e001c0cf904d09be597c8df400787220e3c02f804910f2003c01980070b9200f637c87fd2996340a003c38f06ee594c87080330722017c024800721be172423b4007871e0ddcb2990e10066129c00780070722017c0248879001a0e2463283cb055200f42b385cf0c9e43b201ec63d00be1be43b387fd142e28644e98a0708a643ac32790ed115a147c24f82db1b9100ce019838f2ca6597c8734033801e001c1c8838f00be0124006838906ee00cc332965f091e00f41e582ce807b199424791950a3a46e41e5803c80670e3c019965f208100ce1c780332cbe027427091b8813b003c0038049001a0e441c7805f07120ddc01e8c6510d6519a01ec1bd10f20b3c8c685250762107423b91bd037206fc2d894b3020a193cb598ead0d361a84475890c80670e3c1bb965f2329003eb298391071e017c0248879001a1be41bb86d30fa64384007877b141628244d88a0f00661b2c681883f232a0adc5808d7b207613648cb403387220e3c02f83770fa616c4166964f2329001eb298391071e017c0248879001a1be43b383772cbe1e5400386d30fa61dec8709199232a282c01e89b10139001e1c787672ca6597c3ca839100be012443c800d0df2001c3fe8a1d143226c4503877b0e9a43a468191b6800f0e3cb2f839100be001c2e491b6800f0e3c3b396532cbe1e541c8805f009221e400686f906ee126c3a6877b140a282c48f82cd21ce465404d824500664f248208717056a026400391b50592460a166c391071e0b32167d195059e4632019c03307d90b3e43c86f90e9e5a6c502896512e61f4c16742db86963232166c5c900bd09463b1870f1d2d0126b29838f0712094415a8049059a469c046806909a246a2166c44d04a10b2624c87d684a30e3c1c482510636469a128c389071e4394164918b0e9e40fc019839100be0ddc8c987d3048a003437c84970a4603e4adb825112361ecc15b870b05990b261c4838f21ca40fcb2f91a70a46125c0198391071e017c1c4837723261f4c122800d0df203e415b870b059246ac3a68b3508e6246c3d982cd929a1c5c3a042c989ba46b49a084d3235103fe85182f320f501c636f893701fe3e540388828836f0fdc0db42c589620e9a14fc29f0e6e0dac13a42c3820e1f4c49942ab908634b2090c6970d1e0482153c1b901a50a9608387d306c10a8e28a8660853f006c3f142978116162a14ac08b1081054e47a815280e3231c03840b38166196a147c49b13650a360f0808b135106ce00a81b2830b0ab40c242838e42228213bc5b10b51092e12582f684b31c8412c4275804e1fe2133c3cd0679097e00d87ca839b08e4a1241a381ba068c27281cd127227244f08537116a28aa129c2db05be072c2a34217ab1a15fa011c0230c510846306860b0e52132a0edc00d0ac1075e2d886f682373974022840b011903ee7d1864f0dd20c1c2d68efb0235017e0eb80098e122704009965f22fa017ca68933f21e2413c108800909b213848e291cd1d32165c0ed852d239626f48ec4009801203ec2c391cc84231c244e0801300be413c0048f77042e47641088721099a562441788f1160d085e38489c1002a004cb2f917d29a243c425680091eee094c8e28721099a3a643a0873d0a5a0a4c41788f11ee610e44a8875b26f2085a129c05f09b2413a004c00903ad094629186fb053d002602f904f0012084626c91c48013006c8ec821121e2017c827965f22fa00248e587d909c247320ebc05f03ae413a108c21129a24702108c05f09be413a105c87f02d902ee53d808c80bf2c048e0805f09b6473202fc05f1602470202fc21105260ae415982bb22fa46148d281c112a22574105881f1fce02ec8e2805f0e36097413d882506160ea41d59191000646cc36e40bb8416084415c917d056646140e0895126f202ec0108f7700d21504675907d0e4239748e5852d21e2026c4a2850b09d647643a4870514a5082e10882bb017613448e2965913a2161a05dcb012382082c3e291d90f66067c04c8ceb22fa0acc8e580bb2309090e022933c842f25148e542118132082e26891c483b71f147bb81d726de597c86a87972d261e7400b87551ed229ac43f83e283af137c8e041c7ac9e0c520d8c4bf0fb65154192414f81a6075c1ca81b101160e3c0f08141038e07ac0a79463001a02044438fc30aed06c6045838f03ae07840a081c707060e5401082ad0361071e392816c836304e40f081d7011601342fd81b10b1605320d8c9cb1dae37042d0417783d622b2068c9db0117022c0da40a9852609d44df83de8117010c06a82930362013405c808b001a53440de81290e060c3c4a8895501a20ff44b28a070156) (ReplayFast.packedGroup 6 0xcc254803901423cf47ab8f3b000e11dc7ad403988fe0eb423c8c1b052611ec37593d70a463ee47c78a21061a1dcc17682bb00b63caa007c00f006b11fc23c8890801f003c0de83ad08f6233445f847f08f200cc04f80b90a46306c443829304be006c3758f8f27ae07047dc8951061a2574176825d00b2165c8004033918a22fc464847f08f2306c18a89e2801f0e540da801b037a022c007866700660e641bf803502523e447be86e71f1d00ce22d87c505d1003e1cc808b06fe06f445f847d119211fc23c838b007200cc625803d0a46003c382966d109e1cf2019c03907160dfc04581bd006600f4291801b001d00f61d6826b1e7900ce1d682650716096c0de837f011600e401e81c112ae283c4a8895d073202a410a8209119209ec0208f3d1eb63d4c0198f4b03da1f44390907d1dee21bcab3859e808306f446688bf0a46006c3e58ebf19d6400201ec1bd075a11f423f847902523df47bf85230a2e0eac7c78f890f8a312a01cc38b07320dfc1d688bf08fa232401a8f911efa3dfc1d5884f10863a8201ac38b073202a4006837f037a0eb40e0894912ae262c31785c90c5a0c42019c08b037a17247ad400f875a238c7e740078146022c04f4003809200f40208007007200d4001800f012a597c97f817f0b9a037c02e914f0066018204ac4b5007a2a6c007965f10e9023e234894a80c3597c01e8a9b001e2b4201ec007000600e402086f9007a21e4161405d807a000c007841d107249ca019c007007a070c0208039006a000c0838245001e00cc164812f24e60ea44979341059a4c24929849b0136016c4804041809200f40038039001e0e241c8824702fe138426c965f26261c2c9808721056e115c020874104ea10241fb840f108e1f041668add24aa0a74221403d87220e2401e965f00924b9a01ec039000e000c0078389007a597c030805d011e025426c92da812b0e2400380030072597c0078061006a0e441c7872102fe025c020408f820e17542918d0304e226bc50786392c4d0176b2f8039001e0e243e7403dacbe0e24007803d1536291201ec039000e05fcb2f82b7007a06e437c8003000e00e401a810707120e441c78095012e0b9c4b98fb70752597c01a8107048a01740474097820e20fc4af815702590256495895f0259023e89b84d32271017602780cf2b72025405595e5051e093c47e403d807a1d3c02486f92cbe000c3e98039048a001c1c48391071e0adc385808f0082528c38b872124964b6c24c890b00b9023e41f895f02bd012626f803880830adcab0403d8072137cb2f8389226e20e49334039800e000c0838a9b001e0e241bb839107aa597c16b803921623c6c78b80612146175402482bf007a408c128910f214e06e42848172807b175402084970fa6041c291803d1a0609c40b9887310e226ac4d7821d037625cc5078fb71f8e589c0ac953f104626444c9898f1302080450083b7012e1d2c13940499536597c1c4803921460b5c1c890b1000e010400187d30582175424b800f00c23c5c78d8107048a0f5483c874f00924ea41388173135626bc4d6821d12ca25cc4a68a0f140e3edc7e387fd2c4e0564210841f10e6023c0e89695277e3c4c071879102dd023e413893d127226044fd8719076d012616b838900722a6c83c874f2cbe428c1c890b1000e010400187d3058242b400780610a2a148c28490a92046429c0278049215653a485890a30baa125c3e98f19048a06e40f381dd13d624ac4e9894d2c6a1c5c2fb84bd15464292024c04f153600e41c4965f21460b5c1c890b1000e010400187d3058242b478c838f048e0274a74403985ae597c0038003020e2a6c007838906ee0e441c780c9007242fc0d5908500820bcc20e874f011e03ec024812f125625944b9831305960d74839830b07520aa40b84049a17e148c81985b10092412207dca9b07220e24003800305ae032401c965f217e003c0838377011e1bec175408f8072421420e82f32cbe42fc08381ab0372070c819804f01f500e6b2f87d30df221e407f80410baa14d423b803901fa06e480e8a1d009e26c404794e920fd03fe43c87d3020e41ec07f841d054a06fc16790b5204a06e416d40c985ae597c0038003020e2a6c007838906ee0e441c780c903561be443c81c90a6a594c85d81f9056907260dc910f039106ae85f90d9142a1bec0d540c985ae597c0038003020e2a6c1c880c9217e1becb2990330386148c175c5cb02e5032616b8003000e1f4c37c88790192285c2e687fc81930b5cb2f80031536003c003897313a63f1c41c82eb204a25dc06490b885d721e43e985d501fa00f429a8a19088a281c366902918ca130431e953120590b5eb2f80031536003c00383890722436c85790bd05d6420c16b853513d621ec495892f21ae274c4d793a9107210ec63284c10c7a54c486942eb8722003c54d90db000e597c85e85d500061f4c1c490af083a00cc7e3903112f625cc0278931142e27ac07e81b908a20a94a7490ca85af06e40e1910f20610326260843b019242d207dcc7b29d210cc86685091c09012679785150a12434407d90cc807300e40e1889a80072a6c1bb82eb0722003c1c4908705ae0adc00180072cbe4224a0b804885d713841bb839105ae0e24003800f056e1c2cb2f800302fe137c26c928125164a1c43c84570e42))) (q (ReplayFast.packedGroup 6 0xae08e80690d120b24378802b010e124c514876a80571bc4118811d00d2036c07786890d260b240da805929e200ac36289b729fe152445e8c650a9a06c477b82791b5a39da015c06901b60474046823101de06540b08021005e1bc40b28689059253c435c945f00e228a4075817b026e00acad688c32c6e13e2015c3730dc61b6c015873c81d707bc22f842903663ab408c407180d2036c08e808d046203bc0ca8161004200bc34482c914520ae435c945f0d121a4ca78823100420e8c1ce81ef08be01c40d98ead09e60614436827081b70084009801d02c6091c1b64069804201a40758013003a036a075c11d046216ac03480eb0d8222f401082c101de065440e81610c8258dc2a740ef804204fc0c380f681d708c4010821300c603ac2c84069846204740c68069041e018c08d81f280d30474af88fc3053e01a47b4934e80d304740c495e104621b0445e85ab2be23f0c2a78069010e1d1202cc11d046255c402581330d2656c49ef810f0b5622f40c480690276021407780590a9d04ee118811d2ae21a4c099804b021e008408d86e480d300842a1806901ed04ce0a18b8c823b04740a08fc31d3e082c0cb411d8d261a2408e81670266183c6d589872cd104760a0869329e2065cb328163296e14ac10e8581023a0b8c42580e4823b59940b182310d261a2409d9447296e14ac10e858102ca543c0cb811d090236b417182730f82064c0cf832e843b1bc40cb811d0902082e205894a83270b0c9c885812b1a39da08ec11d11f24dca09dc79b2a1e06d2099c167004208c4b328193026604fc0ec806d0d6e088c10886e32c59047608e86890d2608c42058141081e3054b3480c70e4226343a240c782ce182c3078833018d047634982c9182a050411881950426065caad811d11e204ec558811915360e8a09dc19729e2556c2478689023a0b244788231032a058c10e8213004204ec40288450ef2153c096820b09e621b209dc69302760b8c3dc42c982822742087c02104621a4c9ef8143139e043c45c88bd032e0654022816302c2112c3208e7f1aea16ac51d84f885870cbc39d8e768583059c11880f705b2502215ac15b04bd0aa608f808a854b0a4c3a242a3833a4dfc443425383aa088410f8c36800f001c1294071800e01c214fc00714c50a7600387ac8227001c089428f800e286a142c0070a8d09ee003836a84eb001c17040b1800e02c2139c007086909c6003870c8353001c0d4426b800e2932134c0070ac5064e003819284cb001c3d04251800e0f02127c0070a05091e00387e8848b001c3dd4119800e046211ec007085508ae00385c08447001c356421d800e0c1210cc007156d0856003861a8417001c3ad4209800e108a100c0070f610776003841283a3001c11541cd800e09a20e4c0070479070e00389d48383001c32a41bf800e1e4a0dec0070ce506ee003893e836b001c49141ab800e24320c2c007120505ce00388e482e3001c9bb416f800e233a0afc0070fcd0566003888482af001c298412d800e218a088c007022104a6003882881f7001c10c40f5800e0c5c33940e59a2634f206dc14106d9019e33e82231ec6502ca2d403589da001c4188e512a96100c01080e5025223bc07d80351ae627dc39d87350b8a506c2aa8953002606143ff4035800e03ec4188403025223bc072837529720d941788e512ab60594aa580210776203c409855511aa065c00d873b089e00d433980671226279c211886701ea1a74142848b1016036a07dc831080604a44778387297103d607a80fa81cb0394094c94b2086221a072c007033a20c4178954b00421cd4391853101ca11b207fc347189103f60a0817a81f70754064c397146902a6003820a812b2304358408b8152022c04a8405019102a6006808b012a1cec716863908163362045c0a9012a1cec04540e3916e15fa054c0a90cf1022e0648493012a022c054800d246e10c40ce8cd9076a38a471781d50c6e38b4af488f3040e5ad49bf908d1c0902a604a80e301521cec0068e2d0c6638a47b0866a81c7025415980e281ef001c1188a4a81c7022c27f80a881bf08e42b240a981520322067c32302d22292064c00d12dd02a604a808b001a534ca9084ed2a66556446888ed086211647168e2b076a38a46fb8e2f1c0a075441186a507723d8c3da8e7c812b025433440a18e12528a04dd0510b31025605090510136025400692568143026c04a80a10c66321a051c01b27b1028604d80950c66371204fc135032d027633e88028137022cad284e8812b13a404a84ed0116003433495a5265d025e00d9590812b0034716408b9122022c0068095012e24d47144095812a025e006855e812b1ad404a873b01150256448808b20a20f72045c00d06d1018647a81cc80bb001c398801b004223a4442829e80b3001c02596292ae2133c47286d90e2613ec74e80f680930a8c99585072665010e1d280030741010602084d909a2428a020d2db09be429201ec3630c9900e645195f2806b08c47484033a8b20012003c04300660eb41328007057a103423c847f006a295a003cb01000d00d600394b7000e08541048b011f3d00ceb2f8006801f2c0415e4007806a003c0de800700663d0c01c8384800f001c01cc47f08f2006c4434007800e00ce05c808b0066027a003c035037a11ec23f86eb27ae) (q (ReplayFast.packedGroup 6 0xbc158873b02b6101420588930bea237c0a885a114ad015e39d815b00360b8c48388f502a6538c36095b92ce2080c1028e9904e900be0068059005e021403180570aa617d408c80630bea1cec71b4057805e021405882e301de1cdc39d801b004206fc6ac966f145e091402b40b1805e021412180210e6e00bc04280630bda1f842d8804505661cec00680d500360a4c18e80cb091a060452081050ede03f2042c25b00ba065c086878e80a321dc0c7402f80b2010c017825b00ba0142017c01b05f6010c08f80590e760acc01780518aa617d408d402f8042011c0288085051e062c01789b901620442028c00d1fce26e40798569058e014202cc10700ba096c0318043020e017412d80470e76056c00d82fb0f92016408d88df0b4203da02cc5c30b9201648b7411b801a1cec08d4107801a1cec08384150bea046e71b8119803623d40a996090d823a7c04782072722277a086c01b02a6023cb044107820e0acc0cb8043001a1cec0698fc30655041e021825b008a3fd4021825b0e76503407ec0d314863f0c03940438e76006c17d80430f9201f4a0680f781e6520c74f8a5681e70034195961900e501f6006873b003601f40478153065503be00380d281af23d4342820080cb41340329018818b03e488140b18a7e03ca024c0490cf5028e08382dc811f1cec39b9597056601f4047857f278200342498eeb055d023e03e93c1001a1cec786856880a300342498eeb00a101f602e82b30e761cdcacb819680bb003402e807d0e761cdcacb82b305c63d8471b407d80ba01be39d94a680bb1cec39b95970566006c0a4832b0ad2124c0a984b1278208fc15740578e4e3972021c01b0e621c1c17d811f02b61f240c2948e807b0a14220401f887a03141d98013003a007c021829b11561c8c40b803c8087550c60d4007800e206440794f1100d00ee20b83ff02ce048a003c03b0086001c010846900ae1a3c34b806f03da0034443819d13be23a439d805d0f021dfc4468a1f0282074439f879b1dd60382037c03b08d2221c003804300de015c34b81c680bb229c1b8805c80df11ac1d3405780ae00ec234888680af001c010801b10590146290808a807700ec003802108d6576c0e7805104c201f402b81f705024dfc13188a911d235da028c043000e00ec23581cf035a55fc01083a7073e17ec09c814b297e0c8c9bf875111520a0413f82e511d2253a01dc05108d600ec003405188d6028c0289353114d014602894f1000e11ac021802108d2023c1d3806f03d6050447388972b0a00344dd8eeb01ad01be1d3839f0bf6052c123815f06464dfc037827d05c9023e0288007014611ac34b964f011e09840538a771aee4dfa051c8e90145029e5e4808a811f013c1a9807d107208bc453937e80a31a3c75294db094500eea7894650afe00ec25080cc808711ac021800d014e07e434b808f000e53c4058404381de029c2358043000e0fcc07e805101ee043430840fda9e2001c04788b3000e102c04780a729e2485207bc0511fea4e9c36140ef803623a40038021105a184c4ec40b1881615da053c00729e2023c20580a6811f1034003406d98860d1c6c6406b8bfe2352003c06b000e11ac07e859900d7046c03595db03b2078c0a5813908d215f4047406b800e11ac23494f103e2010c047806b06c61fac2bf8c1b0f7250641e4406b8036023a003c469129601ac003801708d6013402194bf019a1dfc058400780d611ac03680ef008603dc0f3808f003623a4235897d06e20d8c0af8159000e1b0a07bc46b01de010c036800300d6576c07b810d9fea1e7436140f791d20d4c18140ef88d203bc052c01b129501b603681410b3101b6035846b00860e9ca4695db12fa20e40f3846300da046414e88e911ce1972036c46b074e5234aed821304c901ae235802101ee083c1038213021a01b4035826503e901ae052846b03d60d0c0d6806b096d01b608680f7014a081c107846b004201b40f5813906f217ec0d686b704a101b61fb83f50006043407b80a5040e083c235802129e2010c1b381f5077e0d943478697005e01b468a410d81ee084c103820f08d611a4a788045009a013c2cd8043077607d41d38121036e1a5c37640f788d6047407b804d021903de010878d023a16640b280f6823b1e34234811d009a04e40f08297097504762358043077a08acaed811b803609a2087c753065503be0f481768187030c05f81d481d71c1c0c284f081a3008409a4063852a0344ad380632b3501c6417807081cb18243d5860a81c71c1c3e4812d02de1d0a032c5250115018e0328063051902ce05982010c0a03ea06dc5df0965031e4788676811b067412f4071a89a557411c88f12be2070c09840698d16038a02cc5c30a464cea015c231023a01a4015840b081e101c0c686890d260164a78807103be0e340b981db0132031c13b407194b2000c2df80e51b5a076a015c23108ea03ac03480db023a01c40468493059200ac34980ef05c61602040c9df033a020411e8dac81df0fe444340eb805601a4118811d01b603bc0ca816501d61604247939081d701a40388231023a036c077819502c20594a7f88bd091e1682038c069023a00ac11880db01de06540b2820d002a021c0228aab00e203ac4db83f90e8903ae35c858127225374ad0888080e3047404384931835) (ReplayFast.packedGroup 6 0x11600685b112960044477808b00ee1854a41802b1c2e01c43504011801a01140088d90808b0144008c62d00ba015c00883e500a10046006805d03b60164022816500ae0f540a4949100da120c0ce8c1b028e0cfc010806100220752030c00d183205240cb807503fe022a02bc04500ba01640ed80030aa2252c00680571b22364c031806103a9018e0068d9300ca018c6c4406582ca0034abd939f1e1a01946c5405780b201140b2805d03b600340288057068e188461f957b273e3c3462080658b1202642a28ef903a90116006805d008a0194028834724650196022800d276d018e015861d00d90116006826f00ba01640ed80030aa2252c02281d500c6364c030c09d186a01b44d2857b00c226740458d8508e2362a031c0031296003402b834700c630d403689a50af601844ce808b187611c462040459296306c0108143046259a44e793ef01321ee4a068dab2aba03a4ae688c10c9a01140aa40638d6a000c2a88c1b001a015c04e81d5028608c49f7821680bb01640068e1f00ba003401590c680bb003461b8d811c4201640ed80030aa2252c0ea825300ba386c2bd80610116384c70c80bf00fe0374494847080bb00343198e1e80b30034194800d00a236cc006834710a5015e00680ff1c4101460068c81068e387a001c94b0006029444788f5001a131c04540039296306c04b819d183601440e583d51296003400d888f086e23d402b80031b02364c6c6809d03aa1a9c7e440039296006c44788f5001a0cac02b8051000623ec4b380510006015c47d872313ba086a02bc00d1296006c44788f5145e02644b4405182da02644a580a5145e306cac8888f11ea00344b44043908a0824075403f852600f627688368077124c2c24033800205b2018d65f058900b6514858080530a84b0a4009918220bc0d4400582020b7a000c08b00120aec01682b100021cec0ad800d003600140148153081600c401981cb02d64e4407685690256175c10840338012102c39d840514ad00be6248c3118821bbc61d4029800a00b4000800d0e76006c014857f145e2f24a5b85d7005d00a600482b10e76006c019400580120ac439d801b00660024158856f281a00a4000873b07a20014327803b2c3200f447a938f0d0a52dc040403da81a03ca01dc001001a1cec0188685065500c6006806e800b00043ba83d100120ac42b7940d05761cec0ad87370e6213dc27a8015003a02bc37489c10996086c07987c90d7604a407d803b080a0012016c00100120aec158802901a619b439b93970e76056c006802d043600c40e5958d2cca0d24a534031aaa21cec4fa840b14a900b600482b100361e3439d80331d3100a600d873b001a002439b82b1005200cc0a48031005a15a2019c1532b1a03ca018c021027a05440a484050ede295a014c73b0816529a004c73b02b600a43e4800903560004006801b006200cc2ec85d7007a00fc19585690c9e054c35d8307016500fe0048001001a1cec0ad80290f9206ac01880330bb2006c01e832b0ad2054c0fd93df011e034c1638899097100f600680330e6e1cec0109619032e0acc043803d1c92185c01280de807b008448b89d10ede01ca019c73b294e38dc4e882e280631cdc39d801b0e62008402e80db0bb658b408b86992c56096ca53863f0ca6059c023818b007a044a004c0290f92000400687370e76006c0188033001200fc02e84b1008615bca0680f303f60524002404384b6011c00684b9034a210c09e814905360cac0fd89f4807f00cc06a87370e76006c39880210be22c049b782bd032e004c00a832b0ad2054c0fd869127be1a149cf94eb1066187c27b829105320b4c236833680131cdc9cb80090be100c6006803100671cec39894a71c6e0b8c7b0898d1b5500c639880290f92008439d815b01d606140009675001a035439b801b052616c42f3803102a607ec35d869127be1a14047803301ae523c18383d1000a05c4354883c8067034c7ff84b90f2a06044eb8a41021228fc0198179070229c2019c1d504ce03244e886a9063100c639d800d006241441954031805215fc00096750e7601cc03e958c8053000439d800d01aa1cdc00d8a2f056a23dc47488f5005200be1e9832a805300344828e370bb6175c014866d074d00a60068bc912d201cc36383c480131cdc9cb805d00c6096a000c02f296e16c49b780310e6e534458080d50e76006c3988293004253cc01f882d005200041588405001a0cac47a86c1040e4e4452b4005a81a295a000c4b1001a0e8ca5a8749000a010c12a895912620004006825512ae262c4ac89310011000684e91a1226605fc00040098066002486c916f02fa000600080828067210c028902f2096060401940519086060c9c38d0707dd010e91c9063241603149c34005801a1ecc021805104aa256449880570a4a063c17e86830009015e02b8005038a1a0c89a8d2d108645c202bc181154101464bf8051247641948828f9b24190146292910721ee21dc1554043801a1ecc02f80650086149402890dc808743bc7cd91a2807f00bca5b8b0129e64dbc00985dd001a1cec00d832b0ad2054c74c80e4805f003406a873b00360a4c01782bb056201640218393080a102c1bd8085063a032c02b803f2c2a16c44ac8931054e0014097817f0145021600680ab1372034c7e187d480b3)))) (q (q (ReplayFast.packedGroup 6 0x18e424e8e52805700c472980051c9a00ac9ed4031800a39340158ce52c062c82002c003033a013400281d5006a10c470e804700a2394c02b8dfd07b2221c0188ce480af0144729800503aa000c2188035033a014e418957f110d014600281d5000610c470e8047006a06741f3805107b633946fe827d019e166a01ac00307aa011c1a84005988a06e402686b5033a18d46728053110e01a40028e53006a00c637a848f016d001635a888700d23874023804d000620fc1ed8dfd0292001451389192afa27b49be8031160235442c28a890cdd014e31a8ce5009a000c27684112c16237421e94f300ea07fc71540518902221a023c04700a22c7c0ea4051800e37b472a4047a846011c026c6271c7d011e35a863519ca0ed44b1843d06e9011602c80bd1c5500f606981e48067099c31c80328077102c00140198ab20062014c00d005100161ff8004803319d40d140178e0e09ea009c06d0b2e0aa2004c151001200ec0018019002a004c0008c9712da04d4318806480130144001803b000200240318627192d0026001804700a6000415e803b00aa004c443827d00120134295821b007a031a004c003008e014c000803b0026006415e88870e46067400b805701e2536c026873911e2011403580c7101a002410c84ef1451015e00180010b0101360018001007625b431c814500c900ee0a2815100e600ec0068057068209b201dc04700a6000c03982bd0e4600040ce8055009a006400a8013052201e439c88f3116257a4103937f2b4206f403b8129101a00243b1854f0076029a03cc07309260054006801900261dc203bc70514721174b094073880a000a038c00d0a2501be4788739025a2032036c2fb011501ae10a884e80d3000c202805f8006017c0318003081618dc032c00d25c63392031c00d12410186206840b001a017c03085c70ae218dc4ad4061801a10342058765294d017e206896c80bb1c1c00f4059817e03040ea40318e0a007a008c897111a00c43828010806300c43e280590b0d00c644e8ab10062540c44b888d02de1c14451802703760704417875704b20c9a018c70511462274018868b0d22225c44e8ab10cee006c2c38283064d01663489503114650cc44e8089018e006c3ce85a701c2325a02bc4930aed01160ce81bd054500fe37086d9003d00460b7801e801f003c02b8010801f016438489c10032015c022858711e212b439986470dd2017400780130b02017c355884f007e2354004948f0e5a0a4202fc7090de6011202ec709138200642d1400f80ae597c007405980ae1c2425680450b0e270400c86d50bfa53d2022c04500af1c24028801d0e8a565c4698ac480a310340014045acbe1c24b148fc4807f161c2c0960511e2536c4188320807b3ce407a88ae80670ebc2ae402f83220c8a00fc74300021cf200ec001000500465808032800b008436b86e1035d000e001803d0022003492480050f660fac008800d06964e12008c0050f660a940018493286223e40068d91003a364c0088cbb003e361c3f9838d005e0e2c02f402f800600340938c1d03a9007e0068011197600746c980051b22236c0019431087a23e43d98c19044a4f7c0ea8e9f0d0a022c28080c313fa362a00ed18f000500160018005001a363c8288cbb0ebe000c204800d000a000c04d8d8e800b000c0028459000600fc0068005003a394ca18801f2c1600344b8401f8006101c0068005003a000c01f943103f90076001822700390016001800d000a07546e18003001a00140ea801f001a00fc729840719ca307447c93a2803f003400281d50aae000a002c005000623dc828803f001a02342a8801d04765694ab386c1294e1a140458691005e0cc46f8401d80060034828803f06550016001803f001a0fac0028ce5285a00467208002800b00346228003007e01ec00886c5000a3932008c00d188a0ccc001819d003a4dfc1919467003e124ca1889a1051238d406e8010803f05d400681fc803b05d4001800d01b207f4008c00d1c160684a18843d0aa20034622821f011602fc0818925127635fcb074005801a3e32001c04500ae5794001894b0f8a0014008848f02da106400f801d033a1f349ae8c1b00a257546d4804080af067460d80030022001421b894b00421ee4074940d0f8a1934aea886108c2015c0664051814201440cf816c80af03ac071872310c256aa022c19d000a10dc60d8045050e0084008894b000657540758d1301421f1402b80990122296405d82ff008e075c0ed835901ce01a42d74057800a067421b8c1b028e01140b680790252217c008894b0006575405087c5000e022c06980570af63a6427a812a80af0014003819d1836051c0228079129605740858011000657542bf94db01e22c3ca1081c8808b0044aea87b9040e252c60d958d00060044002819d2b56057441d800d0afe3d749d74011800a10dc4a58c1b004206740ee85ff00d605b42cc8881016d0016001894b183600840ce801111de01140ed80570e5e016400289c70132024453d8a5928f2093c10a822d04d6085a02cc03507ee166202bc19d183601440b6894b002200841fb800480a329ec1ab40458022252c4778045001a189c036808b0b62003403b8615290600ac3508071187e0d1c6c4400591de1cd439780a9138e02543b08004808b003402286271c35) (q (ReplayFast.packedGroup 5 0x562c05a801b28fa019200dc1cd0012065a00bd3c100150056b44800b80060a4c0ce800d24a2005c91080230616563418f8323040e084c07680ad002a006c00582bb033642dc02d803710421c6c74c92fc802b563418580212442494414992bf057a41f497e825d12c225744bc8951005246e400480150c964a2c1af930c8047000c00b8021001a0004002819d110e008c15e84931e0e009c015863300e100aeaf484ed11e61ccc1028207021e010c9bd8fcc804f00340018001000a005c443802309263c1c95f848124420a4c989870104ae255c4c588430c6a0fba011c00300022b1200bc001056e0ae43858023002e35dc9884023a16e49440ce9271063e0c3401380b9257e0034002814f110e008c24989c50aae3344783898303aa582c03384591bc5009e00687ed2291005e1568767002e0ae415682b70002013c01388870aae024a013d2bf033a00bc887814f0862008c03240178ade029a00ac115049a0a140a6400f8b021f72005c01d2aae212c00588191125002e1c6801d00161014007884b0e0e007c00a87211da200cc020400f90960e340138017001e00aa00bc707003e1c7401f80170bc609e2015c00d10961c1c00f8721065627fc2b44015803a212c00385bd0e8a1c1c00f871d0e421c7c01f8393071a006c01594d1002a08d4b408693034e3b0456f8d74802b001c75d802d0b0e0052016c905149100ae202838d00c1008e85b817d2371006e00d802b0046017a015c705148e00aca188d7705461e24475956480571e2447588a3148e1af2011c40500450096075884900b9006605680b50a9d00561be804901150046276823707ad00160028e4d0022000c1f98493110e005472980051c9a004400183f3092600646728919245d006600183f3033a27cc44380e9152a09f404381690c31005600880051c9a000c0ce950b0802014a008c01100763394001840d069d00466fe80051c9a000c0ce84931c3a00ac0ea822100623394443801107b6394caf888f1016e1354333827f05020a8c035802d1caa0054247964c802b0afc0108125026a15d41688e0a8023001472684930062221c6228ce50056075400a8e3f004a049401a80450d0e00447258e2b01a6006471a94db18ca179425c4045800a393401584930062311444381d519ca005471f8025291600d2016c493110e57c4098882f0d0e00b201ac12503aa001472684931c3a39542828681186a26944a0804503a5009601581d5006233940028e4d0926221c00a8e3f13a218547234015800a39342498e1d0006067401080df01ce00540128e55115630d415f82d1133e109c70540319642001472686231c8e) (ReplayFast.packedGroup 4 0x132400c80068017002c1148003000227c4443400b800600041518887033a0c8c159819705160504004827f0502092c005800f0e7208543558015003658dc3ef80132c02008c2ed86a28037000c0ce8001110e0a8c19182b3032e00240078281042a1aac00a800b0041003e0018001110e067419182810566065c00582a3028209fc15689f3003e5984012821b01a2006c19b80190b0e003c2364025800600044b696371ec218cc03140158472009c16a8024801700540054007a692160c00384a7043500862c3821a8037008400d4027804201ba012c0210b71008e0108156803f1c1c7e24017800600040024015881e4dbc02a804b032d001e3fb800680171c2400f4007800e4c44006800300020014045876d002a002c91b8982801700540018001110d001e00580030002022c3c493ed000e00f2005c0150006002c15880010f1200e444340158016000c15990b7002a136497e40158016000c13f82b1056609240ce8015040e4dfc00b801b2b164f0200dc2d1013d005e00a800b00060acc85b82b1257e060c0ce820726fe0afc0058003056642dc15882ad0e460004124800d00ca2fc4249823301f2338c0ea9149048248dc674899519aa0b4c01291b2802b002c001827f056642dc15892bf0002092400a8183002e06749bf80030a96))) (q (ReplayFast.packedGroup 2 0x12004c0090c720002005c01d00c5000600e8000801300744b64007803a325a000c0650006102c00040059c2e0d3461f40018006003400080050016124c276800700e218cc7834007801608dc0ce8003000e066415980b6800f000c0058493046e00040ce820d042605840b3937f06460acc0cb80090226) (q (ReplayFast.packedGroup 1 0x400684070021000e3468001081200343fd800d000223cc33b833a8003000c000840d00110006004800d002e000431786230c6a001c0058815018e) (ReplayFast.packedGroup 0 0x80730006124c00040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40281 : (runProg 6 (evenMask 217) (s40281,get4 s40281 0) p40281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h72 h86 h88 h90 h100 h102 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2992,Z6594,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z3773,Z7227,(R u15 Z741 15)⟩,⟨Z1429,(R Z4747 u72 72),Z1429,Z1429⟩,⟨Z2229,(R Z5351 u86 86),Z2229,Z2229⟩⟩,⟨⟨(R u36 Z161 36),Z3199,Z6786,(R u36 Z161 36)⟩,⟨Z950,(R Z4059 u86 86),Z7578,Z950⟩,⟨Z1606,(R Z4857 u72 72),Z1606,Z1606⟩,⟨Z2367,Z5491,Z2367,Z2367⟩⟩,⟨⟨(R u24 Z372 24),Z3323,Z6910,(R u24 Z372 24)⟩,⟨(R u24 Z1092 24),(R Z4271 u86 86),Z7740,(R u24 Z1092 24)⟩,⟨Z1926,Z4988,Z1926,Z1926⟩,⟨(R u49 Z2550 49),Z5954,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u44 Z581 44),Z3575,Z7056,(R u44 Z581 44)⟩,⟨(R u90 Z1321 90),Z4540,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5197 u86 86),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2790,Z6190,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3023 63),Z6719,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z3854,Z7250,(R u15 Z761 15)⟩,⟨Z1465,(R Z4773 u72 72),Z1465,Z1465⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5372 u86 86),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩⟩,⟨⟨(R u1 Z213 1),Z3222,Z6828,(R u1 Z213 1)⟩,⟨(R u24 Z981 24),Z4108,Z7608,(R u24 Z981 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4900 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2399 u102 102),(R Z5623 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3380,Z6962,(R u65 Z452 65)⟩,⟨(R Z1179 u88 88),(R Z4308 u86 86),Z7769,(R Z1179 u88 88)⟩,⟨Z1942,Z5047,Z1942,Z1942⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5996,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z621 15),Z3615,Z7114,(R u15 Z621 15)⟩,⟨(R u90 Z1337 90),(R Z4620 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2119,Z5218,Z2119,Z2119⟩,⟨(R u127 Z2837 127),Z6266,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3084,Z6738,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z3915,Z7322,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1503,(R (R Z4794 u72 72) u86 86),Z1503,Z1503⟩,⟨Z2303,(R Z5401 u86 86),Z2303,Z2303⟩⟩,⟨⟨Z263,(R u127 Z3253 127),Z6848,Z263⟩,⟨Z1025,(R Z4156 u102 102),Z7646,Z1025⟩,⟨Z1791,Z4925,Z1791,Z1791⟩,⟨(R Z2503 u108 108),Z5704,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u90 Z497 90),Z3456,Z6990,(R u90 Z497 90)⟩,⟨(R u24 Z1196 24),Z4358,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2009,(R (R Z5079 u86 86) u102 102),Z2009,Z2009⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6057,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z683,Z3668,Z7136,Z683⟩,⟨Z1375,Z4678,Z1375,Z1375⟩,⟨Z2146,Z5267,Z2146,Z2146⟩,⟨(R u116 Z2891 116),Z6410,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩⟩,⟨⟨⟨Z113,(R u127 Z3154 127),Z6757,Z113⟩,⟨(R u90 Z905 90),(R Z4018 u72 72),Z7424,(R u90 Z905 90)⟩,⟨(R u90 Z1533 90),(R Z4812 u72 72),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2344,Z5441,Z2344,Z2344⟩⟩,⟨⟨(R u15 Z315 15),(R u63 Z3272 63),Z6888,(R u15 Z315 15)⟩,⟨Z1075,Z4212,Z7691,Z1075⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z4947 u86 86),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2530 113),(R Z5797 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3503,Z7014,(R u79 Z539 79)⟩,⟨(R Z1260 u26 26),Z4488,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2038,Z5134,Z2038,Z2038⟩,⟨(R u113 Z2744 113),Z6110,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z708,Z3733,Z7181,Z708⟩,⟨Z1404,Z4720,Z1404,Z1404⟩,⟨Z2172,(R Z5314 u86 86),Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6486,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z2998 90),Z6626,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z3814,Z7231,(R u79 Z745 79)⟩,⟨(R u90 Z1433 90),(R Z4751 u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2236 u108 108),(R Z5359 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3208,Z6808,(R Z188 u72 72)⟩,⟨Z964,Z4072,Z7589,Z964⟩,⟨Z1645,(R (R Z4873 u72 72) u102 102),Z1645,Z1645⟩,⟨Z2378,Z5506,Z2378,Z2378⟩⟩,⟨⟨(R u1 Z415 1),Z3327,Z6921,(R u1 Z415 1)⟩,⟨Z1096,(R Z4286 u86 86),Z7746,Z1096⟩,⟨Z1930,(R Z5003 u102 102),Z1930,Z1930⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5960,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z599,Z3582,Z7070,Z599⟩,⟨(R u90 Z1325 90),Z4548,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2083,(R Z5202 u86 86),Z2083,Z2083⟩,⟨(R (R Z2803 u86 86) u102 102),Z6206,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3037 63),Z6723,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z3873,Z7258,(R u15 Z765 15)⟩,⟨Z1478,(R Z4780 u72 72),Z1478,Z1478⟩,⟨(R u44 Z2254 44),(R (R Z5386 u86 86) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3226,Z6832,(R u65 Z226 65)⟩,⟨Z998,Z4120,Z7617,Z998⟩,⟨(R u36 Z1723 36),(R Z4905 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5650,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3399,Z6971,(R Z480 u26 26)⟩,⟨(R u24 Z1184 24),Z4322,Z7799,(R u24 Z1184 24)⟩,⟨Z1946,Z5053,Z1946,Z1946⟩,⟨(R u113 Z2634 113),Z6014,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3620,Z7119,(R u79 Z646 79)⟩,⟨Z1341,Z4636,Z1341,Z1341⟩,⟨Z2131,Z5236,Z2131,Z2131⟩,⟨(R u127 Z2847 127),Z6290,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z3108 116),Z6742,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z3982 u72 72),Z7342,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1510,(R (R Z4798 u72 72) u86 86),Z1510,Z1510⟩,⟨Z2318,(R Z5406 u86 86),Z2318,Z2318⟩⟩,⟨⟨Z272,(R u127 Z3259 127),Z6856,Z272⟩,⟨Z1044,Z4172,Z7653,Z1044⟩,⟨(R Z1813 u100 100),Z4933,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2510 49),Z5729,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3463,Z6994,(R u90 Z501 90)⟩,⟨(R u24 Z1200 24),Z4366,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2025,(R Z5083 u86 86),Z2025,Z2025⟩,⟨Z2700,Z6065,Z2700,Z2700⟩⟩,⟨⟨Z691,Z3680,Z7150,Z691⟩,⟨Z1387,Z4686,Z1387,Z1387⟩,⟨(R u44 Z2150 44),(R Z5284 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u116 Z2902 116),Z6422,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3165 127),Z6764,(R u65 Z118 65)⟩,⟨Z925,(R Z4032 u72 72),Z7435,Z925⟩,⟨Z1542,(R Z4835 u72 72),Z1542,Z1542⟩,⟨Z2349,(R Z5455 u102 102),Z2349,Z2349⟩⟩,⟨⟨(R u79 Z340 79),(R u127 Z3292 127),Z6893,(R u79 Z340 79)⟩,⟨(R u24 Z1080 24),Z4236,Z7697,(R u24 Z1080 24)⟩,⟨Z1881,(R Z4951 u86 86),Z1881,Z1881⟩,⟨(R u113 Z2534 113),Z5841,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3521,Z7025,(R u79 Z550 79)⟩,⟨(R u90 Z1267 90),Z4500,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2042 36),Z5144,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2755,Z6130,Z2755,Z2755⟩⟩,⟨⟨Z714,Z3741,Z7190,Z714⟩,⟨Z1414,Z4728,Z1414,Z1414⟩,⟨Z2182,(R Z5320 u86 86),Z2182,Z2182⟩,⟨(R u113 Z2955 113),Z6526,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3005,Z6670,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z3829,Z7238,(R u79 Z749 79)⟩,⟨Z1437,(R Z4764 u72 72),Z1437,Z1437⟩,⟨Z2241,(R (R Z5364 u86 86) u102 102),Z2241,Z2241⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3213,Z6816,(R (R Z192 u72 72) u100 100)⟩,⟨Z969,(R Z4086 u102 102),Z7595,Z969⟩,⟨(R Z1656 u88 88),(R Z4880 u72 72),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2386,(R Z5589 u102 102),Z2386,Z2386⟩⟩,⟨⟨(R u65 Z434 65),Z3351,Z6935,(R u65 Z434 65)⟩,⟨Z1141,(R Z4298 u86 86),Z7752,Z1141⟩,⟨Z1934,Z5011,Z1934,Z1934⟩,⟨(R u113 Z2574 113),Z5970,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z612,Z3593,Z7081,Z612⟩,⟨(R u90 Z1329 90),(R Z4592 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2107,(R Z5206 u86 86),Z2107,Z2107⟩,⟨(R u63 Z2808 63),Z6230,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3051 127),Z6729,Z35⟩,⟨(R u79 Z785 79),Z3879,Z7270,(R u79 Z785 79)⟩,⟨Z1493,(R (R Z4784 u72 72) u86 86),Z1493,Z1493⟩,⟨(R u44 Z2258 44),(R Z5390 u86 86),(R u44 Z2258 44),(R u44 Z2258 44)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z3232 63),Z6838,(R u65 Z237 65)⟩,⟨(R u116 Z1005 116),(R Z4128 u86 86),Z7633,(R u116 Z1005 116)⟩,⟨(R (R Z1761 u100 100) u102 102),Z4915,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3418,Z6975,(R Z485 u26 26)⟩,⟨(R u24 Z1188 24),Z4340,Z7817,(R u24 Z1188 24)⟩,⟨Z1989,Z5058,Z1989,Z1989⟩,⟨(R u116 Z2680 116),Z6027,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u79 Z657 79),Z3639,Z7126,(R u79 Z657 79)⟩,⟨Z1355,Z4648,Z1355,Z1355⟩,⟨Z2136,Z5251,Z2136,Z2136⟩,⟨Z2855,Z6310,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3124,Z6748,(R u65 Z68 65)⟩,⟨Z876,(R Z3990 u72 72),Z7355,Z876⟩,⟨Z1520,(R (R Z4804 u72 72) u102 102),Z1520,Z1520⟩,⟨Z2327,(R Z5414 u86 86),Z2327,Z2327⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3264,Z6868,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1063,Z4182,Z7665,Z1063⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z4937 u86 86),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2515 49),Z5737,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3488,Z7000,(R u90 Z505 90)⟩,⟨(R u24 Z1204 24),Z4448,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2030,Z5090,Z2030,Z2030⟩,⟨(R u49 Z2719 49),Z6078,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z695,Z3688,Z7161,Z695⟩,⟨Z1392,Z4698,Z1392,Z1392⟩,⟨Z2154,Z5294,Z2154,Z2154⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3182,Z6772,(R u65 Z129 65)⟩,⟨Z936,(R Z4040 u72 72),Z7446,Z936⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4847 u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2354,Z5459,Z2354,Z2354⟩⟩,⟨⟨(R u79 Z346 79),(R u127 Z3296 127),Z6900,(R u79 Z346 79)⟩,⟨Z1084,Z4248,Z7708,Z1084⟩,⟨Z1912,(R Z4957 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2538 113),Z5858,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3547,Z7036,(R u79 Z557 79)⟩,⟨Z1280,(R Z4520 u102 102),Z1280,Z1280⟩,⟨Z2046,Z5172,Z2046,Z2046⟩,⟨Z2769,Z6146,Z2769,Z2769⟩⟩,⟨⟨Z718,Z3761,Z7195,Z718⟩,⟨(R u90 Z1421 90),(R (R Z4735 u72 72) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2186 u108 108),(R Z5325 u86 86),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6538,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z3010 90),Z6713,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z3845,Z7246,(R u79 Z757 79)⟩,⟨Z1445,(R (R Z4768 u72 72) u86 86),Z1445,Z1445⟩,⟨(R u44 Z2246 44),(R Z5368 u86 86),(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3218,Z6821,(R u1 Z200 1)⟩,⟨Z973,Z4098,Z7601,Z973⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4890 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2395 u102 102),Z5601,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3366,Z6942,(R u65 Z446 65)⟩,⟨Z1171,(R Z4304 u86 86),Z7758,Z1171⟩,⟨Z1938,Z5039,Z1938,Z1938⟩,⟨(R u49 Z2607 49),Z5986,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z616 u108 108),Z3601,Z7099,(R Z616 u108 108)⟩,⟨(R u90 Z1333 90),(R Z4604 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2112,(R Z5213 u102 102),Z2112,Z2112⟩,⟨(R u63 Z2821 63),Z6250,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3062 127),Z6733,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z3883,Z7289,(R u79 Z791 79)⟩,⟨Z1497,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5397 u86 86),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩⟩,⟨⟨Z247,(R u127 Z3248 127),Z6842,Z247⟩,⟨(R u116 Z1012 116),Z4140,Z7641,(R u116 Z1012 116)⟩,⟨(R u36 Z1771 36),Z4920,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2494,Z5691,Z2494,Z2494⟩⟩,⟨⟨(R u90 Z491 90),Z3451,Z6983,(R u90 Z491 90)⟩,⟨(R u24 Z1192 24),Z4348,Z7842,(R u24 Z1192 24)⟩,⟨Z2002,Z5072,Z2002,Z2002⟩,⟨(R u116 Z2688 116),Z6038,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z671,Z3649,Z7130,Z671⟩,⟨Z1367,Z4664,Z1367,Z1367⟩,⟨(R u44 Z2140 44),Z5261,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u24 Z2875 24),Z6342,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3140 63),Z6753,Z88⟩,⟨Z887,(R Z4004 u72 72),Z7412,Z887⟩,⟨(R u90 Z1527 90),(R Z4808 u72 72),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2338,Z5432,Z2338,Z2338⟩⟩,⟨⟨Z300,(R u63 Z3268 63),Z6880,Z300⟩,⟨(R Z1070 u86 86),Z4194,Z7683,(R Z1070 u86 86)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z4943 u86 86) u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2526 113),Z5750,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3495,Z7007,(R u15 Z518 15)⟩,⟨Z1247,Z4464,Z1247,Z1247⟩,⟨Z2034,(R Z5118 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2733 113),Z6095,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z704,Z3704,Z7172,Z704⟩,⟨Z1400,Z4710,Z1400,Z1400⟩,⟨Z2168,Z5307,Z2168,Z2168⟩,⟨(R u49 Z2930 49),Z6462,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3195,Z6782,(R u36 Z154 36)⟩,⟨Z940,Z4050,Z7567,Z940⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4853 u72 72),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2362,Z5463,Z2362,Z2362⟩⟩,⟨⟨(R u24 Z365 24),(R u127 Z3300 127),Z6906,(R u24 Z365 24)⟩,⟨(R u24 Z1088 24),(R Z4264 u86 86),Z7728,(R u24 Z1088 24)⟩,⟨(R Z1920 u102 102),Z4965,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2546 49),Z5895,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3559,Z7043,(R u44 Z569 44)⟩,⟨(R u90 Z1317 90),Z4530,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2050,Z5192,Z2050,Z2050⟩,⟨Z2777,Z6170,Z2777,Z2777⟩⟩,⟨⟨Z722,Z3765,Z7219,Z722⟩,⟨Z1425,(R Z4740 u72 72),Z1425,Z1425⟩,⟨(R u44 Z2191 44),(R Z5345 u86 86),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2988 u26 26),Z6562,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2994,Z6598,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z3774,Z7228,(R u79 Z742 79)⟩,⟨Z1430,(R Z4748 u72 72),Z1430,Z1430⟩,⟨Z2230,(R Z5352 u86 86),Z2230,Z2230⟩⟩,⟨⟨Z162,Z3200,Z6791,Z162⟩,⟨Z952,(R Z4060 u86 86),Z7582,Z952⟩,⟨(R u24 Z1617 24),(R Z4858 u72 72),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2368,Z5503,Z2368,Z2368⟩⟩,⟨⟨Z375,Z3324,Z6913,Z375⟩,⟨Z1093,(R Z4272 u86 86),Z7741,Z1093⟩,⟨Z1927,Z4989,Z1927,Z1927⟩,⟨(R u49 Z2551 49),Z5957,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u44 Z585 44),Z3577,Z7058,(R u44 Z585 44)⟩,⟨(R u90 Z1322 90),Z4542,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5199 u86 86) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2800 u102 102),Z6194,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3025 63),Z6720,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z3861,Z7253,(R u15 Z762 15)⟩,⟨Z1468,(R (R Z4775 u72 72) u102 102),Z1468,Z1468⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z5382 u86 86) u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩⟩,⟨⟨Z218,Z3223,Z6829,Z218⟩,⟨(R u24 Z982 24),Z4112,Z7611,(R u24 Z982 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4901 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2400 u102 102),Z5636,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z455,Z3392,Z6965,Z455⟩,⟨(R Z1180 u88 88),(R Z4310 u86 86),Z7774,(R Z1180 u88 88)⟩,⟨Z1943,Z5050,Z1943,Z1943⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5998,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z622 15),Z3616,Z7116,(R u15 Z622 15)⟩,⟨(R u90 Z1338 90),Z4624,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2121,Z5219,Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6270,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u44 Z3087 44),Z6739,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z3976 u72 72),Z7331,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1504,(R (R Z4795 u72 72) u86 86),Z1504,Z1504⟩,⟨Z2304,(R Z5402 u86 86),Z2304,Z2304⟩⟩,⟨⟨Z267,(R u127 Z3254 127),Z6849,Z267⟩,⟨Z1031,Z4160,Z7648,Z1031⟩,⟨Z1808,Z4926,Z1808,Z1808⟩,⟨Z2504,(R Z5721 u102 102),Z2504,Z2504⟩⟩,⟨⟨Z498,Z3458,Z6991,Z498⟩,⟨(R u24 Z1197 24),Z4360,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2010,(R Z5080 u86 86),Z2010,Z2010⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6058,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z688,Z3670,Z7143,Z688⟩,⟨Z1376,Z4680,Z1376,Z1376⟩,⟨(R u44 Z2147 44),(R Z5277 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u116 Z2896 116),Z6412,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3162 127),Z6760,(R u65 Z115 65)⟩,⟨(R Z913 u86 86),(R Z4020 u72 72),Z7427,(R Z913 u86 86)⟩,⟨Z1536,(R Z4827 u72 72),Z1536,Z1536⟩,⟨Z2345,Z5443,Z2345,Z2345⟩⟩,⟨⟨(R u15 Z317 15),(R u63 Z3273 63),Z6889,(R u15 Z317 15)⟩,⟨(R u24 Z1077 24),(R Z4220 u102 102),Z7693,(R u24 Z1077 24)⟩,⟨Z1871,(R Z4948 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2531 113),(R Z5811 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3506,Z7015,(R u79 Z543 79)⟩,⟨(R u90 Z1262 90),Z4492,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2039,Z5136,Z2039,Z2039⟩,⟨(R u113 Z2745 113),Z6118,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z710,Z3735,Z7186,Z710⟩,⟨Z1411,Z4722,Z1411,Z1411⟩,⟨Z2179,(R Z5315 u86 86),Z2179,Z2179⟩,⟨(R u113 Z2947 113),Z6490,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3002,Z6630,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z3816,Z7234,(R u79 Z746 79)⟩,⟨(R u90 Z1434 90),(R (R Z4752 u72 72) u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2237 u108 108),(R Z5360 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3209,Z6809,(R (R Z189 u72 72) u100 100)⟩,⟨Z965,Z4076,Z7590,Z965⟩,⟨(R Z1653 u88 88),(R (R Z4874 u72 72) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2380,Z5507,Z2380,Z2380⟩⟩,⟨⟨(R u1 Z421 1),Z3328,Z6925,(R u1 Z421 1)⟩,⟨Z1129,(R Z4288 u86 86),Z7747,Z1129⟩,⟨Z1931,Z5008,Z1931,Z1931⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5962,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z602,Z3585,Z7071,Z602⟩,⟨(R u90 Z1326 90),Z4550,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2084,(R Z5203 u86 86),Z2084,Z2084⟩,⟨(R (R Z2804 u86 86) u102 102),Z6210,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3045 127),Z6724,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z3874,Z7263,(R u15 Z766 15)⟩,⟨Z1481,(R Z4781 u72 72),Z1481,Z1481⟩,⟨(R u44 Z2255 44),(R (R Z5387 u86 86) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3227,Z6833,(R u65 Z227 65)⟩,⟨Z999,Z4122,Z7622,Z999⟩,⟨Z1737,Z4906,Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3412,Z6972,(R Z482 u26 26)⟩,⟨(R u24 Z1185 24),Z4326,Z7801,(R u24 Z1185 24)⟩,⟨Z1948,Z5054,Z1948,Z1948⟩,⟨(R u113 Z2635 113),Z6022,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3632,Z7120,(R u79 Z647 79)⟩,⟨Z1343,Z4638,Z1343,Z1343⟩,⟨Z2133,Z5244,Z2133,Z2133⟩,⟨(R u127 Z2849 127),Z6298,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u116 Z3112 116),Z6744,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z3984 u72 72),Z7343,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1514,(R Z4800 u72 72),Z1514,Z1514⟩,⟨Z2319,(R Z5409 u86 86),Z2319,Z2319⟩⟩,⟨⟨Z273,(R u127 Z3260 127),Z6861,Z273⟩,⟨Z1045,Z4174,Z7658,Z1045⟩,⟨(R Z1814 u100 100),Z4934,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2511 49),Z5732,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3464,Z6995,(R u90 Z502 90)⟩,⟨(R u24 Z1201 24),Z4368,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2027,(R Z5084 u86 86),Z2027,Z2027⟩,⟨(R u49 Z2701 49),Z6066,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z692,Z3682,Z7151,Z692⟩,⟨Z1388,Z4688,Z1388,Z1388⟩,⟨(R u44 Z2151 44),Z5288,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2909 u88 88),Z6426,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3166 127),Z6766,(R u65 Z126 65)⟩,⟨Z926,(R Z4034 u72 72),Z7436,Z926⟩,⟨(R u90 Z1545 90),(R Z4836 u72 72),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2350,Z5456,Z2350,Z2350⟩⟩,⟨⟨(R u79 Z341 79),(R u127 Z3293 127),Z6895,(R u79 Z341 79)⟩,⟨Z1081,Z4238,Z7698,Z1081⟩,⟨Z1894,Z4953,Z1894,Z1894⟩,⟨(R u113 Z2535 113),Z5847,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3522,Z7026,(R u79 Z551 79)⟩,⟨(R u90 Z1268 90),Z4502,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2043 36),Z5145,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2756,Z6134,Z2756,Z2756⟩⟩,⟨⟨Z715,Z3756,Z7191,Z715⟩,⟨(R Z1416 u26 26),Z4732,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2183 u108 108),(R Z5321 u86 86),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2956 113),Z6530,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u90 Z3006 90),Z6694,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z3830,Z7239,(R u79 Z751 79)⟩,⟨Z1438,(R Z4765 u72 72),Z1438,Z1438⟩,⟨(R u44 Z2243 44),(R Z5365 u86 86),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3214,Z6817,(R (R Z193 u72 72) u100 100)⟩,⟨Z970,(R Z4088 u102 102),Z7596,Z970⟩,⟨(R Z1657 u88 88),(R Z4881 u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2387,Z5591,Z2387,Z2387⟩⟩,⟨⟨(R u65 Z437 65),Z3352,Z6936,(R u65 Z437 65)⟩,⟨Z1142,(R Z4300 u86 86),Z7753,Z1142⟩,⟨Z1935,(R Z5027 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2575 113),Z5978,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3595,Z7096,(R Z613 u108 108)⟩,⟨(R u90 Z1330 90),(R Z4596 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2108,(R Z5207 u86 86),Z2108,Z2108⟩,⟨(R u63 Z2811 63),Z6234,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3056 127),Z6730,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z3880,Z7276,(R u79 Z787 79)⟩,⟨Z1494,(R (R Z4786 u72 72) u86 86),Z1494,Z1494⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5393 u86 86),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z3234 63),Z6839,(R u65 Z238 65)⟩,⟨(R u116 Z1006 116),Z4130,Z7635,(R u116 Z1006 116)⟩,⟨(R Z1763 u102 102),Z4916,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5661,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z486,Z3420,Z6978,Z486⟩,⟨(R u24 Z1189 24),Z4342,Z7828,(R u24 Z1189 24)⟩,⟨Z1998,Z5062,Z1998,Z1998⟩,⟨(R u116 Z2682 116),Z6028,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u79 Z658 79),Z3641,Z7127,(R u79 Z658 79)⟩,⟨Z1356,Z4652,Z1356,Z1356⟩,⟨(R u44 Z2137 44),Z5255,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2859,Z6318,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3126 63),Z6749,(R u65 Z69 65)⟩,⟨Z877,(R Z3992 u72 72),Z7360,Z877⟩,⟨(R Z1522 u26 26),(R Z4805 u72 72),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2328,(R Z5415 u86 86),Z2328,Z2328⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R u63 Z3265 63),Z6872,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1064,Z4184,Z7666,Z1064⟩,⟨(R u36 Z1822 36),(R Z4939 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2518 49),Z5741,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z507,Z3489,Z7001,Z507⟩,⟨(R u24 Z1205 24),Z4456,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u36 Z2031 36),Z5091,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2727 113),Z6086,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z696,Z3697,Z7162,Z696⟩,⟨Z1393,Z4700,Z1393,Z1393⟩,⟨Z2155,Z5296,Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6450,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3188,Z6778,(R u65 Z130 65)⟩,⟨Z937,(R Z4044 u72 72),Z7451,Z937⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4850 u72 72) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,Z5460,Z2356,Z2356⟩⟩,⟨⟨(R Z349 u72 72),(R u127 Z3297 127),Z6901,(R Z349 u72 72)⟩,⟨Z1085,Z4252,Z7710,Z1085⟩,⟨Z1913,Z4958,Z1913,Z1913⟩,⟨(R u113 Z2539 113),Z5869,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z562,Z3553,Z7038,Z562⟩,⟨Z1287,Z4524,Z1287,Z1287⟩,⟨(R u36 Z2047 36),Z5176,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2773,Z6154,Z2773,Z2773⟩⟩,⟨⟨Z719,Z3762,Z7200,Z719⟩,⟨(R u90 Z1422 90),(R Z4736 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2187,(R Z5326 u86 86),Z2187,Z2187⟩,⟨Z2977,Z6544,Z2977,Z2977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3012,Z6714,(R u65 Z23 65)⟩,⟨Z758,Z3847,Z7247,Z758⟩,⟨Z1447,(R Z4769 u72 72),Z1447,Z1447⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5369 u86 86),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3219,Z6822,(R u1 Z201 1)⟩,⟨(R u24 Z975 24),Z4100,Z7604,(R u24 Z975 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2396 u102 102),Z5605,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3372,Z6944,(R u65 Z447 65)⟩,⟨Z1174,(R Z4305 u86 86),Z7764,Z1174⟩,⟨Z1939,Z5040,Z1939,Z1939⟩,⟨(R u49 Z2610 49),Z5987,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z617 u108 108),Z3602,Z7100,(R Z617 u108 108)⟩,⟨(R u90 Z1334 90),(R Z4608 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2113,Z5214,Z2113,Z2113⟩,⟨(R u63 Z2824 63),Z6254,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3063 127),Z6735,(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z3884,Z7292,(R u79 Z794 79)⟩,⟨Z1499,(R (R Z4791 u72 72) u86 86),Z1499,Z1499⟩,⟨(R u44 Z2265 44),(R Z5398 u86 86),(R u44 Z2265 44),(R u44 Z2265 44)⟩⟩,⟨⟨Z256,(R u127 Z3249 127),Z6844,Z256⟩,⟨(R u116 Z1016 116),Z4142,Z7643,(R u116 Z1016 116)⟩,⟨(R u36 Z1772 36),(R Z4921 u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2495,Z5692,Z2495,Z2495⟩⟩,⟨⟨Z492,Z3452,Z6984,Z492⟩,⟨(R u24 Z1193 24),Z4352,Z7851,(R u24 Z1193 24)⟩,⟨Z2004,(R Z5073 u86 86),Z2004,Z2004⟩,⟨(R u116 Z2691 116),Z6042,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z676,Z3651,Z7131,Z676⟩,⟨Z1369,Z4668,Z1369,Z1369⟩,⟨Z2141,Z5264,Z2141,Z2141⟩,⟨(R Z2880 u52 52),Z6346,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3151 127),Z6754,(R u1 Z91 1)⟩,⟨(R Z888 u26 26),(R Z4006 u72 72),Z7413,(R Z888 u26 26)⟩,⟨Z1529,(R Z4809 u72 72),Z1529,Z1529⟩,⟨Z2339,Z5436,Z2339,Z2339⟩⟩,⟨⟨(R u15 Z308 15),(R u63 Z3269 63),Z6883,(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),Z4204,Z7688,(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z4944 u86 86),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2527 113),Z5751,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3496,Z7009,(R u15 Z519 15)⟩,⟨Z1248,Z4470,Z1248,Z1248⟩,⟨(R u36 Z2035 36),Z5120,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2738 113),Z6098,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z705,Z3706,Z7173,Z705⟩,⟨Z1401,Z4712,Z1401,Z1401⟩,⟨Z2169,Z5308,Z2169,Z2169⟩,⟨(R u49 Z2932 49),Z6466,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨Z158,Z3196,Z6783,Z158⟩,⟨Z941,Z4052,Z7568,Z941⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4854 u72 72),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2363,(R Z5479 u102 102),Z2363,Z2363⟩⟩,⟨⟨Z366,Z3316,Z6907,Z366⟩,⟨(R u24 Z1089 24),(R Z4266 u86 86),Z7733,(R u24 Z1089 24)⟩,⟨(R Z1922 u102 102),Z4979,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2547 49),Z5915,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z576,Z3560,Z7051,Z576⟩,⟨(R u90 Z1318 90),Z4532,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2064,(R Z5193 u86 86),Z2064,Z2064⟩,⟨Z2778,Z6174,Z2778,Z2778⟩⟩,⟨⟨Z723,Z3767,Z7220,Z723⟩,⟨Z1426,(R (R Z4742 u72 72) u102 102),Z1426,Z1426⟩,⟨(R u44 Z2192 44),(R Z5348 u86 86),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2989 u26 26),Z6566,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z2995 90),Z6614,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z3810,Z7229,(R u79 Z743 79)⟩,⟨(R u90 Z1431 90),(R Z4749 u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2231,(R (R Z5354 u86 86) u102 102),Z2231,Z2231⟩⟩,⟨⟨Z175,Z3201,Z6792,Z175⟩,⟨Z960,Z4062,Z7587,Z960⟩,⟨Z1629,(R (R Z4868 u72 72) u102 102),Z1629,Z1629⟩,⟨Z2375,Z5504,Z2375,Z2375⟩⟩,⟨⟨Z406,Z3325,Z6915,Z406⟩,⟨Z1094,(R (R Z4280 u86 86) u102 102),Z7742,Z1094⟩,⟨Z1928,Z4991,Z1928,Z1928⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5958,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z586,Z3578,Z7067,Z586⟩,⟨(R u90 Z1323 90),Z4544,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5200 u86 86),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z2801 u86 86),Z6198,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3035 63),Z6721,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z3866,Z7255,(R u15 Z763 15)⟩,⟨Z1470,(R Z4776 u72 72),Z1470,Z1470⟩,⟨(R u44 Z2252 44),(R (R Z5383 u86 86) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3224,Z6830,(R u65 Z221 65)⟩,⟨Z984,Z4114,Z7612,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4902 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5637,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z459,Z3393,Z6969,Z459⟩,⟨Z1181,(R Z4312 u86 86),Z7780,Z1181⟩,⟨Z1944,Z5051,Z1944,Z1944⟩,⟨(R u113 Z2632 113),Z6004,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3618,Z7117,(R u15 Z634 15)⟩,⟨(R u90 Z1339 90),Z4628,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2122,Z5220,Z2122,Z2122⟩,⟨(R u127 Z2841 127),Z6278,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u116 Z3099 116),Z6740,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z3978 u72 72),Z7332,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1508,(R (R Z4796 u72 72) u86 86),Z1508,Z1508⟩,⟨Z2316,(R Z5404 u86 86),Z2316,Z2316⟩⟩,⟨⟨Z270,(R u127 Z3256 127),Z6854,Z270⟩,⟨Z1032,Z4164,Z7650,Z1032⟩,⟨Z1809,Z4930,Z1809,Z1809⟩,⟨(R Z2505 u108 108),(R Z5722 u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u90 Z499 90),Z3460,Z6992,(R u90 Z499 90)⟩,⟨(R u24 Z1198 24),Z4362,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2015,(R Z5081 u86 86),Z2015,Z2015⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6059,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z689,Z3671,Z7144,Z689⟩,⟨Z1381,Z4682,Z1381,Z1381⟩,⟨(R u44 Z2148 44),(R Z5281 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u116 Z2897 116),Z6414,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3163 127),Z6762,(R u65 Z116 65)⟩,⟨Z917,(R Z4024 u72 72),Z7432,Z917⟩,⟨(R u90 Z1538 90),(R Z4831 u72 72),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2347,Z5447,Z2347,Z2347⟩⟩,⟨⟨(R u15 Z318 15),(R u63 Z3274 63),Z6890,(R u15 Z318 15)⟩,⟨(R u24 Z1078 24),Z4224,Z7695,(R u24 Z1078 24)⟩,⟨Z1873,(R Z4949 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2532 113),Z5833,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3517,Z7018,(R u79 Z544 79)⟩,⟨(R u90 Z1264 90),Z4496,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2040,Z5137,Z2040,Z2040⟩,⟨Z2750,Z6122,Z2750,Z2750⟩⟩,⟨⟨Z711,Z3738,Z7187,Z711⟩,⟨Z1412,Z4724,Z1412,Z1412⟩,⟨Z2180,(R Z5316 u86 86),Z2180,Z2180⟩,⟨(R u113 Z2952 113),Z6494,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3003,Z6638,(R u1 Z14 1)⟩,⟨(R u79 Z747 79),Z3817,Z7236,(R u79 Z747 79)⟩,⟨(R u90 Z1435 90),(R Z4753 u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2238 u108 108),(R Z5361 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3211,Z6812,(R (R Z190 u72 72) u100 100)⟩,⟨Z966,Z4078,Z7591,Z966⟩,⟨(R Z1654 u88 88),(R (R Z4875 u72 72) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2381,Z5508,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z424 1),Z3342,Z6930,(R u1 Z424 1)⟩,⟨(R u24 Z1130 24),(R Z4292 u86 86),Z7748,(R u24 Z1130 24)⟩,⟨Z1932,Z5009,Z1932,Z1932⟩,⟨(R u113 Z2572 113),Z5964,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z605,Z3589,Z7072,Z605⟩,⟨(R u90 Z1327 90),Z4551,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2090,(R Z5204 u86 86),Z2090,Z2090⟩,⟨(R (R Z2805 u86 86) u102 102),Z6218,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3049 127),Z6725,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z3875,Z7264,(R u15 Z767 15)⟩,⟨Z1482,(R Z4782 u72 72),Z1482,Z1482⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z5388 u86 86) u102 102),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3228,Z6835,(R u65 Z232 65)⟩,⟨(R u116 Z1000 116),Z4124,Z7629,(R u116 Z1000 116)⟩,⟨(R (R Z1759 u100 100) u102 102),Z4908,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5656,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3415,Z6973,(R Z483 u26 26)⟩,⟨(R u24 Z1186 24),Z4328,Z7806,(R u24 Z1186 24)⟩,⟨Z1977,Z5056,Z1977,Z1977⟩,⟨(R u113 Z2636 113),Z6025,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3635,Z7121,(R u79 Z648 79)⟩,⟨Z1345,Z4640,Z1345,Z1345⟩,⟨Z2134,Z5245,Z2134,Z2134⟩,⟨(R u127 Z2850 127),Z6302,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u116 Z3115 116),Z6746,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z3986 u72 72) u86 86),Z7344,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1515,(R Z4801 u72 72),Z1515,Z1515⟩,⟨Z2321,(R Z5412 u86 86),Z2321,Z2321⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u127 Z3261 127),Z6862,(R (R Z294 u72 72) u86 86)⟩,⟨Z1046,Z4176,Z7660,Z1046⟩,⟨(R Z1815 u100 100),Z4935,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2512 49),Z5735,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z503,Z3465,Z6997,Z503⟩,⟨(R u24 Z1202 24),Z4428,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2028,(R Z5085 u86 86),Z2028,Z2028⟩,⟨(R u49 Z2706 49),Z6070,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z693,Z3684,Z7157,Z693⟩,⟨Z1389,Z4692,Z1389,Z1389⟩,⟨(R u44 Z2152 44),Z5289,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2912,Z6434,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3175,Z6767,(R u65 Z127 65)⟩,⟨Z934,(R Z4036 u72 72),Z7437,Z934⟩,⟨(R Z1550 u86 86),(R Z4838 u72 72),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2351,Z5457,Z2351,Z2351⟩⟩,⟨⟨(R u79 Z343 79),(R u127 Z3294 127),Z6897,(R u79 Z343 79)⟩,⟨Z1082,Z4240,Z7703,Z1082⟩,⟨Z1896,Z4954,Z1896,Z1896⟩,⟨(R u113 Z2536 113),Z5848,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3524,Z7032,(R u79 Z555 79)⟩,⟨Z1273,Z4504,Z1273,Z1273⟩,⟨Z2044,Z5146,Z2044,Z2044⟩,⟨Z2767,Z6138,Z2767,Z2767⟩⟩,⟨⟨Z716,Z3758,Z7192,Z716⟩,⟨(R Z1418 u26 26),(R Z4733 u72 72),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2184 u108 108),(R Z5323 u86 86),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z3007 90),Z6698,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z3831,Z7240,(R u79 Z752 79)⟩,⟨Z1439,(R Z4766 u72 72),Z1439,Z1439⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5366 u86 86),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩⟩,⟨⟨Z194,Z3215,Z6819,Z194⟩,⟨(R u24 Z971 24),Z4092,Z7597,(R u24 Z971 24)⟩,⟨Z1659,(R Z4883 u72 72),Z1659,Z1659⟩,⟨Z2390,Z5596,Z2390,Z2390⟩⟩,⟨⟨(R u65 Z440 65),Z3353,Z6937,(R u65 Z440 65)⟩,⟨Z1167,(R Z4302 u86 86),Z7755,Z1167⟩,⟨Z1936,Z5036,Z1936,Z1936⟩,⟨(R u113 Z2577 113),Z5982,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3596,Z7097,(R Z614 u108 108)⟩,⟨(R u90 Z1331 90),(R Z4597 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2109,Z5210,Z2109,Z2109⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3057 127),Z6731,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z3881,Z7277,(R u79 Z788 79)⟩,⟨Z1495,(R (R Z4787 u72 72) u86 86),Z1495,Z1495⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5394 u86 86),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z3238 63),Z6840,(R u65 Z239 65)⟩,⟨Z1010,Z4132,Z7637,Z1010⟩,⟨Z1765,Z4917,Z1765,Z1765⟩,⟨Z2454,Z5662,Z2454,Z2454⟩⟩,⟨⟨(R u90 Z488 90),Z3433,Z6980,(R u90 Z488 90)⟩,⟨(R u24 Z1190 24),Z4343,Z7832,(R u24 Z1190 24)⟩,⟨Z1999,(R Z5064 u102 102),Z1999,Z1999⟩,⟨(R u116 Z2684 116),Z6030,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u79 Z660 79),Z3644,Z7128,(R u79 Z660 79)⟩,⟨Z1364,Z4656,Z1364,Z1364⟩,⟨(R u44 Z2138 44),(R Z5259 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u24 Z2863 24),Z6322,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3127 63),Z6751,(R u65 Z70 65)⟩,⟨(R Z885 u26 26),(R Z4000 u72 72),Z7361,(R Z885 u26 26)⟩,⟨(R Z1525 u26 26),(R Z4806 u72 72),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2329,(R Z5416 u86 86),Z2329,Z2329⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u63 Z3266 63),Z6873,(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R Z4190 u86 86),Z7671,Z1065⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z4940 u86 86),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2524 49),Z5742,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z512,Z3491,Z7002,Z512⟩,⟨(R u24 Z1208 24),Z4458,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2032,Z5098,Z2032,Z2032⟩,⟨(R u113 Z2731 113),Z6093,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z697,Z3701,Z7168,Z697⟩,⟨Z1394,Z4704,Z1394,Z1394⟩,⟨Z2156,Z5299,Z2156,Z2156⟩,⟨(R u49 Z2927 49),Z6454,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩⟩,⟨⟨⟨Z141,Z3190,Z6780,Z141⟩,⟨Z938,(R Z4046 u72 72),Z7454,Z938⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4851 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2357,Z5461,Z2357,Z2357⟩⟩,⟨⟨(R u24 Z356 24),(R u127 Z3298 127),Z6902,(R u24 Z356 24)⟩,⟨Z1086,(R Z4254 u86 86),Z7716,Z1086⟩,⟨(R Z1918 u102 102),Z4962,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2540 113),Z5883,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z565,Z3555,Z7040,Z565⟩,⟨(R u90 Z1315 90),Z4527,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u36 Z2048 36),Z5181,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2775,Z6162,Z2775,Z2775⟩⟩,⟨⟨Z720,Z3763,Z7217,Z720⟩,⟨(R u90 Z1423 90),(R Z4738 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2188 u108 108),(R Z5341 u86 86),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2986,Z6546,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3018,Z6716,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z3848,Z7248,(R u15 Z759 15)⟩,⟨Z1452,(R Z4771 u72 72),Z1452,Z1452⟩,⟨(R u44 Z2248 44),(R Z5370 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨(R u1 Z206 1),Z3220,Z6825,(R u1 Z206 1)⟩,⟨(R u24 Z976 24),Z4104,Z7605,(R u24 Z976 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4898 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2397,Z5606,Z2397,Z2397⟩⟩,⟨⟨(R u65 Z449 65),Z3375,Z6960,(R u65 Z449 65)⟩,⟨(R Z1176 u88 88),(R Z4306 u86 86),Z7765,(R Z1176 u88 88)⟩,⟨Z1940,Z5043,Z1940,Z1940⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5990,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z618,Z3613,Z7101,Z618⟩,⟨(R u90 Z1335 90),(R Z4612 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2115,Z5215,Z2115,Z2115⟩,⟨(R u63 Z2826 63),Z6258,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3068,Z6736,(R u1 Z42 1)⟩,⟨(R Z810 u72 72),Z3885,Z7295,(R Z810 u72 72)⟩,⟨Z1500,(R (R Z4792 u72 72) u86 86),Z1500,Z1500⟩,⟨Z2295,(R Z5399 u86 86),Z2295,Z2295⟩⟩,⟨⟨Z261,(R u127 Z3250 127),Z6846,Z261⟩,⟨(R Z1017 u88 88),Z4146,Z7644,(R Z1017 u88 88)⟩,⟨(R u36 Z1773 36),Z4922,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2501 u108 108),Z5696,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u90 Z495 90),Z3454,Z6985,(R u90 Z495 90)⟩,⟨(R u24 Z1194 24),Z4354,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2006,(R Z5076 u86 86),Z2006,Z2006⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6050,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z677,Z3661,Z7133,Z677⟩,⟨Z1370,Z4672,Z1370,Z1370⟩,⟨Z2144,Z5265,Z2144,Z2144⟩,⟨(R u116 Z2886 116),Z6402,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3152 127),Z6755,(R u1 Z92 1)⟩,⟨(R Z889 u26 26),(R Z4008 u72 72),Z7422,(R Z889 u26 26)⟩,⟨Z1530,(R Z4810 u72 72),Z1530,Z1530⟩,⟨Z2342,Z5439,Z2342,Z2342⟩⟩,⟨⟨(R u15 Z309 15),(R u63 Z3270 63),Z6884,(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),Z4208,Z7689,(R Z1072 u86 86)⟩,⟨(R u36 Z1831 36),(R Z4945 u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2528 113),Z5752,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3498,Z7010,(R u15 Z530 15)⟩,⟨(R Z1256 u26 26),Z4472,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2036 36),Z5127,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2739 113),Z6102,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z706,Z3724,Z7176,Z706⟩,⟨Z1402,Z4714,Z1402,Z1402⟩,⟨Z2170,Z5310,Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z6470,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3197,Z6784,(R u36 Z159 36)⟩,⟨Z948,Z4056,Z7569,Z948⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4855 u72 72),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2364,Z5484,Z2364,Z2364⟩⟩,⟨⟨(R u24 Z369 24),Z3317,Z6908,(R u24 Z369 24)⟩,⟨(R u24 Z1090 24),(R Z4268 u86 86),Z7734,(R u24 Z1090 24)⟩,⟨Z1923,Z4980,Z1923,Z1923⟩,⟨(R u49 Z2548 49),Z5931,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z579,Z3561,Z7052,Z579⟩,⟨(R u90 Z1319 90),Z4536,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5195 u86 86),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2779,Z6182,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z726 15),Z3769,Z7225,(R u15 Z726 15)⟩,⟨Z1427,(R Z4743 u72 72),Z1427,Z1427⟩,⟨(R u44 Z2193 44),(R Z5349 u86 86),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z2990 u26 26),Z6576,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2997,Z6622,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z3813,Z7230,(R u79 Z744 79)⟩,⟨(R u90 Z1432 90),(R Z4750 u72 72),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2235,(R Z5356 u86 86),Z2235,Z2235⟩⟩,⟨⟨Z181,Z3203,Z6807,Z181⟩,⟨Z961,Z4064,Z7588,Z961⟩,⟨Z1644,(R (R Z4872 u72 72) u102 102),Z1644,Z1644⟩,⟨Z2377,Z5505,Z2377,Z2377⟩⟩,⟨⟨(R u1 Z414 1),Z3326,Z6916,(R u1 Z414 1)⟩,⟨Z1095,(R Z4284 u86 86),Z7744,Z1095⟩,⟨Z1929,Z5000,Z1929,Z1929⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5959,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z593,Z3579,Z7069,Z593⟩,⟨(R u90 Z1324 90),Z4546,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5201 u86 86),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6202,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3036 63),Z6722,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z3868,Z7256,(R u15 Z764 15)⟩,⟨Z1471,(R Z4777 u72 72),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z5384 u86 86) u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩⟩,⟨⟨(R u65 Z225 65),Z3225,Z6831,(R u65 Z225 65)⟩,⟨(R u24 Z987 24),Z4116,Z7614,(R u24 Z987 24)⟩,⟨Z1712,(R Z4903 u72 72),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5648,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z472,Z3395,Z6970,Z472⟩,⟨(R u24 Z1183 24),Z4318,Z7796,(R u24 Z1183 24)⟩,⟨Z1945,Z5052,Z1945,Z1945⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3619,Z7118,(R u79 Z645 79)⟩,⟨(R u90 Z1340 90),Z4634,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2130,Z5221,Z2130,Z2130⟩,⟨(R u127 Z2846 127),Z6286,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u116 Z3106 116),Z6741,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z3980 u72 72),Z7336,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1509,(R (R Z4797 u72 72) u86 86),Z1509,Z1509⟩,⟨Z2317,(R Z5405 u86 86),Z2317,Z2317⟩⟩,⟨⟨Z271,(R u127 Z3257 127),Z6855,Z271⟩,⟨Z1037,Z4168,Z7651,Z1037⟩,⟨(R Z1812 u100 100),Z4931,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2509 49),(R Z5724 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z500,Z3462,Z6993,Z500⟩,⟨(R u24 Z1199 24),Z4364,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2024,(R Z5082 u86 86),Z2024,Z2024⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6062,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z690,Z3675,Z7148,Z690⟩,⟨Z1382,Z4684,Z1382,Z1382⟩,⟨(R u44 Z2149 44),(R Z5282 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2899,Z6418,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3164 127),Z6763,(R u65 Z117 65)⟩,⟨Z922,(R Z4028 u72 72),Z7434,Z922⟩,⟨(R u90 Z1539 90),(R Z4834 u72 72),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2348,Z5450,Z2348,Z2348⟩⟩,⟨⟨(R u15 Z320 15),(R u127 Z3291 127),Z6891,(R u15 Z320 15)⟩,⟨(R u24 Z1079 24),Z4232,Z7696,(R u24 Z1079 24)⟩,⟨Z1880,(R Z4950 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2533 113),Z5839,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3519,Z7020,(R u79 Z545 79)⟩,⟨(R u90 Z1265 90),Z4498,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2041 36),Z5141,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2753,Z6126,Z2753,Z2753⟩⟩,⟨⟨Z712,Z3739,Z7189,Z712⟩,⟨Z1413,Z4726,Z1413,Z1413⟩,⟨Z2181,(R (R Z5318 u86 86) u102 102),Z2181,Z2181⟩,⟨(R u113 Z2953 113),Z6510,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u90 Z3004 90),Z6666,(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z3823,Z7237,(R u79 Z748 79)⟩,⟨(R u90 Z1436 90),(R Z4757 u72 72),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2240 u108 108),(R Z5362 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z191 u100 100),Z3212,Z6814,(R Z191 u100 100)⟩,⟨Z967,Z4080,Z7593,Z967⟩,⟨Z1655,(R Z4879 u72 72),Z1655,Z1655⟩,⟨Z2384,Z5587,Z2384,Z2384⟩⟩,⟨⟨(R u1 Z426 1),Z3345,Z6934,(R u1 Z426 1)⟩,⟨(R u24 Z1135 24),(R Z4296 u86 86),Z7750,(R u24 Z1135 24)⟩,⟨Z1933,Z5010,Z1933,Z1933⟩,⟨(R u113 Z2573 113),Z5966,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z608,Z3591,Z7080,Z608⟩,⟨(R u90 Z1328 90),Z4552,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2104,(R Z5205 u86 86),Z2104,Z2104⟩,⟨Z2806,Z6226,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3050 127),Z6727,(R u65 Z34 65)⟩,⟨(R u15 Z768 15),Z3878,Z7268,(R u15 Z768 15)⟩,⟨Z1491,(R Z4783 u72 72),Z1491,Z1491⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z5389 u86 86) u102 102),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3229,Z6837,(R u65 Z233 65)⟩,⟨Z1004,(R Z4126 u86 86),Z7632,Z1004⟩,⟨(R (R Z1760 u100 100) u102 102),Z4910,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3417,Z6974,(R Z484 u26 26)⟩,⟨(R u24 Z1187 24),(R Z4336 u102 102),Z7813,(R u24 Z1187 24)⟩,⟨Z1978,(R Z5057 u86 86),Z1978,Z1978⟩,⟨(R u116 Z2678 116),Z6026,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z656 79),Z3637,Z7122,(R u79 Z656 79)⟩,⟨Z1349,Z4644,Z1349,Z1349⟩,⟨Z2135,Z5247,Z2135,Z2135⟩,⟨(R u127 Z2852 127),Z6306,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3120 u108 108),Z6747,(R u65 Z67 65)⟩,⟨Z864,(R (R Z3988 u72 72) u86 86),Z7351,Z864⟩,⟨Z1516,(R Z4802 u72 72),Z1516,Z1516⟩,⟨Z2326,(R Z5413 u86 86),Z2326,Z2326⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u127 Z3263 127),Z6867,(R (R Z295 u72 72) u102 102)⟩,⟨Z1048,Z4180,Z7663,Z1048⟩,⟨(R u36 Z1819 36),Z4936,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2514 49),Z5736,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3467,Z6999,(R u90 Z504 90)⟩,⟨(R u24 Z1203 24),(R Z4436 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2029,(R Z5086 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2707 49),Z6074,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z694,Z3686,Z7159,Z694⟩,⟨Z1390,Z4696,Z1390,Z1390⟩,⟨Z2153,Z5292,Z2153,Z2153⟩,⟨(R u49 Z2914 49),Z6442,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3177,Z6768,(R u65 Z128 65)⟩,⟨Z935,(R Z4038 u72 72),Z7442,Z935⟩,⟨Z1553,(R Z4845 u72 72),Z1553,Z1553⟩,⟨Z2352,Z5458,Z2352,Z2352⟩⟩,⟨⟨(R u79 Z344 79),(R u127 Z3295 127),Z6899,(R u79 Z344 79)⟩,⟨Z1083,Z4242,Z7706,Z1083⟩,⟨Z1911,Z4955,Z1911,Z1911⟩,⟨(R u113 Z2537 113),Z5850,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3525,Z7033,(R u79 Z556 79)⟩,⟨Z1274,Z4508,Z1274,Z1274⟩,⟨Z2045,Z5147,Z2045,Z2045⟩,⟨Z2768,Z6142,Z2768,Z2768⟩⟩,⟨⟨Z717,Z3759,Z7193,Z717⟩,⟨(R Z1420 u26 26),(R Z4734 u72 72),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2185 u108 108),(R Z5324 u86 86),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2961,Z6536,Z2961,Z2961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z3009 90),Z6710,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z3842,Z7241,(R u79 Z755 79)⟩,⟨Z1440,(R Z4767 u72 72),Z1440,Z1440⟩,⟨(R u44 Z2245 44),(R Z5367 u86 86),(R u44 Z2245 44),(R u44 Z2245 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3217,Z6820,(R u1 Z195 1)⟩,⟨Z972,Z4096,Z7599,Z972⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4886 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2393,(R Z5599 u102 102),Z2393,Z2393⟩⟩,⟨⟨(R u65 Z441 65),Z3357,Z6939,(R u65 Z441 65)⟩,⟨Z1168,(R Z4303 u86 86),Z7757,Z1168⟩,⟨Z1937,Z5038,Z1937,Z1937⟩,⟨Z2594,Z5985,Z2594,Z2594⟩⟩,⟨⟨(R Z615 u108 108),Z3598,Z7098,(R Z615 u108 108)⟩,⟨(R u90 Z1332 90),(R Z4600 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2110,Z5211,Z2110,Z2110⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3061 127),Z6732,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z3882,Z7288,(R u79 Z790 79)⟩,⟨Z1496,(R (R Z4788 u72 72) u86 86),Z1496,Z1496⟩,⟨(R u44 Z2261 44),(R Z5395 u86 86),(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨Z244,(R u63 Z3247 63),Z6841,Z244⟩,⟨(R u116 Z1011 116),Z4138,Z7639,(R u116 Z1011 116)⟩,⟨(R u36 Z1770 36),Z4919,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2478,(R Z5679 u102 102),Z2478,Z2478⟩⟩,⟨⟨Z489,Z3434,Z6982,Z489⟩,⟨(R u24 Z1191 24),Z4344,Z7839,(R u24 Z1191 24)⟩,⟨Z2001,Z5070,Z2001,Z2001⟩,⟨(R u116 Z2686 116),Z6034,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z669,Z3647,Z7129,Z669⟩,⟨Z1366,Z4660,Z1366,Z1366⟩,⟨(R u44 Z2139 44),Z5260,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u24 Z2874 24),Z6326,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3128 63),Z6752,(R u65 Z71 65)⟩,⟨(R Z886 u26 26),(R Z4002 u72 72),Z7381,(R Z886 u26 26)⟩,⟨(R Z1526 u26 26),(R Z4807 u72 72),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2330,(R Z5417 u86 86),Z2330,Z2330⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R u63 Z3267 63),Z6879,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1069,(R Z4192 u86 86),Z7677,Z1069⟩,⟨(R u36 Z1825 36),(R Z4941 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2525 113),Z5747,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3493,Z7003,(R u15 Z517 15)⟩,⟨Z1235,Z4460,Z1235,Z1235⟩,⟨Z2033,Z5099,Z2033,Z2033⟩,⟨(R u113 Z2732 113),Z6094,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z702,Z3703,Z7169,Z702⟩,⟨Z1399,Z4708,Z1399,Z1399⟩,⟨Z2167,Z5301,Z2167,Z2167⟩,⟨(R u49 Z2929 49),Z6458,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3194,Z6781,(R u36 Z148 36)⟩,⟨Z939,(R Z4048 u72 72),Z7472,Z939⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4852 u72 72),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,Z5462,Z2358,Z2358⟩⟩,⟨⟨(R u24 Z359 24),(R u127 Z3299 127),Z6905,(R u24 Z359 24)⟩,⟨(R u24 Z1087 24),(R Z4262 u86 86),Z7722,(R u24 Z1087 24)⟩,⟨(R Z1919 u102 102),Z4963,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2541,Z5891,Z2541,Z2541⟩⟩,⟨⟨Z567,Z3557,Z7041,Z567⟩,⟨(R u90 Z1316 90),Z4528,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u36 Z2049 36),Z5188,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2776,Z6166,Z2776,Z2776⟩⟩,⟨⟨Z721,Z3764,Z7218,Z721⟩,⟨(R u90 Z1424 90),(R Z4739 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2189,(R (R Z5343 u86 86) u102 102),Z2189,Z2189⟩,⟨(R Z2987 u26 26),Z6554,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3019 63),Z6718,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z3849,Z7249,(R u15 Z760 15)⟩,⟨Z1464,(R Z4772 u72 72),Z1464,Z1464⟩,⟨(R u44 Z2249 44),(R Z5371 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u1 Z211 1),Z3221,Z6827,(R u1 Z211 1)⟩,⟨Z978,Z4106,Z7606,Z978⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4899 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2398 u102 102),Z5607,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3378,Z6961,(R u65 Z450 65)⟩,⟨(R Z1177 u88 88),(R Z4307 u86 86),Z7768,(R Z1177 u88 88)⟩,⟨Z1941,Z5045,Z1941,Z1941⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5994,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z620 15),Z3614,Z7106,(R u15 Z620 15)⟩,⟨(R u90 Z1336 90),(R Z4616 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2116,Z5216,Z2116,Z2116⟩,⟨(R u127 Z2834 127),Z6262,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3071,Z6737,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z3886,Z7296,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1502,(R (R Z4793 u72 72) u86 86),Z1502,Z1502⟩,⟨Z2300,(R Z5400 u86 86),Z2300,Z2300⟩⟩,⟨⟨Z262,(R u127 Z3252 127),Z6847,Z262⟩,⟨Z1023,Z4148,Z7645,Z1023⟩,⟨Z1785,Z4924,Z1785,Z1785⟩,⟨(R Z2502 u108 108),Z5697,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z496,Z3455,Z6986,Z496⟩,⟨(R u24 Z1195 24),Z4356,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2007,(R Z5077 u86 86),Z2007,Z2007⟩,⟨(R u116 Z2695 116),Z6054,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z682,Z3665,Z7135,Z682⟩,⟨Z1371,Z4676,Z1371,Z1371⟩,⟨Z2145,Z5266,Z2145,Z2145⟩,⟨Z2888,Z6406,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3153 127),Z6756,(R u1 Z104 1)⟩,⟨(R u90 Z904 90),(R (R Z4016 u72 72) u102 102),Z7423,(R u90 Z904 90)⟩,⟨(R u90 Z1532 90),(R Z4811 u72 72),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2343,Z5440,Z2343,Z2343⟩⟩,⟨⟨(R u15 Z314 15),(R u63 Z3271 63),Z6886,(R u15 Z314 15)⟩,⟨(R Z1074 u86 86),Z4210,Z7690,(R Z1074 u86 86)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z4946 u86 86),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2529 113),(R Z5792 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3500,Z7012,(R u15 Z531 15)⟩,⟨(R Z1259 u26 26),(R Z4480 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2037 36),Z5131,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2743 113),Z6106,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z707,Z3730,Z7177,Z707⟩,⟨Z1403,Z4716,Z1403,Z1403⟩,⟨Z2171,Z5311,Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6478,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3198,Z6785,(R u36 Z160 36)⟩,⟨Z949,(R Z4058 u86 86),Z7577,Z949⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4856 u72 72),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2366,Z5486,Z2366,Z2366⟩⟩,⟨⟨(R u24 Z370 24),Z3320,Z6909,(R u24 Z370 24)⟩,⟨(R u24 Z1091 24),(R Z4270 u86 86),Z7739,(R u24 Z1091 24)⟩,⟨Z1925,Z4984,Z1925,Z1925⟩,⟨(R u49 Z2549 49),Z5951,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u44 Z580 44),Z3572,Z7053,(R u44 Z580 44)⟩,⟨(R u90 Z1320 90),Z4538,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5196 u86 86),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2781,Z6186,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z732 15),Z3771,Z7226,(R u15 Z732 15)⟩,⟨Z1428,(R Z4745 u72 72),Z1428,Z1428⟩,⟨Z2215,(R Z5350 u86 86),Z2215,Z2215⟩,⟨(R Z2991 u26 26),Z6578,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40281 ok40281)
