import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 9002956967253887303740) (lf 57349)) (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (node (lf 119860593516682) (lf 1062930883168428052) (lf 119860593516682) (lf 119860593516682)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 128655344124075) (lf 119859250413626) (lf 128655344124075) (lf 128655344124075)) (node (lf 133605092925651) (lf 860290894329774122) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 113259361976336) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8855419057754612645974) (lf 1499191) (lf 1499191)) (node (lf 16846119123) (lf 891820484734795844) (lf 16846119123) (lf 16846119123)) (node (lf 8255135803) (lf 7231925407792333471780) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 116558702215196) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 1004384090159480844) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 8560226092389193351210) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 12953329817) (lf 136353267253326) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 1004410480049553444) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 6936642381429482881036) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946263563) (lf 3482023) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 9298086860234290741312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 1004411580500721714) (lf 14295916741) (lf 14295916741)) (node (lf 16712114419) (lf 6567806583544469602324) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 105015306608690) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239453) (lf 1098986069003329604) (lf 15101239453) (lf 15101239453)) (node (lf 68727329366077) (lf 8560136017098110894116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 123155772080156) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 882810539720867852) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 6567707497755597504520) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 8560172053591711318066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 126456052433063) (lf 138555109113976) (lf 126456052433063) (lf 126456052433063)) (node (lf 8781650092566125297806) (lf 1062939679261450276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194665) (lf 9002749775282748817420) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301723143) (lf 3416479) (lf 5301723143) (lf 5301723143)) (node (lf 12550856883) (lf 131955623329876) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 882806688410271800) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 9002839851673342902292) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295474325) (lf 9150404799263056248856) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719513) (lf 747672311309844488) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 1044946177043005514) (lf 1827031) (lf 1827031)) (node (lf 16980549821) (lf 8707664934791293583398) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361549) (lf 117659421818926) (lf 10537361549) (lf 10537361549)) (node (lf 9445602264933595545760) (lf 1062926485121916940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 6567788562548890320904) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 9003074055346641010738) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 13355835527) (lf 13355835527)) (node (lf 860197) (lf 117659958689846) (lf 860197) (lf 860197)) (node (lf 132506252353681) (lf 1004411579695415334) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731804368) (lf 8707691942095406694412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5435957257) (lf 6862891436130552741904) (lf 5435957257) (lf 5435957257)) (node (lf 12685090981) (lf 138555109113976) (lf 12685090981) (lf 12685090981)) (node (lf 15101255833) (lf 1099000916973879352) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710125199416) (lf 7748569341049868779540) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7896026202252887867526) (lf 131951596797976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 936823495659749384) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1044950575089516626) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 8560226090190170095654) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 105565599039546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511622) (lf 860290892853379092) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136355549880548) (lf 8707664918298619166728) (lf 136355549880548) (lf 136355549880548)) (node (lf 3326245) (lf 9003074058645175894072) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 7748524331441874059332) (lf 155659)) (node (lf 6509830173) (lf 1736788) (lf 6509830173) (lf 6509830173)) (node (lf 5436432453) (lf 1099000914557960212) (lf 5436432453) (lf 5436432453)) (node (lf 13429788193594314408036) (lf 8707773004689676255240) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3260771) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 891817740988891178) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 8560235083095773691916) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150593984532266614870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119067) (lf 936856481008582724) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 8560090981101837107236) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 131951865233436) (lf 12416393353) (lf 12416393353)) (node (lf 1423205656265465884) (lf 860278797688422412) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852564517) (lf 6272523563778688778248) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 8560118010396182773810) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 8560235117180634153034) (lf 4630618117)) (node (lf 15101075617) (lf 131955623329876) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 909832139095752740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 7748299120674179547148) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3342709) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461201) (lf 8265123235300205346880) (lf 4362461201) (lf 4362461201)) (node (lf 16443416787) (lf 1004417078058942514) (lf 16443416787) (lf 16443416787)) (node (lf 16980582645) (lf 7674611227969055965204) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046450943836164) (lf 113259898847256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 111063492976714) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159933780124) (lf 945864779774967878) (lf 123159933780124) (lf 123159933780124)) (node (lf 14020102025498824900668) (lf 8560172045895129923620) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1004411577950584844) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7748299118475156291592) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 8560199075189475590194) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 319525) (lf 116559910174766) (lf 319525) (lf 319525)) (node (lf 6510223439) (lf 1099000915631702052) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 8707610877302113878028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 16308986035) (lf 123159664394326) (lf 16308986035) (lf 16308986035)) (node (lf 14430134471) (lf 1004411580903374904) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 9002857866071852417044) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 7600923333064909127704) (lf 3691192343) (lf 3691192343)) (node (lf 16711688377) (lf 860288693024784392) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457250336) (lf 1062972121162809418) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1056863) (lf 7231970444888118886438) (lf 1056863) (lf 1056863))) (node (node (lf 10805813389) (lf 138550143057966) (lf 10805813389) (lf 10805813389)) (node (lf 1459221260487139332) (lf 1099000914021089292) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 8560136028093227171896) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 466953) (lf 138550679928886) (lf 466953) (lf 466953)) (node (lf 1080987069898670224) (lf 936839988334166054) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679219) (lf 8707709956493916209164) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 105562780467216) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443187365) (lf 8265105228598277226574) (lf 16443187365) (lf 16443187365)) (node (lf 16711852185) (lf 909830485197799484) (lf 16711852185) (lf 16711852185)) (node (lf 136905775456441) (lf 9003056024455457079316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759285257) (lf 9298086838244058185752) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393243) (lf 1044940126038065160) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 1062972121699680338) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 9003056034351061729318) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 117660227125306) (lf 1564833) (lf 1564833)) (node (lf 117661570228358) (lf 891794096455729172) (lf 117661570228358) (lf 117661570228358)) (node (lf 7315742763) (lf 8560117987306438590472) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 7748515319844572790844) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 8707773037675025088580) (lf 1204357)) (node (lf 4362346513) (lf 1966192) (lf 4362346513) (lf 4362346513)) (node (lf 5033730061) (lf 860285396368900132) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399416036) (lf 8707809033486695284744) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9298276008120105762874) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113170) (lf 945849386612178986) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867093) (lf 9003074034455920082956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 9298113855443775946768) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9150593986731289870426) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1044942878508122180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 7231952429390097743908) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 9297996768450533867548) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 801717705861644300) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 7231754255613330292744) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 7674692309255023198258) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8707908152260916215888) (lf 9463472261)) (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (node (lf 131405666967751) (lf 936838888822538276) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798154) (lf 3424633) (lf 85771571798154) (lf 85771571798154)) (node (lf 925761) (lf 119860592590926) (lf 925761) (lf 925761)) (node (lf 2007253) (lf 1062947375842582578) (lf 2007253) (lf 2007253)) (node (lf 16980549845) (lf 7305712375291212873748) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312403) (lf 131951596797976) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 630578720997998600) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499222172) (lf 1062958370959122502) (lf 138553499222172) (lf 138553499222172)) (node (lf 139105067180221) (lf 8560199067492894195748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477269) (lf 9150666010240467468316) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 936825694683004940) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 8560226096787239862322) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 466983) (lf 8855274924974350483510) (lf 466983) (lf 466983)) (node (lf 53331750412305) (lf 860288695038050342) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347177) (lf 7231925394598193938444) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 123159932829786) (lf 12416606357) (lf 12416606357)) (node (lf 14430036119) (lf 936849883938816056) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 7748515297854340235284) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 8265006119719660945432) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 882780300131205128) (lf 1531963) (lf 1531963)) (node (lf 2105569) (lf 1004418179583852624) (lf 2105569) (lf 2105569)) (node (lf 974959) (lf 8707709970787567370278) (lf 974959) (lf 974959))) (node (node (lf 12684861589) (lf 113261912113206) (lf 12684861589) (lf 12684861589)) (node (lf 15302434948) (lf 860278798225293332) (lf 15302434948) (lf 15302434948)) (node (lf 13282196226605860044900) (lf 7453250292487068925960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 8560172056890246201400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786177097736) (lf 9298167919530025418806) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 50033618231379) (lf 1044926379995160614) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 7674728317161321299980) (lf 8255332403) (lf 8255332403))) (node (node (lf 114909770817673) (lf 117657408552976) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443220117) (lf 9298167932724164952142) (lf 16443220117) (lf 16443220117)) (node (lf 1117015867253227672) (lf 945859282216828988) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 7231871364596804927524) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 9298122867041077215256) (lf 10268893333) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 1062924286098661384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1062977068226936936) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 7231970447087142141994) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 136351925076026) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 936830092729516052) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 7453331357280361742344) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 8707755018878469062716) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 80273610948740) (lf 3408193) (lf 8560235113882099269700) (lf 80273610948740)) (node (lf 10805813393) (lf 117661569302606) (lf 10805813393) (lf 10805813393)) (node (lf 7315529741) (lf 860290893927120932) (lf 7315529741) (lf 7315529741)) (node (lf 138554573168868) (lf 9003074032256896827400) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3309933) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 119859653066816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1098971775352168490) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 9002749779680795328532) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161436819) (lf 7084252369413516525592) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 105012756471820) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980336853) (lf 1062957277017636932) (lf 16980336853) (lf 16980336853)) (node (lf 68727732084845) (lf 8707691955289546227748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 113260167282716) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 860290892316508172) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 7305793456577180106802) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 136354475212896) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 1004418176631062564) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 7231862344203410636812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3187075) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 1099000916571226162) (lf 16443416725) (lf 16443416725)) (node (lf 8121147495) (lf 8560090972305744085012) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 7084369463003828371480) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 860277697908342792) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 936859779543466058) (lf 778327) (lf 778327)) (node (lf 17249050861) (lf 8707908128071660404772) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478020867438799962124) (lf 105564793733166) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115557171361) (lf 1044940126306500620) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 8707809056576439468082) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 10134560903) (lf 10134560903)) (node (lf 7046897703) (lf 8043645207327418089526) (lf 7046897703) (lf 7046897703)) (node (lf 12396716473473078771728) (lf 882796792805621798) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9445818464107210014928) (lf 7231952416195958210572) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 7084234350616960499728) (lf 1187857) (lf 1187857)) (node (lf 16443220147) (lf 131956428636256) (lf 16443220147) (lf 16443220147)) (node (lf 15101255893) (lf 1062954527768805432) (lf 15101255893) (lf 15101255893)) (node (lf 66528306077753) (lf 7748524305053594992660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 116558433779736) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1004411577682149384) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821457) (lf 1062963868517261392) (lf 17248821457) (lf 17248821457)) (node (lf 2105591) (lf 9002893904764476096550) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 123157516910646) (lf 778273) (lf 778273)) (node (lf 1468229559387799623) (lf 860285395295158292) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1117024664621465828) (lf 7231925392399170682888) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 8707773031077955321912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 83572078723204) (lf 3408225) (lf 83572078723204) (lf 83572078723204)) (node (lf 1342130966965346314) (lf 8855301948771138011194) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470512451469814947858) (lf 1098983323579875366) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662547) (lf 9002893890470824935436) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233932) (lf 138548129792016) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1098981675520901268) (lf 8265123246295321624660) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1794139) (lf 1062954528037240892) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8707610890496253411364) (lf 16712016057) (lf 16712016057))) (node (node (lf 88520954912905) (lf 102265050841116) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 1098953083654496264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1099005860212703327) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 8560172049193664806954) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 116561118134336) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694858) (lf 1004418175557320724) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943787) (lf 9002857859474782650376) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 9002920938456868274236) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 8707908141265799938108) (lf 155653)) (node (lf 2214830105) (lf 136352327729216) (lf 2214830105) (lf 2214830105)) (node (lf 128656686538890) (lf 1062972117538930708) (lf 128656686538890) (lf 128656686538890)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 128654538793098) (lf 131953878499386) (lf 128654538793098) (lf 128654538793098)) (node (lf 118211795902611) (lf 882810541734133802) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 116557896908816) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9150566962934502342742) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569883) (lf 1004411581708681284) (lf 14698569883) (lf 14698569883)) (node (lf 16980599027) (lf 7453286336677250744356) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 117658213859356) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 860277698176778252) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 8707908131370195288106) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 8560199086184591867974) (lf 4630585349)) (node (lf 15100813465) (lf 138552290541646) (lf 15100813465) (lf 15100813465)) (node (lf 44535523106831) (lf 891817740586237988) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 3178869) (lf 1946296333) (lf 1946296333)) (node (lf 532527) (lf 9150539929242110165056) (lf 532527) (lf 532527)) (node (lf 16443416787) (lf 909824987639660594) (lf 16443416787) (lf 16443416787)) (node (lf 16980549875) (lf 7231889370199221420052) (lf 16980549875) (lf 16980549875))) (node (node (lf 83418980732527781374738436) (lf 102264782405656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 105015709261880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980385949) (lf 1099000917779185732) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227619436) (lf 8707709969688055742500) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111115) (lf 131951865233436) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 882782499154460684) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 6936642379230459625480) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 8707746006181656166450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 7822257252446690033710) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092566125265038) (lf 1062972118612672548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657969261) (lf 6936723446222775697420) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1004410481391730744) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7231970434992514236436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 7084387477402337886232) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 1004393985495842824) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 16980484285) (lf 9002812839971183280166) (lf 16980484285) (lf 16980484285))) (node (node (lf 12684861595) (lf 123156980039726) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151776) (lf 1062972117002059788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 7231970454783723536440) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 3825508361) (lf 119858981978166) (lf 3825508361) (lf 3825508361)) (node (lf 131956429430990) (lf 909832139229970470) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011597586640) (lf 7231970430594467725324) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907356971112272592904) (lf 95667175669776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685090965) (lf 7896161339924160348238) (lf 12685090965) (lf 12685090965)) (node (lf 16711868569) (lf 882810542942093372) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554793) (lf 9002947938064399990804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 7822347312344609701912) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 945860934235734024) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 1044950569250971730) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8707800042780114944038) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1523770) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 882786897200971796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 9002812823478508863496) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 7305793462074738245692) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1161938600137375748) (lf 3506491) (lf 8707755023276515573828) (lf 1161938600137375748)) (node (lf 2214797329) (lf 1753174) (lf 2214797329) (lf 2214797329)) (node (lf 7315529803) (lf 860278799299035172) (lf 7315529803) (lf 7315529803)) (node (lf 139104396091627) (lf 9002920909869565952008) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3309923) (lf 5033517067) (lf 5033517067)) (node (lf 3154468903) (lf 9298122885732774887482) (lf 3154468903) (lf 3154468903)) (node (lf 981902380739747986) (lf 909820589593149482) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867123) (lf 9002956940865608237068) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 9298167937122211463254) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1004417079266902084) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 8707664933691781955620) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 136349911810076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 1004393985764278284) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 6567671468958578475016) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 8707691962986127622194) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 8707908148962381332554) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 136353669906516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 114912858300615) (lf 909817291058266148) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 8559955859918876213260) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3252619) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834159) (lf 9298276011418640646208) (lf 7583834159) (lf 7583834159)) (node (lf 14295916693) (lf 1004418177570586674) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 7748398204264028389396) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145187332) (lf 116558433779736) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 115461539487826) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266031145116) (lf 1004418178912763974) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 139105067245805) (lf 8707745998485074772004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944730714125) (lf 8265105201110486532124) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 909804096918732812) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 8707773027779420438578) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 3825524773) (lf 8265123225404600696878) (lf 3825524773) (lf 3825524773)) (node (lf 7583965263) (lf 860280998456541222) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 9002758782482003574796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322962) (lf 131955757547606) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16577650899) (lf 909832140437930040) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 7305793440084505690132) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 7822284261949826400280) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 828737104602660872) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922144) (lf 1098989367538212938) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 7305757421183091310630) (lf 1007735) (lf 1007735))) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (node (lf 125908377182341) (lf 860277698713649172) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584161895) (lf 8707610875103090622472) (lf 7584161895) (lf 7584161895)) (node (lf 3391773) (lf 8707709980683172020280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 860217) (lf 7896134305132256542774) (lf 860217) (lf 860217)) (node (lf 1080987069898670224) (lf 945860936248999974) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986896979) (lf 9002857861673805905932) (lf 7986896979) (lf 7986896979))) (node (node (lf 88520417976457) (lf 1179664) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187349) (lf 9150548944137946316878) (lf 16443187349) (lf 16443187349)) (node (lf 16711950489) (lf 1004413780195098684) (lf 16711950489) (lf 16711950489)) (node (lf 16712130745) (lf 9003074038853966594068) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598996) (lf 9298113859841822457880) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 1044909887320743944) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1098993765584724050) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 9003074048749571244070) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 119859250413626) (lf 1826977) (lf 1826977)) (node (lf 126457663250566) (lf 1004411578487455764) (lf 126457663250566) (lf 126457663250566)) (node (lf 8255266859) (lf 8707691939896383438856) (lf 8255266859) (lf 8255266859)) (node (lf 3260715) (lf 8560172059089269456956) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 9002920942854914785348) (lf 1138823)) (node (lf 6509830161) (lf 2031736) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 1004400584444756004) (lf 7315480589) (lf 7315480589)) (node (lf 131957302051044) (lf 9002956938666584981512) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 113262583201856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1062954526829281322) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 7231862348601457147924) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161207443) (lf 8265105194513416765456) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9298276029010826690656) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288661) (lf 1044942872669577284) (lf 15101288661) (lf 15101288661)) (node (lf 16846119099) (lf 7453313358275015016484) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 7600923335263932383260) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1004400582834143244) (lf 16980091067) (lf 16980091067)) (node (lf 15638241445) (lf 7453115184498247565320) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 8560136024794692288562) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 9003056057440805912656) (lf 10000343173)) (node (lf 15302172804) (lf 123159932829786) (lf 15302172804) (lf 15302172804)) (node (lf 114912858267791) (lf 1004417077119418404) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 6567779557548658819084) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771370446980) (lf 3449251) (lf 85771370446980) (lf 85771370446980)) (node (lf 925713) (lf 123159127523406) (lf 925713) (lf 925713)) (node (lf 1745045) (lf 1062947375842844722) (lf 1745045) (lf 1745045)) (node (lf 9298276040563618513108) (lf 7453286327881157722132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 136349643374616) (lf 14295408787) (lf 14295408787)) (node (lf 4362543129) (lf 1004379691844468744) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1062972120894373958) (lf 1826911) (lf 1826911)) (node (lf 16980598973) (lf 8707773020082839044132) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537050976269) (lf 9298275991627431346204) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 945860934504169484) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 6789140484234552836104) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 8707800049377184710706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 319497) (lf 9150422830154240180278) (lf 319497) (lf 319497)) (node (lf 7584096337) (lf 1004403883113906214) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 8560090967907697573900) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 16443187379) (lf 131956025983066) (lf 16443187379) (lf 16443187379)) (node (lf 16577650839) (lf 945860937456959544) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 8560172037099036901396) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 9150449835259330035736) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 1004410478170505224) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843361) (lf 1044949475577888848) (lf 1843361) (lf 1843361)) (node (lf 974943) (lf 9002857875967457067046) (lf 974943) (lf 974943))) (node (node (lf 12684861581) (lf 116560447045686) (lf 12684861581) (lf 12684861581)) (node (lf 125358554259588) (lf 747678908379611156) (lf 125358554259588) (lf 125358554259588)) (node (lf 136905372803303) (lf 8707628889501600137224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 8707746009480191049784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 684626317392527492) (lf 3539291) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 7600923351756606799930) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 1062954526560845862) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 7748515293456293724172) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 123154966773776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443023509) (lf 9298276019115222040654) (lf 16443023509) (lf 16443023509)) (node (lf 136353804877976) (lf 1004418178241675324) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249018089) (lf 7453232293481722200100) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462601) (lf 9298239960631389061144) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029098) (lf 1062972116733624328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1062977062656868447) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 7453331375972059414570) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 1004417076045676564) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 7674692286165279014920) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 7674755365147364638780) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 8707809066472044118084) (lf 1089541)) (node (lf 12953329821) (lf 119860592590926) (lf 12953329821) (lf 12953329821)) (node (lf 7315431437) (lf 1004406082002976804) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3211631) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 123158187999296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1004406082942500914) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 7231871355800711905300) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 8264843990133075312664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 105013293342740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586269) (lf 1062957271447494724) (lf 14698586269) (lf 14698586269)) (node (lf 68727732084797) (lf 9002839860469435924516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698127515) (lf 116558702215196) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 846753702135431180) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 9002641686692668473352) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 7453367409167124955186) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1044940127917113380) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 7453223273088327909388) (lf 7584211053) (lf 7584211053))) (node (node (lf 3154239499) (lf 3219847) (lf 3154239499) (lf 3154239499)) (node (lf 1378133375436873746) (lf 117661971955796) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16443416773) (lf 860290895269298232) (lf 16443416773) (lf 16443416773)) (node (lf 8121147479) (lf 9002812830075578630164) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 100065759117336) (lf 10268876933) (lf 10268876933)) (node (lf 12953526455) (lf 738665112055087112) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 141304224653501) (lf 9003056033251550101540) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86322065875085) (lf 1425454) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197728441) (lf 1044912086343999500) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 9002956961756329164850) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 11208302727) (lf 11208302727)) (node (lf 7046750217) (lf 9150449851752004452406) (lf 7046750217) (lf 7046750217)) (node (lf 132506252353743) (lf 1004410480183771174) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731837160) (lf 7453313345080875483148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973577) (lf 8264825971336519286800) (lf 1140973577) (lf 1140973577)) (node (lf 12013838485) (lf 136354475212896) (lf 12013838485) (lf 12013838485)) (node (lf 16711868629) (lf 1062950674377728056) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 8560199058696801173524) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 117657945423896) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 909832137216704520) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101206689) (lf 1062972121565462608) (lf 15101206689) (lf 15101206689)) (node (lf 2105583) (lf 8560199068592405823526) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 131953610063926) (lf 221207) (lf 221207)) (node (lf 1468220762757849094) (lf 1004400583371014164) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 131957033582820) (lf 7453286321284087955464) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227941) (lf 8560226100085774745656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 83572548509830) (lf 3440993) (lf 83572548509830) (lf 83572548509830)) (node (lf 102816082649227) (lf 9150449853951027707962) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668838203410) (lf 1098969576328912934) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662515) (lf 8560181039900245147660) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 7084333429808762830864) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1098979476094877844) (lf 8855419056655101018196) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12765696389844703002650) (lf 1062952873400983612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445854497302812360888) (lf 9002758795676143108132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780629) (lf 105563585773596) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 1099000913752653832) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1099005867393450088) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 8707746001783609655338) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 117660629778496) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 1044940126843371540) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7453367386077380771848) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 8707800054874742849596) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 9003074060844199149628) (lf 90119)) (node (lf 2214830097) (lf 138551351017536) (lf 2214830097) (lf 2214830097)) (node (lf 128657491845258) (lf 1098983322371915796) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584194667) (lf 9002902895471056437256) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 128655344099466) (lf 136351925076026) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605361361107) (lf 882798991828877354) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 8560226075896518934540) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 119856431841296) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 9298140915524447191126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16846119115) (lf 909834883244310596) (lf 16846119115) (lf 16846119115)) (node (lf 16980599019) (lf 7674647265562168016932) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 119857237147676) (lf 10805780617) (lf 10805780617)) (node (lf 1423205656265465914) (lf 738667311078342668) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 9003074050948594499626) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 8560226109981379395658) (lf 1409392645)) (node (lf 12953329809) (lf 117661971955796) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465414) (lf 891802892548751396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 7453151215494289850380) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3277173) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 385041) (lf 9298113881832055013440) (lf 385041) (lf 385041)) (node (lf 14295916693) (lf 1004413779524010034) (lf 14295916693) (lf 14295916693)) (node (lf 16443662549) (lf 7305676346494193844244) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187346) (lf 105563317338136) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 105015977697340) (lf 1515577) (lf 1515577)) (node (lf 16980287645) (lf 909835982755938374) (lf 16980287645) (lf 16980287645)) (node (lf 14020102025499227619388) (lf 7453367401470543560740) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698373275) (lf 7896134290838605381660) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1004410478438940684) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 7231790284410349322248) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375686) (lf 7822284274044454305838) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092016033906830) (lf 1098983323445657636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 7231871351402665394188) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 138552693194836) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 891817741928415288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 8560136008302017871892) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822122132367603810436) (lf 9297996766251510611992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614297241) (lf 860280996443275272) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8560118003799113007142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805813397) (lf 131953073193006) (lf 10805813397) (lf 10805813397)) (node (lf 1153027620231119008) (lf 1098983321835044876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 7231871349203642138632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 7453331383668640809016) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 7046897701) (lf 123157516910646) (lf 7046897701) (lf 7046897701)) (node (lf 123159329751184) (lf 909818390569893926) (lf 123159329751184) (lf 123159329751184)) (node (lf 1990771) (lf 7453331359479384997900) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220153) (lf 8265096221399022469198) (lf 16443220153) (lf 16443220153)) (node (lf 16711950549) (lf 882808887433527356) (lf 16711950549) (lf 16711950549)) (node (lf 16712130805) (lf 8560235087493820203028) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 7896134288639582126104) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 945830694914506760) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1044957723190165586) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 9002947947960004640806) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 113262180548666) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1004410478975811604) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939)) (node (lf 3506473) (lf 7453367414664683094076) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 7674755369545411149892) (lf 1106053)) (node (lf 4362346521) (lf 1785946) (lf 4362346521) (lf 4362346521)) (node (lf 5436432397) (lf 1004393987374891044) (lf 5436432397) (lf 5436432397)) (node (lf 139104396091621) (lf 8560226073697495678984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 8265123232001670463546) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771796639890) (lf 936842187357421610) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528306159701) (lf 8707908114877520871436) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 7822347307946563190800) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 9298239994716249522262) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 945863680263340100) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 9002812838871671652388) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 860280996711710732) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 6789032397843495747592) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 9002839868166017318962) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 9003056054142271029322) (lf 4630683653)) (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (node (lf 131405666967755) (lf 1004413778584485924) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3375481) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686673) (lf 116562057658446) (lf 7583686673) (lf 7583686673)) (node (lf 117112149942421) (lf 1044940128856637490) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 8560054943508725055508) (lf 16712114389) (lf 16712114389))) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 127556167467103) (lf 3825655833) (lf 3825655833)) (node (lf 138553499271324) (lf 1044943972181205062) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980599029) (lf 9002893903664964468772) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537051025429) (lf 8855401011470265925660) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 8707529810309797806088) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 9002920932959310135346) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 2617548809) (lf 7084387493895012302902) (lf 2617548809) (lf 2617548809)) (node (lf 5436465169) (lf 860285396503117862) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 7231889365801174908940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 12685090995) (lf 136353804124246) (lf 12685090995) (lf 12685090995)) (node (lf 14430134423) (lf 909828286174543928) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 7896071238244798824472) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 1004403881100640264) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450596896) (lf 1099000918181838922) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007727) (lf 7453331373773036159014) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 105565330604086) (lf 103914386137229) (lf 103914386137229)) (node (lf 15302557893) (lf 738671709124853780) (lf 15302557893) (lf 15302557893)) (node (lf 8121032807) (lf 9002758780282980319240) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 7453367412465659838520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677860873) (lf 3391835) (lf 1677860873) (lf 1677860873)) (node (lf 860169) (lf 9150539923744552026166) (lf 860169) (lf 860169)) (node (lf 131956429430928) (lf 1004418176765280294) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986896947) (lf 7305793435686459179020) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697043081) (lf 113259361976336) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684927125) (lf 9298122896727891165262) (lf 12684927125) (lf 12684927125)) (node (lf 136354475983060) (lf 936852082962071612) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018101) (lf 6789149506826970382372) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 8043744270026546003992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 1044957718224109576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1099000918718709842) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 7231925411090868355114) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 123157785346106) (lf 1269911) (lf 1269911)) (node (lf 126458200121478) (lf 909808494965243924) (lf 126458200121478) (lf 126458200121478)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 8707746011679214305340) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8560226106682844512324) (lf 1204359)) (node (lf 6510092321) (lf 2064508) (lf 6510092321) (lf 6510092321)) (node (lf 7315529797) (lf 860288694903832612) (lf 7315529797) (lf 7315529797)) (node (lf 138554573168874) (lf 8707908112678497615880) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1062942977796333610) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 7674584206371291693076) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 9298276037806919712880) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386011) (lf 1044957722250641476) (lf 16980386011) (lf 16980386011)) (node (lf 9298289549712696230074) (lf 7674674287159932289060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 7822284264148849655836) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 860288693293219852) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 7748263089678137262088) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 8707709977384637136946) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 9003056058540317540434) (lf 11074084997)) (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 945860936114782244) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 6789140486433576091660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798148) (lf 3506553) (lf 85771571798148) (lf 85771571798148)) (node (lf 7583834129) (lf 131955220676686) (lf 7583834129) (lf 7583834129)) (node (lf 16443416773) (lf 1062972119552196658) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 7674647256766074994708) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 666607518017028104) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1098987168514957382) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 8560226089090658467876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 100067235512366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 945832893937762316) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 6936714436824497684488) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 9002947954557074407474) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 860199) (lf 105565330604086) (lf 860199) (lf 860199)) (node (lf 6510223377) (lf 860290894061338662) (lf 6510223377) (lf 6510223377)) (node (lf 141303419347153) (lf 8707664920497642422284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 12685041829) (lf 136354072559706) (lf 12685041829) (lf 12685041829)) (node (lf 135804116164807) (lf 1004418177973239864) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 8707745989688981749780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429659287) (lf 9298023787849274884120) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487963) (lf 891817738707189768) (lf 33539064487963) (lf 33539064487963)) (node (lf 17248821457) (lf 1044949469739343952) (lf 17248821457) (lf 17248821457)) (node (lf 115457138689183988937637950) (lf 8560172046994641551398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 117659958689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125358554259588) (lf 1004393986301149204) (lf 125358554259588) (lf 125358554259588)) (node (lf 136905372803301) (lf 9002776794681489833992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 7674755362948341383224) (lf 3490079) (lf 3490079)))) (node (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1342130966965370923) (lf 7822284280641524072506) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12470512453668972429395) (lf 1062940778773078054) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577896691) (lf 8560172032700990390284) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674566190327676371080) (lf 131951059927056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 846777896962130068) (lf 8265105231896812109908) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136354475983000) (lf 1044938474623066172) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956185273) (lf 7674593222366639472676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893321) (lf 95667980976156) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 1098953083654234120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 133056612319460) (lf 1062977070374420584) (lf 133056612319460) (lf 133056612319460)) (node (lf 2105473) (lf 7453367404769078444074) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1572928) (lf 1237135) (lf 1237135)) (node (lf 6107521035) (lf 945860935041040404) (lf 6107521035) (lf 6107521035)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 8560199080687033729084) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 8707908145663846449220) (lf 872488965)) (node (lf 15100813469) (lf 123159127523406) (lf 15100813469) (lf 15100813469)) (node (lf 1495254455284219916) (lf 882810541331480612) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7584210991) (lf 6272559594774731063308) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 136352327729216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1531287650685304852) (lf 882803389875388466) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13724936103172250566740) (lf 8707610881700160389140) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1220629) (lf 9297861658262689251352) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 105014367084580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980336797) (lf 1062972120760156228) (lf 16980336797) (lf 16980336797)) (node (lf 70926889558125) (lf 7231970443788607258660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 117658213859356) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 1004406080392364044) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 6051198663690790535176) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 7674728338052042227762) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297862) (lf 1044925280483532836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084186217) (lf 8560027917512914272268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 3375485) (lf 5301723147) (lf 5301723147)) (node (lf 1378164161762451474) (lf 119860995244116) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 14295802005) (lf 1004406083345154104) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 8560117993903508357140) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 7600878297068635340824) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 1004392885984198664) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 1004418179181199434) (lf 1843423) (lf 1843423)) (node (lf 17249050813) (lf 8707628905994274553894) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537361557) (lf 113261375242286) (lf 10537361557) (lf 10537361557)) (node (lf 869299194305118368) (lf 1044957718492545036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 8707908135768241799218) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (node (lf 466981) (lf 9298023804341949300790) (lf 466981) (lf 466981)) (node (lf 123709085573265) (lf 891817740720455718) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 7674674273965792755724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140957193) (lf 9297843639466133225488) (lf 1140957193) (lf 1140957193)) (node (lf 16443138213) (lf 138553498501216) (lf 16443138213) (lf 16443138213)) (node (lf 14430150809) (lf 1098983324787834936) (lf 14430150809) (lf 14430150809)) (node (lf 13872496543863466164280) (lf 8707773011286746021908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 119856968712216) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 909801897895477256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1098992666073096272) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 8707773021182350671910) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 136351656640566) (lf 778267) (lf 778267)) (node (lf 1468229558850871302) (lf 860288693830090772) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136355080093924) (lf 7748434226463977652232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260709) (lf 8707908139066776682552) (lf 3260709) (lf 3260709)))) (node (node (node (lf 83572548509828) (lf 3473761) (lf 83572548509828) (lf 83572548509828)) (node (lf 129205167055019) (lf 9298023806540972556346) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421138) (lf 1099000915765919782) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880275) (lf 7674755338759085572108) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155217544) (lf 105562780467216) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1098981675118133396) (lf 9298167936022699835476) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12765696389844702937114) (lf 1098983325056270396) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 8560054952304818077732) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094446217) (lf 1277980) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 860268902083624972) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1099008064269221996) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 8707755008982864412714) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 119859653066816) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1044916484390510612) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 7748515291257270468616) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 9002947960054632546364) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 7453376426261984362564) (lf 155655)) (node (lf 4362346525) (lf 1687630) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212746) (lf 1098959680724262932) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8389533805) (lf 8560199052099731406856) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 1053944579064422538) (lf 138550948364346) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 1004410480452206634) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 8707800028486463782924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 123154966773776) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8855446079352376918102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698504347) (lf 1004413780731969604) (lf 14698504347) (lf 14698504347)) (node (lf 16980599003) (lf 7748434241857140441124) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 123155772080156) (lf 12416458905) (lf 12416458905)) (node (lf 1423205656064114716) (lf 1004392886252634124) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 7231952437086679138354) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 8707800062571324244042) (lf 2483134469)) (node (lf 15100813457) (lf 123159530176596) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 1004411579561197604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3309941) (lf 86321394720907) (lf 86321394720907)) (node (lf 925743) (lf 8043744292016778559552) (lf 925743) (lf 925743)) (node (lf 14295916741) (lf 936846585403932722) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 7453250299084138692628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981044251920580612) (lf 1245208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543159) (lf 107764958093380) (lf 4362543159) (lf 4362543159)) (node (lf 138553499271380) (lf 936857580520210502) (lf 138553499271380) (lf 138553499271380)) (node (lf 14020102025499227553852) (lf 7748515306650433257508) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8043618171440365453450) (lf 8265096193911231774748) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 891789698409218060) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 8707755013380910923826) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 9298023799943902789678) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1098968476817285156) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 8560036924712169029644) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248573974) (lf 891813887665029176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 8707709960891962720276) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 860285394489851912) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922192) (lf 1062960569982378058) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1056887) (lf 8707691956389057855526) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 136351119769646) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1098955282677751820) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 7674692312553558081592) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 7046733833) (lf 136351656640566) (lf 7046733833) (lf 7046733833)) (node (lf 131955422773392) (lf 936853736994242598) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 7674692288364302270476) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059469) (lf 102264245534736) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416491669) (lf 9298113889528636407886) (lf 12416491669) (lf 12416491669)) (node (lf 15101239449) (lf 1004410481660166204) (lf 15101239449) (lf 15101239449)) (node (lf 16712130793) (lf 8707908119275567382548) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619751945) (lf 9150512885654113337368) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393259) (lf 1004418174752014344) (lf 138001394393259) (lf 138001394393259)) (node (lf 1594336947366314084) (lf 1062964968028889170) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2056383) (lf 8707908129171172032550) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 116560715481146) (lf 1319055) (lf 1319055)) (node (lf 126458200178887) (lf 891817739512496148) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742795) (lf 7674674271766769500168) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 7674728343549600366652) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3178813) (lf 8560199085085080240196) (lf 1138821)) (node (lf 6509830169) (lf 1835104) (lf 6509830169) (lf 6509830169)) (node (lf 7315480645) (lf 860280998322323492) (lf 7315480645) (lf 7315480645)) (node (lf 1135039063399416036) (lf 9002947931467330224136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 9150666026733141884986) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089990970819895442) (lf 945860936517435434) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727597867109) (lf 9003056020057410568204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 8265096187314162008080) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8855446081551400173658) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1004418178778546244) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 6936804524210208047140) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 8855256896282189807644) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 765688908842614796) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 6936606350433440595976) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 7231970451485188653106) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 9003074068540780544074) (lf 4630814725)) (node (lf 160535408844804) (lf 123159664394326) (lf 160535408844804) (lf 160535408844804)) (node (lf 114912858300559) (lf 936853736860024868) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 9002677717688710758412) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 3408249) (lf 79174300680324) (lf 79174300680324)) (node (lf 532497) (lf 117661569302606) (lf 532497) (lf 532497)) (node (lf 1745093) (lf 1044957721042681906) (lf 1745093) (lf 1745093)) (node (lf 16980549861) (lf 7231925398996240449556) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 123155503644696) (lf 10268876947) (lf 10268876947)) (node (lf 8120639543) (lf 129755190755423) (lf 8120639543) (lf 8120639543)) (node (lf 138553096568988) (lf 1062958376529264710) (lf 138553096568988) (lf 138553096568988)) (node (lf 16980599021) (lf 8560181053094384680996) (lf 16980599021) (lf 16980599021))) (node (node (lf 18143888187405) (lf 9298122869240100470812) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 936853735249412108) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 9002677715489687502856) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 7748569357542543196210) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 7046750245) (lf 7822257256844736544822) (lf 7046750245) (lf 7046750245)) (node (lf 62128917192783) (lf 1004400584578973734) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 6936777489418304241676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892706443) (lf 3441023) (lf 13892706443) (lf 13892706443)) (node (lf 12416606373) (lf 138552827412566) (lf 12416606373) (lf 12416606373)) (node (lf 16577650887) (lf 936853738202202168) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 8043645190834743672856) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 882810539452432392) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843409) (lf 945870277333106768) (lf 1843409) (lf 1843409)) (node (lf 1007711) (lf 7674692302657953431590) (lf 1007711) (lf 1007711))) (node (node (lf 10537312397) (lf 1490998) (lf 10537312397) (lf 10537312397)) (node (lf 14228693124) (lf 1004392886789505044) (lf 14228693124) (lf 14228693124)) (node (lf 8121098345) (lf 7231889363602151653384) (lf 8121098345) (lf 8121098345)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432583) (lf 3440987) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897673) (lf 8043744286519220420662) (lf 7046897673) (lf 7046897673)) (node (lf 1728595) (lf 1044940128051331110) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 7453367388276404027404) (lf 8255332435) (lf 8255332435))) (node (node (lf 114909770817677) (lf 116557896908816) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443220133) (lf 8855446074954330406990) (lf 16443220133) (lf 16443220133)) (node (lf 123159665344664) (lf 945860937725395004) (lf 123159665344664) (lf 123159665344664)) (node (lf 16712114409) (lf 6936723459416915230756) (lf 16712114409) (lf 16712114409))) (node (node (lf 84122774184073) (lf 8855401009271242670104) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 1062954524547579912) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1062977062656868415) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 8707691958588081111082) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 131953878499386) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442438) (lf 1004413777510744084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 9002893916859104002108) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 8707800059272789360708) (lf 1204363)) (node (lf 10805813401) (lf 116562057658446) (lf 10805813401) (lf 10805813401)) (node (lf 5436383245) (lf 1004403882979688484) (lf 5436383245) (lf 5436383245)) (node (lf 138554371817700) (lf 9003056017858387312648) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3260781) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1098983323848310826) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 8560027921910960783380) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161240211) (lf 6862891440528599253016) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 105012488036360) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101288605) (lf 1062957271447273535) (lf 15101288605) (lf 15101288605)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 8265006121918684200988) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 1004403881369075724) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 9002857882564526833714) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 3691372583) (lf 131956428636256) (lf 3691372583) (lf 3691372583)) (node (lf 113813078204559) (lf 945846088077295652) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 6936714439023520940044) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 1369155863667130384) (lf 136353267253326) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 14295802005) (lf 1098983324385181746) (lf 14295802005) (lf 14295802005)) (node (lf 8121147507) (lf 7748434233061047418900) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537345173) (lf 9297942723055982067736) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023577) (lf 1004384089891045384) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 9002947946860493013028) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478020867438799962132) (lf 102266258800686) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 96718788228421268288241696) (lf 1004418175020449804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 7231862342004387381256) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 8560235103986494619698) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 9597689991) (lf 9597689991)) (node (lf 3825524745) (lf 7822284278442500816950) (lf 3825524745) (lf 3825524745)) (node (lf 7583965201) (lf 882810541465698342) (lf 7583965201) (lf 7583965201)) (node (lf 141303419314385) (lf 9002812825677532119052) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7600842263877932630150) (lf 83572547584016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041813) (lf 138553095848026) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 1044936275599810616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 9002893894868871446548) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 113259898847256) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 891787499385962504) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101206689) (lf 1044957723055947856) (lf 15101206689) (lf 15101206689)) (node (lf 2105595) (lf 8707745999584586399782) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 119858981978166) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 860280997248581652) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 6936777487219280986120) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 8560199078488010473528) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79174032212100) (lf 3375457) (lf 79174032212100) (lf 79174032212100)) (node (lf 1342130966160039946) (lf 7896071256936496496698) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12470404365078758055954) (lf 1062972118746890278) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846332147) (lf 8707745985290935238668) (lf 16846332147) (lf 16846332147))) (node (node (lf 936828446616682632) (lf 136349106503696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675520901284) (lf 8855401042256591503444) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136354475966616) (lf 1062952873400721468) (lf 136354475966616) (lf 136354475966616)) (node (lf 17249018041) (lf 8560036937906308562980) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 100066027552796) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 1098983321566609416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1099005865245966440) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 7748515309948968140842) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 113262583201856) (lf 1564823) (lf 1564823)) (node (lf 58829174300683) (lf 945837291984273428) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943819) (lf 8707709954294892953608) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8707773033276978577468) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1409359877) (lf 3522881) (lf 9003056050843736145988) (lf 1409359877)) (node (lf 10805780625) (lf 131955220676686) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 882795693293994020) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 6567707499954620760076) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 7896134310629814681664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1745107) (lf 1004410480989077554) (lf 1745107) (lf 1745107)) (node (lf 139104933028083) (lf 9002758786880050085908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 95667712540696) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 105014501302310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386005) (lf 1098986074036666436) (lf 16980386005) (lf 16980386005)) (node (lf 70926889558077) (lf 7453331372673524531236) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111123) (lf 119857237147676) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 882782497342480396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369543845) (lf 6124985639985762959368) (lf 15369543845) (lf 15369543845)) (node (lf 9482761497348356702400) (lf 7748515314347014651954) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 100067236438150) (lf 138554572243056) (lf 100067236438150) (lf 100067236438150)) (node (lf 8191291231262545068174) (lf 1062954526426628132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 8707601870102859120652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239495) (lf 3391869) (lf 3154239495) (lf 3154239495)) (node (lf 1378164162030886930) (lf 123159530176596) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16443416725) (lf 882810542673657912) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 8707691946493453205524) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 8043600154838469885976) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 860278797419986952) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 1044946171204288575) (lf 1827035) (lf 1827035)) (node (lf 16980549869) (lf 7231925408891845099558) (lf 16980549869) (lf 16980549869))) (node (node (lf 103914386186381) (lf 116559910174766) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1062954524816015372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 9003056040948131495986) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 11208351879) (lf 11208351879)) (node (lf 303113) (lf 113261912113206) (lf 303113) (lf 303113)) (node (lf 132505178595473) (lf 891803992060379174) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 8560117989505461846028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5435957261) (lf 85771570872336) (lf 5435957261) (lf 5435957261)) (node (lf 16443138197) (lf 136355548954736) (lf 16443138197) (lf 16443138197)) (node (lf 16711950551) (lf 1098979471933562936) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259417144) (lf 9002920916466635718676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 123155503644696) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1004413776705437704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 1099000918584492112) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 9002920926362240368678) (lf 2105535) (lf 2105535))) (node (node (lf 778263) (lf 138550679928886) (lf 778263) (lf 778263)) (node (lf 1468229559387742214) (lf 1004403881905946644) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136355549880550) (lf 8560090965708674318344) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309861) (lf 9003056044246666379320) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 102266259726474) (lf 116560715481146) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410953392339) (lf 860288695306485802) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 8560199054298754662412) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 8265006115321614434320) (lf 1204243) (lf 1204243)) (node (lf 1098981675520786580) (lf 8265123247394833252438) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14698569931) (lf 1098981670956818492) (lf 14698569931) (lf 14698569931)) (node (lf 8389615675) (lf 8707628904894762926116) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 113260167282716) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 666609717040283660) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 1099008059235991647) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 8560199070791429079082) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 123158187999296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491869899) (lf 1044957719029415956) (lf 128657491869899) (lf 128657491869899)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 8707809062073997606972) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p34119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdca1b8c3ad06e1413604a904c89af150426b431b875e0c6a18fc3af063d0e361d6838c877f0eac1df43c187560f021dec3ab0779144629f8510a3570d148bb51a98b32437a880c21b220120ee1d7883aa34f00f482d44c1808213028d2c6290cc1468e08182bd21ea04a28d0c0fb00be090a3e5c5350a9621e446087cb074a063c84c81b9016e027c079519f82d6467643d87c791661f1a14ec23f048a16f414e519b805a0f228ccd14f0251465e08291508fc722cc3f14869910221a23ffc8b30ffd465602f81fea32718a432d5191843e03ea8c7c19903a9463634c918b8792462641588a6a30f040c8a8518584360f0a8c1c221078546063df88a687ab165c1ea517f8c1618342ba42978ee60a5c0ff517d80ce170c1f7517b8e121c0c165517981a2033400c5177875e1b1c0a9831ea2eb14d43c4854aa2e71e2408f915521b645aa49dd173066624ea8b9c947065a29528b8c3b1019242228b7c035227a15a4119516d8b7243940068244a2d7081c1be818f036d45a624d84992031459e0d180c503fd45962c685dc8f9f20843e75163843e062a8b0c70906e5153629a854ca2bf00dc1e9515d8a8214f4276515b8b7217728acc6250c4615d28abc87b116322cc45851558a6a08242a5493986720cbc19a89389beb37d46cb81b31b55454e2dc85d89d07103c20d8e82a21b167c8865151805a049c8a7d10f07914536342914c9283296c4a0514ba296262a800cc091ada125c6914ec99d92400424b8feea29b0464246514b94060df44f84375875a0dd28a4c1e303da062a039c03500b601ca8a3c5e90102159c13b888d0fdf20543f74a5b86660cb452d514583d607e40c5495380860f524a0c941064e254a8a1c10f091d450689c913ca27f150429e84f0a27b016c122513b8a7e150424451398b8216f43b95137842e062a89ac10f091944ce3848374a1931e3486451318f220f0249dc93b064e251a897c5b707d544b62dc8240a2570eac110839907810dde1d68376a2530eb43848376a24f17fc04e8284853f0ec414f51258756086c1de512385364486318862d0ae9447e0408278878b1e741e2511d8afa0f2288dc0df01c236326e5cdcb04aa385288cc08b04f120ae43a882aa22f041401584992136445684a81268f7f21d43df51138b12215c45c88a322230ce434c510f905a1f0640a87c0a21b010c119510b8ade15c438a50518b864142884c58d0b72409a220c53d08ba032c220510787561e7411483c0a20b1e7411483c2a207032407c5101873643fe3c883c2a1fb1df41db50fb844a0f0a87cc581004208ba87bc5850bd2020485382770fce1f6287ac7f30f7143ce813878b0ee543c611380b4a1df1ba437a8772a1db022c13b47f391721fca07ec607147503de07e81e701ed23ee15382b111f543ae87585890b0a4082875cf2b0b023cb2874c5750d3e183a873c11909210c1e1d38306a1cb164c11950e386164142870c59321bf00ec11950dd8126100286dc87921b323043e550278e0a1c0c2ba500d844a02d606480fa816302c400780b49d0f024c2014e7d87561e5c1a183c49ce339f480b8e71201939f673e8411081e3a1a73ed027083639f286bc5fb07fe1c2c2ba50d587560f12738c413081e39c283bc54301aa41da869c0930809434640e887f910221fa867c22501f5433601c907d0031432e1d687112193188c3b950c78a7e0eb43898772a18b01041e850c38192089407950c1893642fe0818128a17b16c402a83dea177067400c50b981da01da85bc6290cbd42d607680aca1671c243b950b183a602ca857c7a3104542b63a18614a15715a41f550a98ace224c45c8884a14f009c11750a586ca07fa413c827112b22ac44a50a381d602aa850c7210d351eae3d588a50d3520ee368815f063d05e641d88b90fb105be0bc816f03fd427e328864b0ee5427624c81050251426e2c4822ea13308240f0854b0fa2232c43b5097825242563ee87bd913a1ef2849c14b0d7642460b686df211f1f2444088b4a11b189c32f508b8bea15d2844c629053d01f61d381490d7a0c2436f87fd119622b203dc07d001a01ea843c6e70de71bcc3b950858b72420e187866380c6091232ec65d0eb6198a840c5ff013a100a83fc71106e541f6085810903fd41ee2c885971e7141e63f988b9114541de3198440a0eb0ec4319829ea0e70ec414e50718a8618cc222506f8cd20af2836c153067a062a835c543088120de43a8836905f22e441d47a38f4620ba831c00320c51f9e45c87e6a0d320c441e506782aa07fa832c5e90bce3dd242ec7ab10b922462d483dc8f4f1e9c448506386a619a415f47f78f561fda418c7a71061418625b83cea0bf167c1e8505d8b26167c2cc901c8983166c260505b8b220f42260c4c107a50a661d88298a0b312dc1e947b78f6e38e42c88e3ca0af1fd43f4c8ab0fd11ede2c9859f1ce9186645087b682bb05640ae80188c2b18642b58614a0ab056c0ab8018829f05440a7801887870eac1e150538cbe1634330505180ce09121c6c38d04360f0a827c805119622f2826c29104fd412e0cb819b08093f668258fd908363f32825c41308223f4a824c41b1fc9411e3af875703320dd2822c6450c8e3ef2821d04112132b6422a8908a083114c2258ab2a07f1d7c3ae903d80be018c0ff503b807a0f5281cc215076d) (ReplayFast.packedGroup 6 0x430c06492730eb60a7c02d879d0f361d743ab8775044a18c40359103088e49ac1d583bd064a0d1c19d913d0ade49f4107854d10f61f1c922852d24f24a0493b5245a48a06940ff814702d949168938285002e026446092450a2149f6064829f227a15bc8288235088e49f413d9281250607fc0a3927ea5070694202927aa503066493c527f864a14b40d283750572151c43d87ff060a248293ed12724f7111423152798282075293bc197050949d686192730f2e1e7411280c90c6249d4893838b077a0d1c27b5275a206430c06492730eb60a7c02d879d0f361e5c3ae82250c620eac276846309ee0554222834700e207fc828883b01320b0c00c5273844a03248618631078643541c58347067649cc14f805b227a15bc142800f00f149ce06482930c5a49c6007926f802601e2936c781233b083c8ce4631a0e60a643ad863121aa0cec89e52618f3648841c582850ade15ac2fa9260a4d70e6487f52698676499e14e9265801a004c0595263868e062a930c5dd2325497e1d6819903fd49760cc8376a4b71d5c386871120a615d292cc63301aa110a920c14d248148ee04885f5050548661418095012203e21cac3952431477e38091de9203112422a89008bc348ec0dc45df8bbe15a42f0525787da111292ac0d104720a7a929c0310155490e3199242a4a30354233524f8bfa0a12926c20908a64812925c7c91001212e425887ca493083c891d1b122461c92464c8031191459e3bd9166a48f45e414f524588fe0582921c0d5053d490635f8306a47f41dc89391bca47b067c0ff523b8f9a202a463c18f0dfe231c0dc52398f8e1f4291bc7cf0e4948d61d288050f5e0d740a382b9063d46f606a91bca46700f41ea5215875a4852918d123236148be0f780faa45b00dc1e7522b83f641aa914c1110031489e0d28374a3e347c41e4522580b60062911c5930bb948863cd90faa43f1fdc3d4521b831e486a90ec195032e006290dc38123fd43fe11290fea433066489452178d921dca30fc3f30c3e109a90ac70d06ea19fe33f8772a427086c908c79b0785483e3ad829ea41b1c441bb520b8f421f641175209831e0df40dc5207870247a230cc61910fa1522902c77b0a99480e3b18376a403063c8ffc6ff06bd47f62fa8280a3f7166c1e950678a82419a8fcc79b0cc147de4528818826b171c8c9412d826a04b400c51f590fe151a8cec54d233a05b28f9c03d079d18b614c829f0c5a0a128f8c7e1105947be0fa818a89fb1c041f984fca3db415419051eb8e2614428f4c18f041221e486c80a30371479e10f80f2a3cb054c18f51e3807202b2463c7270f9f1f3c46351e1844e032c07d51df832613f28eec1530641476e02d8242a2cf459c2a651d98b72090a8ebc597079947562e183eca3a7047c0db51d1819241ca86dd0db0371473e06491bea39b43442a651cb8b1e17728e4c0930165471e0dc91c5a1b615323e2d0d90f89470e3e4881ca38305c40ff447183221bf423884faa37f18a483951bd8c6641ca8ddc0c900ed46e62dc913ca36f16dc2ee51b58b220f328d9c85d1051459e3939123914a21e288ec3ab078943f63f787d6a1db015c02c81fea1d31eb43ea50c984424352860c1e1111942e63138442a133161c8c650398b1a454a4a0c6270cb124e63bd91b091f7367424c8dbe91ab18a414d48d386be234640688828fcb21fc3f247cb84121f2a14bc3b1052d233e2ca90e8919b14d484c48cb8762448a2a5c7810a9501f6198807c918314fc8b348bf80464472382c705219122ee49c894091730acc47d48b3874643f2455c5ed21d922863cd865e910300ac84d4875805a4302438c03121710c261d38308860b0e9c1824821874640e21dbc3a3076d13f629b84fc884f14ec21347d390421f4a40fc821103d2036410880c9007208440141e1910207823e6c8810f992136440884c902b220443847c991021f22005c81500151f8640a87e08ff720543fd47ad90ea1eb23dac8750f69217e43a885e913f228444f484b9142212a433c8b310cd229646088be90db230443648639182218a422c8c11089201e46088069113232c44447af91961eba423c8cb108d201646588048ffb232c3fe489d913a2292409c89d1025214e4558852907f22ac41f4811915620423f8c8ab0fe11ece45587b28c4322ec310485191762142442c8b911091e8645c87a090af22e442b475591a21d52464c8d50ea9226e4668754911b234c3aa488b919e1d52444c8c90ea9188644d86208acf22242b34887910e159a442c8850acd1f5e44685668fab222c2b341e18faa07823e9c7d703c11f463e981e08f5f1f440f0400b8f5e002a3d6c7ad00151ea63d4800a8f4b1e9400547a18f42002a1adc3a506b50d761d2835c86bf0e941af44fb8a6e13ea262c5390989131e29c84c6884b14ec21244298a7610a28d8c5350a95151e29a85468a9314d42a45175842a45d28b0c3ad22c144c61d59130878b08a41e25133875a44ca895c3472255438e2e190e2a23317b488c5103844a440a873c68521cd46be2c290a6a15701748555089876242228d6c03d07a141662c89058a0ff0eb483f507b8b3e41ea830c04120c10a6e1d8829a85430ec415044458a86111221fc543087d10f62a1843c8887150c221431d875e0c72190c3af06410c8e1d7832286f30eb41bc4373875a)) (q (ReplayFast.packedGroup 6 0x6d411283f3150603240eb8091250e49ac2b7856b0bea091489e90df22a600340598397220a2c4c2e7841c918f44141e2839707160cec93e4305836a0eac182833b078a24ba182c22507e62a0c06481d701224a1c18288c7050a17d446948c7836a089406481d701224a1c1d5838b220a0f0c48d80a903322642182c1b5044a03240eb8091250e06a41828285071644144974305812249ca0dac225036a0d1c1f9830524d6231c4d88607126926c60da8347044a0fcc54183051261231e0da8347044a0fcc1828a831262231c0d482250192075c0489287036a0cec828834707e60c14541926b146a18544d885cf126528d62dc8ae0936306a404889b101da10744d9c0b30462437a4d8d03124b2113c49448d381220a14499856f0ad6173c89e90df22a61072463c1b506760d1c11283f3060a2a0c06481d701224a1c93588c707860e5c48a48c7877624d411283ab122a1d743ab8091019202a430a899114d2066414289330ad6437c8a9927f083a173c498441d9c2a097c79c41b583ae024411280c9250e43543ac83bd07160a142b785e1201a111c1f98a830ad6454c86f839706f61d743ba8305052609cc04f926b131e234c20e800d24aa40fc914818d023a231c10491c50369231e4c5832f12ed2116545898e8ea3162c1e4441d8756433420e82448bc300c402d9289227910760a9926287e70d243cb90d486b70e04463430595222a3c54185e10ea20d6c3bd820f044a03240eb8091250e0a4c11a809f147a262c4d8838b07860ef43ab833b20a227740a4924d08a621ec43c87ff108a10741f88445060a288415c83f306ea069451a49b1936226ca548c2250192075c0489287075602a41cb912507860cec0e08990951f2a0c3a8835b0c0e28f24d8c9f10702262a2f0c75106b6083c11280c903ae02449438273013e0c9486a83bd0f2e1e6c1bd839707160a142b585f521be454c545860713622a3c900818f0bc12a2e135825d1e7126ce4f888c713151d4611280c903ae024494382930da626cc541875121aa0ef43ac838b050a15bc2b590df22a62b8492a92890062294619c898f931e09b412f8f16931f37a41308db28ea31b4c54189b306b61dec10782250192075c0489287046a09cc192833b14a2263c1c587509507075c048926094a3083c0a48631100221fc3e4854d02da111c035900c931f2a2c541898f07022942541c5cf0ef6114c30391b110f621f4458889f15061b7a545ca8b0b9e1dec8d8887b10f222c445286df0e96181c3934a8b8ef6263c528920111a246c23a8c22507861d743ab92110192075c048928706760c944d9835b0ef6083c11a926b07562a2c006803100760914806856f0b72111c2a6887b0ffe18c44ed820f0ef6153443e889f10f622c43e3854502c6173c37086df0ea214c42968649248a1c8412f8f209517075c04889b301652a0e3a8864893670d6c3bd820f044a03240eb8091250e08d41d580a9072e44941e19211064a0cec3ab875d14d24034223854d10f61ffc458863113b626440ca819903760a142b5857321be0b2c17e86890b9e1b824c8c75d0eae40fc0ff824515b62a0a1adc2250192075c0489287046a49ac1d5899106b602a41cb912507860cec1a487570eba29a44d948038a9a18c4401888294d3016c89e80190ade06541428adb03fd26ce534900c9323075c048926b044a1dd43c2878121aa0d249308b1486b7083c11280c903ae02449438293046a09cc04f926b07564a1473e833b24aa43541de87590eba0dec1c582850ad6437c866928900624034223835b063e20ec17d81470d12153443d88b113222a2c3e589b3135d2a2e54589b3867247d24c8c9b30f962a421adc37b041e0ae418981ff031a153443b8879100a43641ad81b913214a2682a801905860c7a943c29f0eb60f0c1c5862ca50b075c04880c9044a4a141e187570eb60a7c943900d0062016c89e80190ade0a140ce82c706e94a1e112928507861e5c9358a69888e29a2942c1d7012203241c5862d24fb0a14939c56f15c3091400680b294d32b84107854d10f61ffc3188a68a19b02448665257812202ca538c07d14e103f607e8a36a453053c93150dba1b646c24afc3311509234e4918915126a063c10492050dfe234a318c33102921af418441d7844a03248618631220649ac1d592730eb21d6c3ae87970f361e7414f81d712be0ef41c58a39224e177c02d927d050a15bc122925703da0c7c161801900e248a292bc1ff02be495c231527d80b6003c04c81ff00f2118c0a99051088948a630a892f146e0ce407e85cf1fb9257e0eb92730f2e1e6c064875b053e1e743ba895e95b709ec914837492bf0cec1a3823512be2b6c56c8a6594ca173c03e5277833e006293ac15f09ad47fe107816ca3eb1aec36d4a878292052c4ea4a85829249b2541c56f05091d360ca81d48227045c08981fe83af430c06492730eb60a7c02d879d0f361e5c3ab8775044a18c4881926b24ea49dc1cb838b0776449c0eb8463088a170c26e83ec83af449c1bd80c9053e016c139844724fa08ec0eb91f51015075e2968a830e9a075c104891723fe2472541c52d041e1d362238463088a0fb423f883b0a220ae40c6835b150a2a1c541854d10fa227c30391670e9a173c3245283806e01e2940c93524ff181c498527da24e414493d5277a4ea) (ReplayFast.packedGroup 6 0x40fc34d51178926126c8da8c56a07f294c605802b0b8e1a64093877700f929365298c0b039a00ac11787dd113a1f7c3df85c7075a0ebc1d582cd11524a3462a8c6b213a126488b869b0d321c7c1c0807d1499252e3448a5318160734015822f0fba227408e8c5105f622a49468c6b0932445c34d81690e2e2cfc81f894b17114a361d683af2517046434282caa07f40fc639858d2172315c20b841118ce318c32990598be6183a81fc41b18ae29ee2c890b89297294c34481cd023a0bec45482ff181600ac11787dd113a0eb41d581d312961a6c38b839e9297126c53d48a9875a0ebc33286670596046463542f18a9e13da0e6cbd1207e31cc9468bd100722f444a582d7189a0bc463c866914a6302c2c482e318a20eb41d783ab039a0e7c38b89cd065e1a5445487e120b208bc0178c56a07f4a2c4a582d7189a0bc463c866914a6302c2c4822f0fba227481f86950e2e252c1d683ab03a20e7a81fd28b12960bc463c83ab207e1a443a18a04a07f0bc463c82e318a2294c6058589045e1f7444e82d7189a19a41d683ab0d361c5c81f8141073d40fe1d783ab065e295a4a5ca5318160eb41d78c552536313416882df021a314463c82cb0b12199481f8995251608bc3ee889d251e252c34c528b94a6302c00d802f2526315a4cac3ad075e0434165868518d60b7c9458c7892970eb41d783ab0d2212cc53a8a5707020cc44ca813712954a3e1d683af021a0b2c3428c6b0cca294c60582df18f2162434d928b892a315c87cc04120b140fe94d8c4d075a0ebc08682cb0d0a31ac3328a5318160b7c63c858905a2314462a87670ebe0eac63987450e42297487c87dd113a1a5434d83310926125481f8954a1f331cc5298c0b18f243e49478b3e989717a49458c4aa5472254304529b98aa416c94d8c73251b4a345c4529ba2463152949c58d07a1448e1d683ab13c24a74891528d8836315c2c8928ca297117c07d505b875a0eac4f0929f2245294e82d803b21ca294a53dd1a718ad294e82d929f18964a6c62883ad0ebe0ebc3b683ab18de4a4c5e882f305b60bb463c86fb189a315436c914b06a6294c09b8a7b065224ca949d29b18a24a8c94982ef076a3152949d2a318de4a6c628875f0eda31e437d857b0db231e482d929b18a21d9c3af910d2352315c639802d09364a4c62682d518aa1d143908a40a5470eac4fa529f875a0ec493f505b97124a7c1768bd1004a0bbc63c82d5189a4a6c62892a3254e416c637857b2526124c24d8c572543010c2cf83d2a0b74a7c95192a717120bb45e8802505de31e416a8c4d253631442c9905b25424a4a953d29b18a20ebc1d58a03254b0cbc4e652a397124a7c1768bd1004a0b5462682ef18f24a6c628875f0eda1bec951911120b70bbc63c858718ae010c82d52a385de4a6c3af876d0df6164c63c82ed17a24a86249849b12a6315a94fcb89253631441d681e903e20ebc1d58c55253e0bcc5e881d5036625dc4bc897b06560dfc8a586a913194a7e5c48c55253631440f481f107564a7c5e881d503660ed44bd529f98f24a6c628875f0eda00fc8728c6f0df61b641d683ab22964a7c09b8932a53f0ebc1d58a5aa5370b8417482cf05ce315463c8c4d17a24a6c5c4929f221a315a94fc1b30cd2040c43a87b90fe60afc20d835318e6312c94ec3ad076247f294ccc6f18f231543b387710ebe4a6294dc03b05d231e41708c550ece1dc43af90e5235231bc94cc65b18e61d1494bc641252b1c8451f52938cd2040c94882bd0ff21fcc3df88a3024e0cdc34c529186560ca494851118cd2040c94982bd0ff21fcc3df88a32222049a949c32d065e4a4609391810d314a3e62a8c5118f21d9c3af83af075631cc3a2872114ba0cb40bf8954a51b106c8628c56a5170eb41d885e30bce0a1c04e8c62a50f0d4c88fc5e9223d40fe81f8c568f671ecc3ed528589260f3293fc09104fd49f626184c918ba49ce2d4804d07bd49a62cd915ea07f16440fb81e9207d498e2649134a4c316dc1f652458ce6041c23c52298b3612d48af51c58926126c8a9c3cd18ad448e1a98c4aa17300dc1e8503f87a62c54020818a962b16448af4b13875e0ec4570c05b047d2b6e22f90b895230e9437f8888951f1ff440b467f8d0619fa541c6ff0e4d29c62a7846494d3166c8d64a658bea183a528c7590ed2196a51ac221077926c63bd912293230314469c0c70031231e0cb8195108b01c4037801886bb063c37f835c8f971b3c19145e18d7e053418441d7870227ba0dac225075603240eb81b520e60a643ad83c321aa0e5c934441d8ef605243e5430582961aec26241b5860a06d411283f3150649ac20e80fc860b0c1420ec2250192075c04892870756231a182c22507e62a0c0da8305146d0f16791825f1bed0c1611283f3150603240eb8091250e0c141a390d5077a1d641c582850ade15ac2fa85e121be454c4224305844a03240eb8091250e0c141e2833b083a234c882441d836a08941f98a3903ae089404880c9250e0c1420e8779078a0cec0da823514c9234e1cb838b24f90f160da822507e62a0c06481d701224a1c1d590d5078a0ef43ac838b14720a142b7856b0bc2437c8a98a50883b06d493583ab083a0f1451d441d860a06d411283f30192075c0489287046a49ac19d841d050a0e2c88283c316261dd42e78a70883b))) (q (q (ReplayFast.packedGroup 6 0x315c05f84b30a9e29344ca8786949b07dc3b68c6b09ae125427686ef18f11e1e05d8bd10966043c8a1878709fe318a523c0bb17a243e462b8a53181600bc2c5822f09661f7444e87670eda19945238c790d0e043c3c38c6309fe149c2948717026e1a5436984f6948f07dc3b686790dde135c27640bf81762f4405f84ab039a31bc5298c0b21f2315c017858b045e1f7444e854f24c61324332867909da13bc63c86d3026e1a5438b8530817f0734637876703e2291c897842b18c6144405f4a4781762f443b381fb03d207c4006801300ba291c288842b14e203cc0e780b2948f02fc631842b080102fe05d8bd10966153c830852918ae073c05f41cd81762f445298c0b0afe0734635906118ae00bc11787df1056291c24a8c7905d62a8a523ca53181600bc2bf83c8948747c411741cd94a6302c2bf80bb17a207348628c57005e08bc3ec87a3251a12ac087854f0f0e318c27f9143091615cc26184c907fe317420f83d98b520f623c3c0bb17a2294c207841118e62e2401c81cf028a14c40c087430e7e0bda0e6c0bb17a212ac5298c0b0afe1dc40fd856d226a450c27f8c6320c2315c017822f0fb21e8c931927d088a2cfc53880ed017f10445c440bb839a124c05d8c790936126462b8c6b14ba1f643d1911718de02fc2b683cf245a004459f927d09190e8627f90d2817f073405d91c518f102ee1d081cd092629345298c0b005602ec52e87d90fbe1fcc3df812114861e1c17282d30de23154626837d057e199405f86b2948729341d08a53181600ac52e87df0f7e04840d486af0b36165462b8c73039a124c20a8aaa915301741f6478798a2073408e8a5318161e1c62b849718d64a3417a87412536295a3c3d285039919b62cd83cc87430e841d783ab02c61bc41a7461d8c8218221d0cc51066602ea15dc54f09dd07365268a53181600ac05d83af14ba1f643ef87dd0fe61efc44e8129024e07344548c79154a0aec62a874105ca4a9c6288329066e29b43558a4685772a945268a5d0fb21fcc3ee889d14a6302c01587df0f7e04a409381cd115231e453e8c7318961f6c44a80bb163e0eb41d083b106fa0e0c3048787149e31441698c4d057619cc338866d029231ac18484a90ffe290c30e888a949f293452e87d90fe61f7444e8a53181600ac3ef87bf0252049c0e688a918f202ec1d683af065212c45274aa5949a29743ec87f30fba22745298c0b00561f7c3df8129024e07344548c7914fa31cc0d480bb075a0ebc5528c5506fa06cc15f8b89189a29a4169867b18ae3144165841502d2004400b8c67216a2cfa552c0bb05ca0b646288c4d06520af2454c0bb040e22a434d869907061df419b8c55076e314440d82cd0ffe313431882bc94fb165439f8a4794fa2cfc0e68a53181600ac52e87df105612c48af8a4694fb294c605802b149a29743ef87bf024e04a43ec87f3017605a462882e505a612c43788c55189a1acc1be8665057d073652981cd181529765298c0b00560734117494b83a60e7a05dc94b017629748f98c5694bb29f463c80bb14ba126c81f4a7d94fa31544a581d3075a0eac3a0839e8177294c60580bb18de15fc52e802b045e1f7c4158493095e291e1e48c5692972a9462b84af12962a948eb8c5692970eac53e8c5520b6291c52e8a4d14a6302c01580bb18de15fc11787df0f7e04a42498c73154a315c5c4894b18f2427463584190826319c631854f09fe149a82dcc73154a315c5c48a53181602ec637857f14ba00ac11787dd113a06a44a58c79115212bc891905b0d29448e5c481a914ba2a9462b894b18f212bc8918c4b14a6302c05d8c6f0afe00ac11787db112a1a442e78608a24702ec6378a53181615fc52e802b045e1f7444e88a90d36416e38b8419155714c42a78c669297166c25d915f12952a965c48a7d18aa294c60580bb18de15fc52e802b045e1f7c3df8a4d075a0eac20d8c730822318c3a185f3073e185c0d485950252126c63c4a7d8756297408e81e903e20dec53e81d5171206cc4bd4a7d94fa416c6264a7d94fa31e405d8c6f14a6302c1698aa384ca314253ec37b14a6302c05d8c6f0afe2974015822f0fba22743ef87bf023a0eb41d5868911520bf49468c6b213a126434d838113c1297605d8bd114ba0b8c17582d118aa3134891929894eb12bc1ea4a5d98a2294c60580bb14af0994637494b817631bc5298c0b04ce2cfa05dca53181602ec0e6c58918f2162c62b857709760f3205dca531816073401583ab045e1f7c3ee8813129631e42c7928f0176454c05f838918aa291e1ce897a817f124c0d4874118aa06cc5c4873f207631cc62b840f092e10546318c6b18ce13fc2a7852881771efc5268a53181600ac58f83ad07420ebc1d883ab024e04a410180bf154a29d45228a570d52063c0a48aa3017618c205fc7bf14a6302c0158a4d0252049c1018b1f075a0e841d783b107561ab43588aab14fa29745238631031e052405dc80103c202fc05d87aca51f1c5c8a9928ea54f0b646268673094631aa8a9c1cd1296454c63c529b8926163c24b8c6b0dde4a4e33c86b2a2a7124c2c786ef0d6619e4635849722a54a3e4a58c79096240fe1d589f8915319a44548c4c949b04140818c6b251a31324a5ca5318160734015822f0fba22743ef87bf0fb21fcc4a58a4d189a040c33482bd222e) (ReplayFast.packedGroup 6 0x41494f90fd18fe228c2f48857110a11e42d185b10986331420a840f07ce333c2158cca96fb2f1416a8b8d05ba0b6c68c928d16fa2e84671929f216a320a5becb9916fa2f8494f90b517ad2e663af86030ece1d145d98c81020a199c24d81e903e22e640ea90fd1146215c23d84f9082a14b42a78bae99030eac94f8c8f19021c841da8a04991f0414333849b005a02ec1d883ab0516323c94889b8991f0ebc1d889b497672ecc677929f216a323a5e2c2cf05aa0b745e28cfd19ba4a7c85a8c96977f05a48a84b8d971a2efc1678cd905aa33e494f90b519252e368d48b8d059e2e525c6c2d517324a7485a8b8c9a3340fc05d83b10756347c2c38581183a346416a82cf253a338c65f905b1905347e81f8d1f0b06445c05d83b1075631146be82d5059e4a7467e8cdd20b6325a88bc57d0b0615dc33d82dd1876445c61f4d1f983a0b7468f527d802e004405751f1806201d48e2c013015d073601881cca30f004400b80aca2a7074c0585123802e02ca88bc73f0dde12c43594aa38b1a2a8a87ec4992143199c85050b581760ec41d5905b85160ed44dc503f849202ea628c3ad0762314236cc6d90d3135c624d83c89ac3016c62b4d538cf212320fbc65f0bad02ee05d83af076244b40fb4d2f8dde175a644c103020a30449468c3498cf1b4c34c4bfb8be62da62c686530c252a8e32985d683ef02ec55181f6968b20dc3ea4b3f8bda43f488c4b1f81421e82555c73f0c292a8e1d783b1154615a41204aa3875e0ec411f8a53801a08ca0fbcaa303ee294c2bf857d1839294e688858b187507de55180bb14a607dc589825f16d122461da89f483ef02ec5518a5303ee2244132826716262d22448c0bb1546224458982670de22dda448cb1311222aaa0fbc0bb1546294c0fb8b1f112300bc1d683af0762099c11f824116262fec59f80130ade2d1c1438669168a08bc3ec87a3110a17b444841f781762a8c52981f7075e0ec4633826704822c4c2b4856f16ee1ac430b4b1f95462c7c05d4c6781762a8c52981f7075e0ec4133824116262ddc2b4857118cd31e62ca86b30ae6183a639c56918df15bc3094c63875a0ebc62ec10d0595315e019817f00e92ee60a591f516df423c0b54a5383ee307461d8a5318ae2dbc3d1882318de2ee2611c331066e29525dccbcb16262ee459c826f030230525b7c1f7183a294c62b83af07622dbc622859518b92dbe5b78bcb03ee3074529849b075e0ec41208bb90ae2058c6314b6f83ee30745298c3b18ae2dbc5278c23187616a45898b39009a0f7c261818109e5317639f8c5d0d6531be01683c9092e126c61a8c450cf231ae2ca8c678e7e1aca631c3ad075e454407f81030596304262bc49317f62ee46088163027a461c5e54bb9875e0eac45d834f1829294e5278c2318760ebc1d886d31772315c5898b39047e09045fd8023001a004c00a856f0ae2304452984930d5a0f2462288290cd2227434c4a53875a0ec41438c0f009a16a463188230f460f741ef841f0986100c2468c29186a17b45294c63917e318c3788c4498c7125424d8c351796123c0a284ff039e30a42088b8298af30ec3af83af0eda0ec460a86fb0b2a1aa41378b3900b6091c62ac56f0c2d2ee661d834b16df3054589826f16712d6e27f848896ab126c8c341f783ee344460e8b1f96262aae1338b4e83ef2c7c5278c550cd207dc5b78c2304ce293c697840f16aa2d6c2f48aab19112dbe0fb8bb9187e099c5b74bb983ee16a433483ad075e0ec462b8b131672013411f8241002615bc1438c0f0bd2103c3ea8c29106e2ee42014c578cd20eb41d783b104ce08fc1208b1316aa004c2b785e9050e2d120fbc2b903ed315662a8bfb1959315662a8bfb875a0ebc1d88c63047d2c7e1d683af07622c7c5fd8c5518ae318e00a82cb18bb15c41204c57875e0ec411f4c55875e0ec4608823f00b6099c5a34bfb9a2230ec6bb8cad005e4a3416f8d6117f6125c5214c4d90560f2258fc2b9163e34440fbc1f7189a2da2628c091050d313612f8c3a989715bc2d18e871773107c1ee41f79ae20ebc1d881f703e2016c123856f082a106c2078d5317723504018809301da434c00c80ad09fe073c08d4c0b81da2d8e2a7846c963f2c7c5b18b13169d2d8e5b18b6f96262dba5e8c35313c52d8e2078b5b15562d8c2f48b1316892d8e2078b5b16aa19cc5b14b5b96262d6a5b1c3af076208fc1208b13002615bc5b18b8989fe10125aac40f167e221c4188891949e0ebc1d8823f04822c4c02380130ade2d545ad8403083e224259fca4f075e0ec42d185a9048e016c5aa4b1f949e0eb41d783b104ce08fc1208c1d1846311461f8047002615bc2b885a3050e303c2f4840f1852100c20f88911062221c3398c35075e0ec420d8b83095213fc049848f080a00542b7824695570eb41d88aa58bfe02741434aa3817624041d883af0ad2091c0068a7d895e0f3a536c01107a529762b7840294af20c43d24a538ce62212480c4af079911364808ab3089a241a527c3af076229362e18067048d291e2f990d2839b01d405fc013015902ee0e68c57017e319c05d8bd1082e10245c48c63132b00e43c3c1cf2391073605d906117a102fe05d8bd114a6302c0e68c6f21f2315c2c5802f045e1f7c41583c9039a31bc05d8bd1017e153c4ca8a4701762f440e68c6f21f2)) (q (ReplayFast.packedGroup 6 0x42cc6b290e7212e44ec82d8caf17fe19946bd91818a7a14fc91992bb0a4e14a468a87170352161c34d918110e942ce95c8bbd1aea14f429f90b31af6199c91985270a52345438b81a9039e161c24a8bff005a445c09550b39aea14f429f90b2a5831cfc29e853f097e149a95cd2b91ae943162cb90c4a57f1f8411752bd8a7a07ac0f9853f0a5238140ea52bb8a8214fc249849b093234546b283d50022122a95cd0f51a8a104468a92b78b2e240295ac5410a7e150c20083ff002e15cc24852b38a7a14fc29352b18a7e150c04e85ff080d4abe3a0852aa55b40fc6ba52ab8e8214b2954c7170a594a9e84b8d6498cf319c27a529b873a1d1294cc53d0a7e149c2948d750eca1d749478d15252235142098bbd03a629a43a252918a7e150c20083ff001e15ac1e9528fa16a103c6a240c1817a03043d0528d91621b7a942c5410a7e439a8eac53d0a8213d288fc127222f460434d51158cb607f40f58597217246b407950f58a7e150c1ff8401216a15ac00783d11a2942d629f854321ba40fc5de841b1ae942ce39f8526a12f150429f90b2973b2e745de505b8cf244ea5d4c1d50a512e7682d8b9d0afa09ac5cb9097175142ce087848aa12f0b9c17482cf17022f245c9802d09362f8633481030792208c41688290fe61f045f0505b84d62e5c1708ba984c22e1a5c5cba922fa2e2a81fc53f0a863a5e2f983fe9c0b14f429f87430a4d37b602e83e89b571c4c0d2837692870e0c1c089428ce319c437f82be9b3b08841a690d49afb019c8ea4d1f8a6a1a442a591570db534661c9913299f31e348594cefa1ea0afa671c5db0bba189c8774cdd8df2177266cc2bf20ae447a669c4af11f533166628128999f425c8d74cc588f6215c3dc4cbb90be1fe25bac7430cd523ee00283cc8cdf06cc84e466b8bea185a31ec5f507260a12239c5f50c250f2e3668574849f06cc84b822e835f17cc20141ab8ade090a029c5ff0809001601e80370086010400d800f001a15a42bb856b0b36165c1e58591141232ec24c8105198a333c70c88fb16f22dec6cd8b7516ee46bc3ec87df0fb61e8c3df87b5112a093c2b285630cd611cc33784191c1e153c2098e0b080a100c282842b085a107c70283e1000a014c0288cd3035206bc0d5853103c21c5c31e4cd3824202940b180d9197e11b2127d1af0fb2215c0828cd31c1e102c7058405080613e423e84c307da496412782431b99334e8d787df0f7e1f6442b8b7716f604142a784131c1610142018505085a13e423e84c309da13bc0b18121035214c43c587730dd609946f64ccf997612641368cc49997153c231463d8c1218f431c888c998b3cec12f8e16997732ec74b825f1b5532fe27b8c890f261dca65dc26d04c236720c3c18702ee07fa64bc527033614c2649c5270a62323e0cd8510991313dc36284ee8b93172434a4c838e2e1a6a640c5a9009a0f7263fd0fd0366229c3df909c98c70c2c1224c518e121d12622c16309dd30fe43087e1110130ee88a91ae986b1abc3a24c2f813602741bb4c298da249d260cc56b0ad210ac1f580130805304601380211b21303e27f914297c322745eec2bf10ea2f2e1c0869a978b0edc3ea86da9113222445686de9767124c521c58b005e290a5d7c7af102d2e660838b989743162c017822e973319cc23d4b8d851622aa300d03f0c01002600482be970717cc30b47d5903e22da300c2d7170618043ea4b7d913a225a3eac7d518211f5e15f87fb0fad2a8e3f9880e8fab306405d83ad075e0ec494f8c0f06a6272c11b89b68c030b5c60e894b182a304430083ad07560b8c1728bcb188a040c01686691546229c3df812903521f541cf4aa38b0e00b41d683ab0d361c5c1cf81a92331291641483c88fab31143348587005a1c5c8c5869a809f0214027800a8c030b8c1728bcb0936311216bd28d207e2df460e8b83186a0b5c62282df05a60b645e5849718324a7c6078c1501760ec41d5828b076a12c452242d7a07e2df45c182d7253e303a16bd03f251a2df461a86671a322e0c60e849505ae318c5e583ad075e0b2c00880ff002e00b430087d5187e291c27c847b10c21f045c647d5a07e4a345be8c350cce34645c18c1d092a0b5c6318bcb075a0ebc165801101fe005c5cc869b0e2e0eac87e87d48c0330d424a866717321a64369869b04e602ec3b3877103e230a428885ed175e159c5d085a30b5618042048c3b154630ba5d7cc290e2e00b43de8129035214b42a78409185d2e8605d85670b4616ac20785751876163461f4b99805a125445387bf171b04a4349c1a901650b5e9468c35092a199c2b98c51181e0b5c61f8b8d17321a6c451885708f613e48698c29011617b43494b998ae615b438b8616972b1e843dc4b8d99122f2c1688c151297094405d46938fce3144607894b01750b5e2b98c51181e4a3461a84950cce02ec2f48693001232245e582d718321c8434d88a30fce252e14582768d2715cc6288c0f0bd215b42b8928d186a1254333894b17960b5c60c8721171a1a4a4a5c573251a30d424a8667172a229c34d871712952e563338b9492970eb41d587210fab252c60c46938176226445387d50c121a4c2d586370da6175c61d4b95892e2e3642f847b09f2103c8698c2896fb2e3416d8d19251a02ec16a82cf178a2df465f8bdd19a62e5465d849b0cce) (q (ReplayFast.packedGroup 6 0x13c22aec4c71aea12bc26392a11ae9131e2d485ab18a6131c249849b092e355c82d8c6c898f314c2d485ab17160c942d3855d0ac615042a18bbf1aae1bc4434917d25722d0c26382d3189d21a6629802d0aba2e2c2d485ab177e355c37883c910461fcc19285a70ac6168c6308d2b227a2d0c26382d31941131e01683c91046215c3f9853d0a82040c8a882bd02c6059418484f11002128c4348c6d098e11e2695c3010616328408182bc9a2b00d46b24bbf98a600b45df4cc9805a0f2441187f302060af43189150977f15742b18bbe98a716a42d58b8b0aba158c2e387b51c0a303484b9115005e31b46ab8495177f17348c64b8b8b5616a4629853d0a824a9c9428b8b1686332408e801f228a31b40828bbe98db15042a18c6d22fa34aa664ccc9254e171c16f8e049993171c9348e05199204f468a52698eba1dac2e386fb171642ce29e8541023a451427a4b8b8eba14f42a0876b0b8e2e2c9548b8b0d5b14f42a084f50d5a13ba5c5d2a7250a16a495c8d2b258242cc9618b8b020a16ac629855d0b8e058c09387bd0f7e20a445392c51aae49a41e48d74a4d312d493452c58aba158c36c52698eba1dac93492c4a58716a42d58493092e12646ba92691aad2e2e5c5802b18194b060bf8cc8971716ac2d485c70f6a00940168b8b1aea4ad62cf91ac977f13bc0b485a90b5615742b18493177e049c6ba87bf096a229c36c8d56a54f4a9c95a875d0a7a15043b585c709ea13bc25886faa56b07e43b5831f0b5216ac2d19145257244f463052a78b5616a462985c7023a356c1328c0c96b315042a183e6968715042a18b5922fa2d0a664c53d0a82332425c84ee9993171c3ae853d0a821dac9544c538a82150c664917d18a52e2e2a0854317154a3e2b9856d0c2d30362a08543181944fe0488282a22b1bc40c084b9227d2e765ce8ba49c0b13ec3da8261179d300e2048bee8f6b356c3da91152352300c5348be50a7e150c70251159ab61ed488a91a9180544566ad8603222a4a3c5f25115a22a1ed2947cd5b0a861ed429f8e05a1ba103c5f74bdb97f2439c5ed4d5b8f6a35160e7853d0a7e12cc2944cb58e8a14b2657c65b08c51ed62608b8105ce2e5c13584fa8c3b041c33987d68983130481f84c10c3a1ed465a84af195d32d69488caf88362f9263bc4a920b51ed627d861d0982356c84b8579256214f429f85430836321c6ba8d0f010217a425987b508321ec44498d0b195e149c2948b530e2e06a400e86091a8a029230ec4c109f6300c30e857d1ab6347230ec4fb0982300c30e8c43256a35a463b853f0a860ffc2f18d5b1a3a00a465a8823079212549614d5b896e4a4263bc5410a8616ac2d48c76996b22143398667196a0b7c6c047b58bd222143398667193e0b7c691461d898240fc260876f0eba14f42a1865b0c3a300c20c846317e518763b7875d0cb613ec2598bbd0fb622543ef87b5004e15fc29e853f0a861004294852707fe01fc0d487170bc6029406c80df08d218746ad44c19c0a4b04259928f1a924b543b2875d25661d1426092a6a5ab14f429f92aca51f12cc209928f1a294b0625992c11a294b4e2598caea59b1d0c29652c7820e0afa961c2f31b014abe0d48528a55b074429445cb8b962212947d28f097e130420d8d06a54f104468e4d338ce60c0c15e4c779a6645f463b528f83a214f429f84bf255d309e2fa8284981b16ac2d48c0d22fa309a87ac18121e9460629e8541031213d285ac4af25792db629e853f09762db42604e0597de027c0f581f3216a07548c084af1c0a104c60150b5a16a46062088be4a16b14f429f84af0a5142ce2a085430b5616a45ea917d17d5429e25b8d149af71f0c0b64d758a82150c2d585a918b645f4681417d806605f46b2c05b00f1355e2a0854318fa45f469b4d4581b218dc2344d158eba1dac96392ac995f14f42a0817f09dd2ffe93492c325592ef62bf90a689f713ec96690b30a7a15040b186ad09e92ea629f854321b91306534853d03d607cc29f84c117512db63a0852689f714f42a0853f1af613ec68a90b50b0e4a3c6a28d7508222ef45b692a70a52149c0d481cf0e2e2ffc0168c671aca439c89d8caf0cca4602633c667222e42725b6c4fb1a2a35ec2c390b302c614f42a08493093e35943338c6709f634546ab8b6d1af6008c24985872315355e27d8d15216a35142048d570a8614f42088bbd259303b42325115895e4b2227dc4fb222a355a27dc3d5177a103420c84fa87ab00f425783d5259144563b7875d0a7a150c232911508c54b4642e87a8a59f14f42a084af09dd4b368598163255b14f42a084eea5531bec27a5201841e1e048d89157a2ae1b7a439c69b101b06a4954467180a21e8227dd2ad1a89013e33487c10b0e21d4081869b0d32080c0c88671057e0af427d8381029221bc43987ff101a1f4c318804f24014b2e43387d0a53319a434d50f5896644fa859d0f51a8a42cc94c840f1a29425e2529096a54f126c24a92a717fd4a668598603095e4a62964c7650eba14f429f85270a52074c3a252c783024b1637d915ca5874514378915ca57315042a18deca1674ae425890b2a577198430752b9a16612cc95c47ab8f5620a295cd0b3093e35ec5ff92b91a2a161c8598493232e359262ac56918a94ae625790b2a467165c8d650b3a5722ef46ba85410a7e) (ReplayFast.packedGroup 6 0x95413684151c9228fc9648721252e3d62724c56b0ad2105420c840b1bde3d247318f411fc9390e05586471d8e09543b1875b0b3a1d142cf856b25924a5c7ab84091ea102ae3b1875b0b3a1d142cf8e490c82390c51f92c904aa1c8494b8f591eca106c0558e4a9c8739243b1875b0b3a1d14320859f0ad628fc12a826d1eba3d247a7840f08363d347b18e429ebb0b9c77f9297258a27bc1d286ff0b3a167c2bb85691eba3f9c7f78f711f1e37bc3348f0b23b63fcc7f182891cc616a48a34f5d8b3a15ac2bb861b081e106c7ae8f6b0e3a44ec7108b9b0daa393a89dcff31ec637c27f9c7630ede1d6c9714f6b9cd63fe47b1c42d1d0d3d762b585691be6399c7f98f41a3b618cc7434e498ec61d6c2ce87450b3e15ac76382551e824b2494b8f631eae02ac72484111ea30b3c89d8f5c9e831674763825505ce167c2e78f511ed63a741678f411eae00b424d866921313d463b1875b0b3a1d14158929725b627d2763c59f1fda15a42ce900505ce3b1c016857709360f2441187f31ea11b56334849b005a426436a88c919914ba602e83ea98c71bfc46446a784aa09b477c92e918c61a9c3a252eb8cd2040c15f52978ad60b3c96f4f5185ce3b1c3b1876f0eb6095413692971ea14b863ad92c905a64b7a785c43121553bfe2b5856925c1318e2b585691b7a016c8ed8c6305264b7c7858eff06a627bc2e789f0a5d315ac2b4875b1b7a016c8ed8c6305264b7c7858eff25924b6c1a982b113c14b9e10c80f2a52f37dc02d914118c60c047ca8dcb820641ba055c5c70ec6167401d82cf06e60dd40488199015603b412a826d1b964a5c6e652e5855e2802971d14101da0cf403952c9947e27bc964837f230a280289dc763185e0dcc1ba8283034a18cc89d52e18526090c0098282a5bf1d8c1b983750526026414152dd8616450296dc3c3230a4b24159822525b3237c473838111f14b5e0f18374a5ab0a9c50852c99312075c51f52c58ada15a41858c63002a0b2a633c49918cd333e0138cce9877009c61d525b8ec6496a36cc57b0db1093e013824e9a3f1ddc68f4c7f8b0231fa961c209037149263bd9248a2832c4c8a04cf98afa466a337c3ad19f1187e012866e89fb030c30f4193832613f22a5c5350a954b063c0807ca5571e6c86a4d2b8da234aa1eaca6907a930460178c1086bb0e041ae5263894a498a902c209240920863c48820a55300d48724d5b823a356a56dc0cb15b544ae3c8912a9f033e041458f60a54f078c0f780f8a4eb00f48e44bff89322ffa934c98f04ba09ac6dd4277810217a413b523d8c5a09fa914c58f0dde456a904c5b30b6a1dca183c6bd060d212e048808d20e510a62a6884b0851465600b801101de0724056518d8ed21d8c3439158a2fb01941f4513b8bee101a88ac5bb07d542fe03081fea14f09a44c7505b8432031c0ff5001a27209140a891949b3b150c06581fe9aeb08340b54d578b86409a695c4a324e92c2629a8539161132f62ff809d0a3a1012655c62b0ae9328633d86b29937026c283840498db02441424c61843e2304422853f2479316e3cb8d9c98a7089c23080f89837086c1e04c0d840e48225ffc02b18cd2e5e082810319552e4e1bd81d48abb14f42a192c885df15745c98c6105e614f42a09229096a0ba4177914509e21aa46294b938aba2e4c5cb811d17fe09846104b978b8e13047029115181a2e5a5ffc4b517fd2e4e132826f184248a459e455d8b8e15f462d8c6d197a355c1328b9318362e1c2608025036615740829198972715f42e387b50aba00b408283c9104620b43f987c11a560b7464d8ca11725355e1778cbd04ca31b462d857d0b8e2e1c26080250aba04141e4882d0f8204a429e853f03524aaa695c1050ce6454419682bc997b32f41728c6d0b8e32f488a8e05020a157462d802d0afa0f2441687c104c20ba45c38ca1183532f66368c5b0afa171c5cb84c1004a157408283c9105a1f041308c1705de32f4650c1b3025131b662d857d18ee171c5db84c1004a15741e4882d0fc231b466a8bbd05d230e2636c5c7098200942be855d079220b43e0826518720bbc16e8cf3195606cc85f4c5b84d6316c63b8cd50de209b48c08b6698b7171c62d91151c0a04142e391151c0a00b42be855d079220b43e086f10a7a15040938163096213c262dc26b181b098460b89538b3a437a2d3c53d0a821bc40c484f08abb09844a985c718da1574249811d0a7a150429f8c0d18b6126c80085a718f9316e249853d0a8214fc62d8d0f0b4f122c89d80150ae2169a606c493023a07e42a0876b0a7e328462d8c0d1a1d3286249811d03f215043b5853f0936400463e8c0da1ce44ec606831f0ae244f22aecc6d0926416c61c859d05d2157466a826f16cd31b64a98497093230846918c6194da0ba45a9826f198529b62ce855c92a7254c2cf84930ada44ec9168c6092a7124c8af84930a8214fc4a98a6d18c331845b3849916da2dea630c11d0926099c61c849917fe3122536ca6d0915314e29e81eb03e614fc53481d50a55254e2498952989f07543a2852a981b1d7429e85410ed6451437d84f097170d2c2774b598da62d0e0b184f48b57166c81d455d806a08ca263c5a90b56168c5c584c71aea2d6463088690aba2d0a5dfd115214d21a60c480371ac915762ae82671819169e122833d067e))))) (q (q (q (ReplayFast.packedGroup 6 0x26d2501c4b309ed190e50188ea86b30acc475423194260cdc4fa40ab8c622a3c1db405180a202ac17282cd06b20e2c1a4833b068e08c415382b3123e06d446b42318bbe15ac2bb87630ede1d6c2d08643228208c432286411e6a3cec7848ef71e164a0c3348f2f002601ec15385b1050a03b477e91471c7908c6118907a8c87168475f86410c8636ec1298a1300fa273a75fd07b04da36f2606c2270ad615a48788f1886b3014470a83591e723b1c3198c0c9d7b0d9404c862c981b19146658f34909b0d941424649856227d21acc3590b9e284a2e6c54f141d0d6632087630ede1d6c19f826d1b7a4504118c2551df10146055859d0b2608c41ac8050884b1e047a6435986f61d6c3b482e107160e641cb86fb223a43546da89ef147e262451e8a37040223d43bb8073a3d246c2028c2310b9a01cc055805114010a5e1db928d103502f61068f0e80a3164c2ce859f06f61d6c3b482e105da0b5437d82a3147a27143c183590c663f7c7e88ebd1f12287c24d8a2900a20edc410820d146e139c4984051881e186c40e8415109a1f340818669093600b4213842500a202f406087ad0f721fe4094841b181a0afa118c07301560a5c118875b1b6a0e643244e5f8566235a118c29700e61734055889f0b2616743b4875b0df6190c322859f04620bb416a8f1f1d7e397c19c8f5d23ca0cbc77f4e5f9fa2106c72f4ebf9d8e1da43ad86fb1e3e15dc3b1876f1e8e3d7410f91e51dfe3afc07691411fb63d841818fb09d7f1dc43b1876f0eb6062c8a490011d7d3d7615889249e8f0ce47ed8f4701da37a27a3cfdf1fa23af47c480230936040c7a38c4da0de31343fc4f4784a601f277fc2b113993afe0fa814f1123024414c46d5a33e15322f5c2b311ed1736448807283af08547874073815601cc0eb4359866a0ce450090c91261075e2c982e10b3a40dc82e85771fba0bb416a8ee71f7a00b424d911080e702ac0eb82970eb601cc6da8a010b2616743b486fb147a1e0c1d1859f0aee186c12a826b1e8e173417682d519b63f4c7f08eff1d7e3e2c7b786690daa040c2f583590fad01ce7ae87630ede1d6c3b48f4705aa45048f280729ebb09ac1368dea9e4b3d74790c1f501e53c6e8068f1981f63c4e06586349e2345d486888209e1f1e248e6882083af164c2ce875b0ed20a5c37d81d71b6a3c92763c9f5055626ea6dac22521a9075e2c9859d0ed21d6c37d81d694070ab44dd429785c202aa0ebc2b30b9e23da055c75b01560a5c0eb83bf0ec63b1c5018a011b6a0ed478b858f0e8a4a5478d4db59e42163c787875b077e280413483331b6a24c471ac17f05fd280e3ad81d7077e15ac3b18a031e32163c2c887450c0e281415583b513923c44319841b081e38d47438f129e9b455c2a64f1994061d6c0eb83bf0ec63c5c1da8607186a2812501c75b0ec63c842c7874514053b1e3ad83bf0ec61da42ce85930e8a1bec7638a01147e28f478c83b50e423f7a78cc593066a3f22763c75b1407181c50141d78ec61d6c78c858f0b3a3c847b58f4d14020f0c8c281e313123e0c76381d69e9b16742c78f211e9a3e0e3578a3e9e9b1d8c3ad871707064b247a689889ed73c647b5859b0b3a163c794841b1c793dae78c858f0b3a191479a859b1e5215ac7b1840f1e613da615988de9ebb15ac2b4877110d203cc6ce80c90c693d4625884f69e9f03744754f238d7a1b7a78cc7630eb61d146b74e1780ba44ba6b7ca110c0e2852501c44b056243ec502489f85660ac4474475583320dd236bcf6904a6385a324c60708970acc47c429781563c8c7a7844b0c923c641da875b077e1d8c3a2876f0ed2280450282ff05ee09a415382511b7a26e477c914105820c4c4f0838112f607140de82968c93164c3ad83bf0ec61d147ee83b50ed21d6c37d90371ade35cc30d8a01140a280c38f871b0dae1a4419c82a70eaa27e449289b9113e139c319864913fe113c4fb4f4f8b1e167479c4f4181920a62225c0ab1e46112c70a8f3890fb21f444f86489c2b1be42ef444b8ec61d6c3a2844b147e4b24167837503c606641e1898907062802225c59320ba1d8c3ad82b1054e0acc7a08f6704a63854167844b07864b5c96d444b937223a431980c913ee0a642258e8d21021044815444b81da112c8184f418b261d6c77f92971f064b1496d89e106a63ef2791d0030b263c8a055c89101553c7615489c49123190450840ab8eb602ac1df8f1d1e46224478c4f1d8b8e1da43ad859d0df61d8c3a283bf1e3a3d047a78f4784aa09ac7a34f4f8ec63bfc1bb81a1033a09ac1368deb006a48927a0d2c91e4b173c78fc2b114053c761358fca9ccb39942078e629ddf032410c80fa9c7738ec79284131c7138ee20d840f1c7538de2088e689b7f02440574b95972a04a2617c01300e921a60f181ef01e51a9e810902f08223a42055c0ab0d4e190412a826d0ad615a44348dbf0b3630bc20a840b08323bc46db8f251e8238e2617c59b0ad61abc3ad92e125923bc477a840f185e3bca6dfc7630ede1d6c3a28a3f25921c8477d8dbf25ba4b7a434c56b0ad23bbc6da91db0c6621a42cd8f1d0836103c71b8e871e3d21a62e388690b411a9e0558f230ec61d6c3534f4d83323b1e16983749c9303b401880ae985f1d8c2168c2f0805390e10c81d481571d8c3ad859f0b3a1d1405586471c86) (ReplayFast.packedGroup 6 0x257c39488c311623bec370495f80a21d6c1d9842925ae18a46da87770c4e186c3488a091193144c26c83251376281c4af8a0d141614ec11b86fd11913d869798f609df7098477d4f81846e1bfc46449bd9fbe26f47c091cd8546270a4dec2a313793f7e151891e9f0308543b192e310f61ffc15192f0885327d421492d700a218a43ad8db51f0219742e38927064a1ddc7ef820f236221ec4588f2312bd468679b82491ec93f7e4e1833b1fbd3e063ad92d71b6a111c4938f81141d3f7e96d89d89f030c943bb820f0a8e21ec8b3895f8676273a214c77700a2189c314861b0b2a16342cc864d12be24944ff89f713720ce410780c30892151c2148fdf239a21ec43b83d700d61a448b3884724da27e44e684fd029627f44fd847f88fe30a24afc95f124d3d8679a82491ec1257e2b480510c524b5c32682251f063e04313858d0b3248843ad8db50ad6186c4af4f83a3b646827c0c0510c9a16642c686290ad201ac07d80c704863bda4dec9bd0892270a4afc3250eee4a5c1c5833b0502257c7c08a1d137a27444f28535041e0ea435e86ff22ce222a7c0c7770a7611244e1898713da27641d480c304063e0a4afc95f1f024bce13082551de93bde136825304be3bda924c20f1a3e1a443a59248a5e326e419b80bd06f60dfc1c189b712ea06641ba82b905823fcc4da52ef93920aa450252ed93fe0aa44e14b6f96de1b6a972c62708c94b8e3c0854c8c33028c4be40e38c32038a970d2e111d20a8c47152e1855e0a944dc52df858220ea96ec15f06454b5e02892d711d54b6e11b807ca5af18a415289baa2af17548ab4fdf8b1a16643268fdea59309846c251578d56455a961d167031e1f4294bc39724253bee12a8efaa52b3ba41308e98a50723cc937c2a51385493646b82a5123d48e647b82a5138d489646f82a512e9473681982611e6d471e47c82a5139101463ad8f692386014289dc34721a9014689d80511261470e1a390c8a30b05342624891912218b28b3c1490f8e22c40b6826d1e45455e3ad876906921bea881c3430df501467b49103220a42b40285103a206058c02885990b1a190c03d863308d6410c7ef513b86b2440e0288f6924d6185287dc2a7137523261d386bf11921782868c2191b39430651f898921530e0c788507b83121bea82ec5230c2940be1608d18a0033ca412f8dfe9fbf3f7c13682611b713fce0a483069fc30ae41834fdf9e6a097c70648038f02200a7eed1c31ae9200e10788029e3b1ffc18448b9917223d478e8a009d8f3b1c5084fd3924a247c15589309d7b3af40ff4fcb86d607fa7c5c6bd06621b7a792c18f247205aa789c11503fd3c3e35e8149212139867ec8e611cb2103c72d4f098556270a72fc5b107c130be0d2819d091d30363c0844b82da423c36d439b82be0c821a6c01500e90146028844b07360d347b4487d869236d21a6ca11049209841128f2500d63c4c223875b1b6a15a4153887d0c66117421689c323b61e141a685df1ece391c2098f5a869b0c941a1834d1e1e3c6243ec56b0ad221f23bcc207070622ca2d0c6f90b410e6e225856b0ad23da41cd877910fb06d431a47798ef21d6c6068db48ef31d6c11281d307850e6e3ad8f69089636d4028824904c20e6c51b834706920cec4988a3d2582276a1cdc75b1ed2112c11283c306f6027c153877907360e3c43e8975138626dc3c2820908a6063c8e3487d844a18cc61784631e111de61538f6900a20984225861b1cbe06d44ba89c913861de4303924d08a621f2617c75b044a0f0c6178db49ed319245084f2f8a9e3fea606cc0d006202cc0c4926e9cbf1d6c1128397078530d637e888a889f1d8c3ad8c348897014422586430c66227c3ad88f5143e113c1df911d21aa28dc10d845113120dec47a838b073227bc51f91e92409113e22588f50c8618cc50f80b90a760924130889f0c363e2c4c48205068e0d2419d8931147a276c79792c1220a28da225c6430c660a2444f875b056623b47c58f691cbe0efc88e90d511e60804227837b07160e64473844b031e1bfc902916710ee21e440290d9243643dc9614e5f856623b429d824904c2186c1a383490676397c2f588e50efe0e9c35e92c10c6223cc3ff910511160e2c1cc88e70dfe112a7e4c2e52239076e0ed81b69f17227c3ad8f89872e46127c1c18f0dfe3c7a321c64311ea0a944e2489f913e4b9447a4f6f87d6034414c4f6b9e9a019c31991149ebb0e2c1424f3389ee13d424f84d69e5709ac1288ef69bd33cac6f482551b853cae13682531e8936c613482511b613c4e2b5856922063c4c07c4eff812602ba71fcf2b1c7e10447994c2f806203241dc8eff185d3d3603382429b7736c412a8dba9123033444840ab8f0608340554f47841a0a5a75ec1ef1d7a0a627a0c06509a20fb2606c45d181901ce1c5807313dd3cee85486089e5f0e2c1cc8397067627bc51f898913b60e940c786ff0eee3c7e35e814921813c6e84281fe817f003405f405180a2284278cc2a7123d3c3e15389b513863c2e0a4919c9e1315ac2b48f1a985f1dc43b78f411e1201e40b981ff013230ba784c7710ede004c61790ec9dff1d8c3b7875b2282016c1a08078985f30bc7a045a18de2168277ec4af23e53afe04781bf016530be1b2862c80a31d6c02886491b6a0d62547c00f185d257e48f89c312be)) (q (ReplayFast.packedGroup 6 0x308c9268a00835b13dc0a580731f0206b450a90fb06b208640a0848525e6189c028848122b23c441bf89cb0e520524107930925c627a4262c8ed10f512160cc913e89031e0410788e3140106b67c084f7029643ec1ac80512182189c24089df140a26344e48a23074e052406181ac89031e0429a861b23d20e8c854897702921af48ac848105720b241838c6312f112068ac86a50c3612048c68983090a131461a8984a3d31e0410788e391c647a27c0c4f7029643ec1ac876325064c4497992d70ec64c4410780511f021d8c98883591e220dfc15189b69f031e0429a861b13c245648d882c510ee12047c052f3940228fc4f7837f1e214b0e18f831d02b6090a941c4f7029643ec1ac90c125064b5a0d6c72903594a0e028924d24bb42a44be524d8f02083c3b1876922b20b1435291b109021a1c43d89fb08de219c18250c1a182280291cc72901793f860cc839126393e0692e89fa9a3f27e41bf89e694634bcc4fc492d8c461d8c160892ba63a0dcc370c1a10505052e039926b029624cc49787810a6a014487d893122b20d6448f875b00e608941e18db5064a186c49a8fe112421af43709325059a12044918f8112591b86499892f0f0214d44958d1f260e082445692ff1229052e039814b0dc249ac52046e182963f844ee8149147214d402890fb147a45641ac89c70eb601cc11283c31b6a0c9430d877b0dc228ac99282cd090227c47c08a308dc31dec37092971315052e03990fb06b201440a58a371fc249ac4ec8627143a14ec8ac89c30eb608941e18db5064a186c51d877724724c94166848113da3e04517524983ea03ea91cc77713b21af430d8a27260e22b4548838b13d947d674c82491d3d052e3ad80731b6a43ec7f091f513aa052a91ac14901864b0a4eac6270e51052e87d80730eb636d411283c31fc247d43c0837b064a49ac16692350e8e1e040289159029612044ea52358f021d1c92451f58f02083c19289db22ce47a643d91b09fc31d6c9868072925307d407c407386b201cc97048ed8ffe3f8424041ad8f02083c29a92e303ae1b5443b81ad0f5d238e3ff89cd22b205248fa830713f60ae424048cd93f24c644e6445192f60aa44ba407386b248e41ac928321f601443ad8781249a43541df820104360dec039893111ae245431393251252248c22891e90a9901ce926875b077e0dec86a821b04021e0429a90fb06b201443b4807311ea238c46f862707524c941cc88ed11ce23e4061818f0dfe46c44668877029248d44724073a49a1d6c1df837b21aa086c0f282010f0243ec02880730c4e4c7c198932712ee274499284512652272a993c781264e01ca994d1e925c54c9e3b49326a63f43ec3c0875b077e4354100821b00e607940288769263e4c9e920915880e70dec0398988a49b1d6c7c48359249a489410783250f0214d41ac80510c86189c19d9325263e238c47288e711da4c841d48149031e030c3e8531f86b24c7a992c75b07164c74991c1e307854c868b388e4a63f1e0410791b110f60a948b389b4a63b1d8c1ba82c922b149361ac924ca63728a44ed931982921b8298bc15509d9497635d8a90a27f1d8c1c8925d227e0752924c9d913a649244ef50fb86b243ea308c5ef0c214c460cc839125370b041ba513f8bf244fa432c7630eb64c420edc1db02d5218e3b1875b25351276182849d10c6219245ec5390ec6186c23889fd117a27841609226917b2a4437f83810dfb22f439244718a7211c437e886d90da226a98ac5b30bad4c4e1558974a6231d14987c5ef0c254c3619d8db4995718bc655530b831e1f4a984c2150f120cac2a691f510f54c1e3bb86910db53fde1928337223a280271bcff71c6e3fb2982c7710ede41f683e8144a60747dc1db53018332346297fc75b0c360e348808923152224d28fac8b1098a1a248fa44818ec61da424086a50d0d4bf601c814494b7308c52d528d838202ca920c2c5063d467e0188078898b1afc0a687630ed2219c3ff84c4a2ab0b148f2414b8d76052c107854d233a21ec136928c8e8f083c971916710f51b86107811f233e45521acc629142219240da8358898b1314920846f05721a1a1acc62906b11b7637087470db90d661ac8a10a4d30e2c1df45eb8bd628f2853d0a724d14bce15189bea5db4bb447944298eb61da4355834b0df5014621492f300a14bee1bf86ff0d221c9297cc0d703fd10a621492f78eb6470a97ac095050510a6028842925e718a477d52d793920a8c5024429a5ae49ac21452f193c6281c0c98a0c885310a450a52db8a2207b426b47cf8e4a06de3e781b6a4db0034009821901652a4e2248a92a46348c454140bd866e02f28abc49f0a2111fe27a847f09ed10a602886291df6014421491571425468689f8283012a03ca7efc9c3054627fa4afc26104923722464c4a109ad230e1c189868e53283c2248a06885301443148efb12be0144461865d0b2616442c785c70eee4b5c31386290ad615a43ad83b3244236d4112842906f60c947c188c923421b8445788a50e521064205841520263a1c73c48c98eee186c46487770d2224ac4df833b25b6274a4afd2d700a2118421483b312bd230e028862911863bee4fa89bd854626ea4afc0510c4e18a44de84289187014432685990b2a180c3bb92d70c5215a43ad92211b6a08941bd83251f06) (q (ReplayFast.packedGroup 6 0x1d560648ec68e0302640ff46fda272091a0a3c14f028e006231ac1bb0165186e0f1922e89fb07b418f44c595262a6a24ec0390166121600b8144835b0cc40d644818eee46c2238c38b220911460f2892887530cdc0ed43a3a09e2a0a1aec5f905010d66314930e835b1ddc101811f0d2206b2183c391060b0b243aa418d8d461a1a039c3050eb601cc6da818c80e70d6477d834900e50c161ac8193832626ea154cdc704be3bd2039c0730319064e15288ea8323073c09d80b2831b0d6477d416b8e7e185a0a5c3472239051e097818a81870cf48aa4073a5ee01cc49340bd840e0e0c45987d5260d01ce5098073017a148403990fb00a21da4061832506620cdc7fb911d139a220c8ac40c380e602f402880c30c46189c0a3814b08c2148c28b86170cba171c7f08a15031a1a4436e88b5102a4bc20a5c471028f01cc05e92970187087487d83591452030c50081470a4628fa0a3c20d0f061d8c0a389db262227bc1bf930325f5051e348820d0f061af40d686db023a22bc24288a525f627ba06dc5710ae618d2061c397220902f603980db017a08c43b187690186147c26c84b1093e25f410189f508a21a1c15c82c9058a2a1c50a878307060edc40d88170ffe2014183835d1395030e87d8a10817b036c1ac80510ec61da42408627055202f41928337184626e44bd89f722b20ea406182030a761a8c162924110761a1c0a381ed13f611bc68c830513c24c2c43540bd855201cc06d84810c4e0d64028861b0a2a02f40a5897b12fe26144bb83a30f06456435e816b12f20e4c262416b8a76064c380886c8297145431382031412047c0b583a30f06052c1bd837d22b213144e589b713ca27ac0a480c30a7606443d787c31ae902f606d8481055211c4039846106b2145411380510c4a1d8c3b491590d460b147c186870646057c05e418d86b228c20a5c20302960eda0b5c203137227dc4e683a9018614ec0a4816b0f861ff43d78307031a063c15c8d1913c111c61ac92e088a3189431180510ae90aa606d84810c4e0d6402887630c361da41548325066e308c4dc897b13f228141d49159023e1a443bb9241058a07b40af89fb0d7611c424e88bd13fa11bc1cf851121020de2154c76300a20d6406d80730902188c313861b0ed22194154845112f625d44bf898d1302237c1d18783041a030c29d9159044e118490c888312ee052435e8867260d0aa6432876300a20d6406d80730902188c31286270406222c154822708c248643e2837b073e1bf45028a2d13be1e0c1db811f09f91bf610186fd023e27e44df8a170aea274c1d188b3018614ec1648149103a0de40c681e08dfb080c37e89f913a622cc27ec1491fb90aa627e82a9023e1bf2445c6250c4601443b48575110749040af84f290cb0d6406d886512f60a8c4ba4867916a22b40f087fd15220634183897905720de2432c76300a20d6406d80730902188c970822708c2486443287c5073e0b341bc81a50a5d1f1631286270c461f1408f89f90aea28b41c184c510cd1f163128623110628142ba89df098a05244f98d750f8a45aa441c62722b2131437e8d1f10cd1bf63bb82030df9219e10189f9137e285c4e989e7074622cc061853b0292063c5d7486586b24b84101862500a21da496b8f830eee28c434881db22b20b14191811f1772057c4fd46fd8d22076c0d689cc855327e44df82a911dd13f697788f8898b188c3b182c91255076e08f820d070622cc0a5c81b103a1f1c3e681da81b701cc8828399029601cc88e8325220a43ec1ac80510c360cec1c58a110c4618942629225238e080c3bb86fd074a1bfc0c784d909fa2a1c29c86bb1522223444587c303c24c8406d816c8dfb239c15289b689fb23c415289c0898b118430b84c4829701cc8828399029513162ee865c829701cc0a586250c4e44141bd911d06b2014430d833b264a0b9417182e1048213144bf898d130225dc4bc853b0eee1a4435e86ff15221bf2262c325040613144e48a23145a277c4f983a90a76030c08f81491e4913161928777098a1a4408f91f4898b080c4df8a1713a6279c1d4853b246906b60a486bd16dd052e1ac864324d643ec039911d220a28a402893151312047c51f869105ca0b8c170929480e7249c509814b06b23f7c0d680730893149427b428d95460e1a05ec157091501ce10781ad029601cc87d835900a2219c52d88cd051a189c4329159017a25dc4bf814908924c2497184c5130502f633284930c4e1e04107871706b202f41be8519236221ec43b87c70ffe22c442384fd02921af4791816b060e1b6c2bd8103057e41e434d44fd936a27444eb844909f9219631383a30f02083c29a876322b21a941bd91b10a5221ec44187ff104221944bc897712ea25fc0a4830701860d543e9486586fa272c98c89e690430b24913428d87461e04107853521f60d6402889c51312276c98d81490d6221941bd8393104202ac4f78817051a063c3d748cd8f02083c500897b11c62332433c35900a21d8c3ad876913ea120431388670d624564162868724720dec3a284ab0c9a0bf4476d0df046600d407b48678f02083c3b187690d4a0dec49691590d460b14343846f236214a443d848710ce0c1451289e922e6260a352c3371e2112061ac8ec6817b275405e41ad82960d647ef814b21f6014427b81ad066e) (ReplayFast.packedGroup 6 0x2ca48e051e3839e478a98fc49b02494c7624d849f26354c269848c06a63714dc55e51438956450a98cc49526154c5e2558c0ea62314ec29c804700ba0f6c69851b3892a46ca984d309092a105420b840926214c262bb8417082a1024984931123670f248d9930aa62315ac987858d1776350c1d08d62a61f2f046a383a11acd4c2e29b85390cce11d2984c02f261216342c98c40a61300bc61e8599260f10546b950a38062434c21b80930a0e428c0ff5305839e074c5f18f6319c94bfe3338b270a6e14e423e847501fe04142498be30072073c00c80ad028a05440bd8d9ca5df024c00c4c07a5de301c29b853925fe34840168417082a10245e38d7f1a9617cc1d08d6b020a125c23b885d10520f242c59303a352311a97fc9010b2e35fc20c8efd178d0f6629d853907b14bee8d992f38a6e14e40828476a5df4bbc69092f31fe54bde19b8b6ea5e74bbc25b8d20a5e301341ed52ef882e10245e389951a954b8e22c88530fb54b6e33982bca58f1e441df52c18e42160430450f1806a016c03b4c53875e1b1c3b94a9d8f32473c2308c53216e414c878884b153a19aa029c09d00a54a9622f80c92112486e033921aa52b17542e98574a51b1b1437d503d80a2414a123d03d048d486e2e183ea81a31e6c314921b2326441488e833b07320e2c62a924d184e0342913c6292112489c14d52838ade15ac2ee521ba43615a42b592829e373c6c8445283a20a4474314833b0716493414280d1853641cc0688244a49b004c066824521114926340867d0ee5490636487730d02135a90dc53d223a1be43cd83ab243648242ee521ba20a18a488e921b0df2456c8449239819a48d61b3924e9b0f09246c3522f894e475a913c0cd050948962dc8244a4370a6c839805f0b72456c1a18244a4331be48db52058cee19d43b951f5831201ea65dc669020e41bc65d8478a3d31e4c85b51c78b1a175a360c6c30d8215d234fc79322fe1b0434f86faa34311b491f5197868a47728c6c1f50885462e22d862722e71e64330516b8f2e36d28b0c3fd088944fe10c845f019644fc07c5155806601e4463816ea27f117c065862720d61e3432f851d148d44de2c388750cd2445a629c0c918a521b61f3886d226316fc3b95123a412175a319cd7d053e18cc43650fd803245e402d829e9e8b092412e8f44a1f7054c0c55095a12a0482860c5710bad4296790901ea0f315c4030504f80ba01da7f9c041079d3dae2fd83fe98370e5c1a38c1a9a5f1d8c3ab865a85df17542e9902682570bbc27d41258256000c09245d98b1a15bc2f890ef0bb129ce08281031f3d16ce2d98d2e9327264c539838115412ffe2c48bfe9ec7160487e4c7f804a31fa087c1cf021d0dde3848376903b192c40e43058e1a0c127a6c3311fe52086389882081871b2c06143078e1a0c1a1cdc6d107353a062e18f4c99c717dc7b14c358a86338a35dc7630eb616cc4fe86bb0e892a760188e808d771abc35d4a67986a299a2dec5bd1ed5299e5338327153940d6018845093fb192c4fe4e818a4602ca738ce711d02105420c840b1cdd3fde076865c9fc3004400a80789fbf00dc53e481b8fc6206a740ce81081a105c8084e819cee10247404fdd80ba44527eac0351de93e062cb90b89e8f16ec21a92e8975f016c5d74f25893239ca790d035092e3ba277bc587005a126c8c5869c9deb16641194ebd89664c1272fc2cf0645371e2de82409b77087c07980c9234127564ea89fe93cf27e44c0837d13cd36a61128399226135d602a90e89a3f053c8b1495f9dee257c6dd430b86160d3a68cc587232d318e0828587092a454261ac3352549308e082849722a1303617f830b86160bf25dcc49521312ebe2de82429547008c84c4a938cce19a46ee4a5b94b636946d484951b5d296e52d849b092e384a52dce03093237f2087c0390956043a518c011224528b6333869a8d771aa42ee4297840e1aec19a829693f71ac44fd4a01867a054c8b149fd8b6616342ed49fb8d5213da4fbc4f709da055426b444f8ec61d6c3a2844f0d464562456c62b21a622b24f9c6f109ed27b6016849b213126e634289b8923727b44fa4865923621924f6c97d06fa278a4f5d31703150dde1c98376919313dc445c8c909e92196445886493d3044c24542318462249a0c6c7630ed206324f2c58d0c252786086814493ab27544c349d78d521bea4eac37d13d91b868b086e12265274e1be89229237222c10682071235120e27b848309e906de0db872693a30b2c17e48d1a40a234490d49cd88223f524e0c5f7085a0ffa4dfce5d01ba379a1d1c3a3243523861bf838311c126e608c848e932f04dc89b44fd858213f41ba498d8706260e35e832b052d25fe02a8e5e80eb00c403a46a587061a924bcc647258124b633492c692571d8c3b492da9253046461448ef8b2a183a471c2270196117407c48cd841e303245ec783076d043e08781449167104476a48ad819610fa14bc783052d22363c18f4691170854104820f12310a1e2fc82869107163c98a486d8b760f9a435c1e51e41219e0f2924890cb25441018996903b163498a46fd8ee21d8c3b7875b0df9205e2fb8402902b032c23148058ee21dbc3fec08f011a07fa3eac18921a90a563b8876f05260a5475e435d8ee21dbc1ae92f52149018603083ea8f8b023c94647c381e6)))) (q (q (ReplayFast.packedGroup 6 0x12645f18add164e14cc3138cbf09c605ec83384370c4a27da56ecb270a663a1c5d1862515d1116629d853508b22b745594ae98832427c68d4add88b2214428c84af03ee215429a8add15d22b6430786071a3518962da862495d3141422c8851095e2c9c1f78d1309b613740fb8855088e189c4478759236e29fe8c68f32911f189c2998887a41218943b948518a6a2afa22cc50503ee0fbc42a853309b2154426f83cd1a262c9c891920908b22c9c6898533213e1896364857488b3111c68d84191746423474341f787de2154223856f0be617dc22c84ff07f6189420a867d09b207da33ec53b0a6a2aca0fbc55109be0f340fb8d128c4b2154603853b0a72359c4808d1b0b0e12549858859106246cc000802307b62dc49748d3088b317dc2f985370a6a116433e885507de35cc4808d1b0ade301c22386250a6e14d457c8529082e126c5e081cf180111662b7885508b221441e6863707de215442984df0bae1102429c5370a6a28ca428c5370a6a19f626c8ad088b314dc29a8ad108b217dc2f9856f10aa111c312c55109be07da22cc5f70be617ec1f78855180e14dc2998447165a116426c85510cb21dcc57d84cb1ac60f3424a8d1288b317dc2f985370a6a111c58786590f1a149c2578441882a344a1f7cc070a6e14cc29a84470b8e110431f84150cfa1894593840b083234145d180930d1a343422c83ef099e21442fd85f70ee6154422683fb15a121462688b270a663a1c86984370a0e07fc0e480b087df3414049868d1a1a180c29c853507de3a1c869843510a2144c32e8b0690a314e429a885115ea2c1c58486590d221e3458548518a72154c2a88517238219645f1849915ed0fbe29d85390a6a15bc2fb885107f60fbc5748517017d214629b85390a6a2bfc8518b008d1b132424f84ff171215cc2444459882a18fc22c81cf260a2f8c45184991675116606c853b0a6a1a3442c885108b11a36985849917c600e48e4467d8882105442a868d1a0212bc20c867c8d1b110431f840b180e10542bd88550a7614d42d483d9106a20cc3d18831113a2174429888f08b2174420c80d90d1a221c257867c910f34346828ba301262f32346c57b093e19f46828ba309fe0e8498d85e30d1a221a33ed15f20764a8433e485f8a6e14e4563484f8be615d233ecb3104ce2e12220c4410c4b215448044418882105c2208625180e15ec2e384470cfa12548d9802d1802197432384b3158119f633e84091a8d19f61f88d67261e13fc2b99143263a3002312cc070af621542998447082e102433e913f165218942b985f10bde17d4645884f20c633a442f8a7f194634ec249849b0e722fb43b984cb2269418e29d85350e86454c30a80d90c6e1162427c57b109e21443d18857104a0f64831930b079200b49315063893612549314ca3991615cc2bd885f1a7629fc249849b17da073c087913509c214c253fc57b1916217c69d8a7f19460f24411849f0f4645341ec84c91a49328e017802d18560b6c5f64a7f86f6322c651907f06a6127c53f485f892a46cc985802f005a21846158bed0ff60b6c8318ca28c4b2ca42bd85330c26185c3c687170c4a1994039924910be34ea312c613262218942ba53118c2e184c3c685c70cc144fe2bd85330be6291c74386130c2e44fc00d803b007246cc30092ff074214e429a8bf70a2a146424d8af48cfb14cc5d58b190be6184c30b878d0e2e1cbc98885750cfa01cc3b9467d8cca19f45da885f892a4c2c34d885f114d4c463c68b190a6614e429a86250ee616fc36693110886025c2028b890a2a14645da849515e94c4629d85390a6a0ffc28a8ae8a27f47240498e87227e02ba931c5730be634ec692926317d94c2629d8537011617b41fc4b1d8a7214d451744419a36171c42a8447163a2e8c98484410c261e6441ec0730cc1110629d85370bc615bc2f785f30bea3414642808b07f220f441883d91a02110428b8a0c888302c4932844107d54c2629a8a0ea5ff184c30b86270f1a1c1c3b98cf58d920f2a58ec8550a6e14d45068a0f081a34142f985150c2d215658e8cf510a92c2629d85390a6a2ba458486270f261962971c4c91a7533d667a85970b22111c32e86470a7214d45658ad909b247ca67ac5970b3e33d46208419170933d697184af079e00dc5ffc2671661215658e859110aa2eec2c88597083235ca42acb1d0b3e164461e85971ae615ac60388550352102c6a183a1039e074c6b18bfd19ea1c845ff4855963a00f42cf8591187a165c6b98c070a7614d432292ff015a036422c88550fc222045fe84bd23e54bfe049840b1a852c762b58c070a7614d458e93111a3610642058ba31a0a024c1d08e8721a6343428392ff10b2215c42888a32612191422c52e38a7614d43238bbd01be4b8a988c599183e16341308d12979b4c1498580ad09322f32984c0d90ad60e8468693050161428e2a88658979b00e45f14b3b90ae4c2a58ec41726424c24603856b0aee14cc9929327092a46cc985801b004600b442c883107b210542048b1d0b3230046988b2f16e2351c0e7931121452c762b58533163a2cec5e68c25185601740e790a381263a1c00c810921454c9e99093250ad64c9c2cc8c370742102461553278ad61054204930ea64b2e142cc841517814c861309308a38300e429980ad230e024c046808f028a) (ReplayFast.packedGroup 6 0x1a2456884e109be257456a8af716de1b6c08e811f115e267c45286a3043a2b5c869904b17261c920c6c10d0cf219ec2b684930d121d4c3a785370e9214d4223906b0c4e16cc55b8ad115a6138426f863f12ba2b5457b86db115e22940c6872315ad2bde19283311076298a578c56d07992ade2b683cd156d213e2ca884e95d3105431f8d12957304342ca859b111e255e6a384091a351b2656e877320d61b241fd8574911f102c20a8d0490db07bc21b851090ab0bbc3b9481d95a6115c48241ada17203da086c1ad0a6e14d40868ad087df07d426b41b783de1442086cab9021a06b40db83ef10aa207458e43ef8a7214d4223843d09922b220dbcab9035a043442a8447163a223c55c810d035a2c742238957036e124c1f78855180e14cc3b187710c56189c21d8c8f0a22078c1e68ab7262a138c97f886c95cb06948f54ab9835a19f20dbc1ad0a7614d455c8ae9036e2b9428c8af0836f06dc0d68535157e137426d844710aa0434574888f035a13dc08683ef10aa14cc3ad87630ee2189c89184af156d2ba60d68852957306b429b853515a206b429d85351566111c42a810d036e223c42a810d036e1c5c1f785330eb61d8c3b886271572136c8918d43095e344c308840f1ae52ae60d68850903b121c65541b78a7214d456481ad8a7206b440e84e515d21bcc0db8aba8de7145437941b78aa6207427581ad0a72256c08681ad103a1e54574851715ee215427283cd180e13ac55c81b706920dec1e04af78a72267255cc855103a13941e684eb035a04346038539036e0e0c54b41b7823e1d3c0ee81d90e9206dc55c840b1a092ba60d6885e956f350c2048d12903b06b429c885f0a2a144c55d881d180e1a44379481d8a722b32379c539159d06b637984df09c2136442a83cd035a1e3c08683ef180e2ae46898d05156e20742058d1a9573125420b840909362eac5f6810f1a752ade08683ef10aa14cc6898b271a0a102c68d872f24121dcc8918a5f8d9245fa447c43d20d613241f181ef08832b7428841ad980e137c379853b156e14dc26c888f10aa0f34270810d088e154428b8441245614ec6038ab7088e043442a81ad0882297c21e870f07c615d255bcab70d222ae252fc10d0a66111c220843d099e1dca4abc92b087906b629d8533090e1b2438586870ee60b142208a5f156e255c55c81ad13311bce26f84e109b204341f788550a7614dc29984470aa22ab455e86f30a2a0eac1e68441087a133c1f1877315bb1c2c387857488830fbc42a85330ec61dc43138611224611046b94a7f8c4e41aa379cac30a76111c5568959152a0cdc53f806b01c2478448144598196110a0fbc5872365043608685370a722c74563810d0a7614e4557810d03ee13fc2898855079a116460385050aa2145428b85530a720fec379862708724c5430784eb157621b64368415083234345d1849917c600e475e486d9a3612546b346f38a6614e4223844303f61dcc3738abb159e1a44566445987de301c29c8d631a26125455d41f7821a14e429a81f71592141c28284ff021a0fbc42a8c070a66144c2a98551079a116421b843510da3d0445481ff164e1bcc0118b1690db14cc2db85bf165a1dca22cc53307ce21b42db8b2c83ef217c086c3ef10aa14dc2998535088e07dc086845915d20ffc202800f012e0f446898b2715ee110c56e888695ef14dc29985350eb61d8c313912315eb137c5684ae9821a07dc5774459821a07dc574845915df026c2024ae9821a14dc29a8add8aa62b4253fc75303b2077c3a49090932b1da421a84d688b304340fb83ff08b21324223899503f61dc4221499588b213340fb853303fe025c5c4488f957a2b5c3488ad488b304340fb8c070a6e116425990d315ba125455e488789a210dc0ff4459980e04340fb90d315ba105c2c38ae916fd04360fb84ff0a0a141c22c888707fa223c26c85530aa2145427084df0a2e04341f78d63165a2154299899502ba07fc21b843909ae49041e54995980e161c00d91b2821b21546038533132a1894086801b0de6448c31387728de7161c8d98b2a821b18940ae814509ae04342db86f2932b301c2c38855082a265453f849b233529fe2998b1b15ea448a4cac82310ae265498c8bf6932b208c42b849b2616185c6b3488f910e21540fb84590a0a265425984dd09b6146453f8aef111e2bd658d8533082a3004312909e911f1164603888f0b0e2ba2577cc07132a223c25983ef08b2161c5fe8ae9805a46ca53fc3ef10aa111c30793070bae4c543128a7e911f265426d84dd110e116428284ff03ee0fbc42a84471ac6189444785d7262a29fe2db8a7e911f2cac447865115d12656603845909fe214424d8495132a2fda574c4151acd26564ca8add882e2ed2443cc0710aa0fbc0fb84590a0a13fc29d85330a6a3a1c20a841717822eec58c8bb50c4a125484f860f0a32145457246f38d0e15d222cc50509fe07dc1f78855180e14cc22c84931202344c5938d0d09322f8c379855109c2137c28b9123090a100c3138886890b003c24246f395ba2ba456e8c0710aa0fbc27f84591202343424c8be3164e344c28281f70a660ff4577862502ba135c2db84350de6175a577cb2710aa14cc01c8ba308324bfc68d4ae98a7614d48208aee95bb116424985070a0a13fc0fb83ef10aa301c1e68d131a1a)) (q (ReplayFast.packedGroup 6 0x19ec225879d025a136498d8537153214dc56b87530e921a2436d88b7103e076445e837b0a6e02f41bf85b3060a26122d9c537150104b63ac87530a6e07643a48539160a2a9c58185b3178a14e429b8aa7064a04b419591e514dd16ce29b853906f60e0c1bf89a9208e2a222cdc72523ee22f21d4c5350752112e08684b10a7214d42258ac90a17154407a444b81ea043433c875b0eae1d642998447087621b4835850702db1cdc3af86ed0aa205b4298443b87de110a0b6c887042e13da07ac53502da03d408684b1157d0ea629b8ad082db0434258853901ea2aec26f810d09620ea407a85370a66111c55e85150cda115c560862702d90ea608684b101ea14dc55e84df09c203d408686890ea61d3c0ec81df0e92111c28b85151336240c4ac8ac3158a032c19c86db089622bc03588a50e4a0e0c8678a9482db05b435983a9134648121d4c10d0d6615cc30b412d8a6e14e4553833712d903d6096850b01ea14dc29c8515158d04b629c812d01ea2b3a096c50b01ea14e41d48517133a0434249843b0da604b435986750cf219dc3328ca10a6e14cc29c859b0ee602ec5958b21020e11f443087fb057a0afc181838116460b94592459b8a16189c0968611021a124c21d86d30d6603d434487530e9e07740ec87490a7219b427980c314c210dc54b8347220e0dec39288c50f9a06e420c84171a3510de19580bc87530434249866d01ea0434249843b0da604b435986750cee15cc29983a90c4e1dcc0fd89a3164e213c523841716310ea629b8539021a2c0463c86071a36105c2048bc121a6351a096c50b01ea043429b8539088e15ac2cd85950b1e25040968517160a2c043038ab91a36434c0c6412d888e04342ca858f128203d429c812d135e26b430382238c8e35ca096c447021a16542c789410a1603d429c812d0752088c567853915720ff427f8507086e181c5654437821a166c2ca89a3086e255c0a78d9c8753142c0968447021a16542c789410b3610ec07a84930a6614e41d48b0d12e22ae44d18ae9023e0ff427f843712ae16cc2a980cb20f90ea6086858f0b2a166c344874f03ba07643a485390cb22ae427f85070a0a1bcc1d4811f103a16cc1bd838105be0dd453b46f38e9e07740ec87490a7225344b783830c0e10fc3e74659821a1a243a9874f03ba07640ef87490a7219644b786070b9e35ca32cc11f103a2dbc1bd8325220d16ce0868c01083210545bf8a6917c506960d2871306e910ee21d850b81ea2c7221fcd67092e346a21dc0f5025a145c08686890e9e07740ec87490a722b344ce84eb0de2256c379881d06f60e0c8838a9688730e0c40e42d98b6e22a2096c85f01eb14dc09680f510a6137c56a40f58a6a14dc09680f515a105b62ca858f0cb103d607a84e1025a032c08686890ea614dc0ec81df0e92257448282d901c2112a096c0f503f6124c0868533088e04b4902816d0a2e138426f851518d61acc2c786591572124c086866d019e032c27f843715d2258456f443792ae346c056818d882e2f020b6c12d088e03d40b6818d087a0fec36686c503f614cc08692050196124c635810d0a6a111c2ba858f0cb2241c22b8ad8831b1d8426a886c82db07ec0fa8533088e1dcc0b683e3086e2ae456e416d89ae142c21e412d8ed203d40fa843b09ae043433c8439157232aa07ac18d01ea111c55b810d02da1bbc096843f0f92110a0b6c18d01ea111c24984f702aa04b421f85b3088504b608684930cda03d409687070992133c1f2816d086a223c28881a3033e1cfc4ab801882db0434223906b0e7e05b2096c18d01ea111c55b8493021a19b442783fb025a1b9437787c902da165495d47c987fa0fec08684930cda14d431388cf15b22ba44cf412d821a124c336884f031a03d427b8155025a16ce27f8994825b03d442783fd031a124c0868533088e110c26484cf07ca05b42ca86b3240a2cac59384970a6204b458d418d81ea124c0868533088e145c27084df0cda16cc3e4884f1106110c26484cf031a05b60b689a3964e1054597488387fa124c086866d0c4e220c63c8961133f13fc4ca895702b9258608686890ea607640ef874915d2268c4b0811f06722dba4abcd671a36125c20b8c0100722f02427c44720d6223c55c86270c22255a40ed23723a51f2628a80f48c7f047c97b45b389be284a0c6c5950d6648145958b27092e18fa0b6c5330a0a1dca07ac447156e043429b818d01ea41ac315862710a6137c2d9816d15a916ce2cd857482db137c270810d0a6e2b4c0b6895c81eb06342238493021a14dc29a866d01ea1324221862715a22b4c27084df12ba2b540b6c2d902d903d60868493031a111c55b866d0d121d4c29b81d903be1d242d9885309c22b544ae884f01ea10d416c8b6f02da047c569899f0cb2148c391c58f0d650b661928af7066e2a6411482d9078105b629b8ad50926043434487530e9e07640ef874916de1b6c08f88af133e229429186b315ae163c574872281eb14dc42984e1021a111c4ae85b315aa1a243a981d903be1d242218c290c56189c4ca8a6303ca0cc436d88b50f9205b4869881d00d603d255bc62f07c6110a2d9c5370a6a2bd20c6c18d0a6a1d240ef81d90a6e1d3c3a985b3021918fe33c867b0cca14dc29c80bb16562c8458d810708fa0bac4308b230ff634ca2d9c67b0ae6) (q (ReplayFast.packedGroup 6 0x1420d80a51d5e009420c8f9d08263e6c0be8097085e1b8c201908109fe15bc7b68a7300c202047cc80550f5a1fb4436417d8836001411a87b102fa3db42098f9b0bfe027483a828282fb106c20c80051f3a104c7cd87b1085a107c0be8f9900aa16c40528eaf004a3e842258c9f0102253c32b886d0fda20dc3d683e101fe29cc26184ff1299253e040841b083200147ce84131f361ec4216841f02fa3e6402a85b1014a3abc0128fa10896327c43687ed106e1eb41f080ff14e6130c27f82510922177c7c386f52491253692484908f63106c20c80051f3a05f47cc87b108263e6c8408f6d010201540528eaf004a3e842258c9f10da1fb42ef87ad14e613fc12889c11ed643bc7c347b1800a106c2098f9b21023db40408055014a3abc0128fa108323e742258c9f0c9e21b43f687ad14e613fc12883ff1ed63e1c877928282fb001420d8fa108323e742258c9f08263e6c60c842b0b6e44bc86b8013102e421c3d840a5883600147d0817d01491b8e04b842f080102960528005083610642a78f9c814b001420d8f3f08323e742258c9f08263e6c05285050e16421c20d800508263e6c79f80a509fe141425984191f3a112c64f86e324121ec620d8005049217742c98f008e17193c21684628dc71d6432b87b108c50296259841b083200147ce84131f36029437187590cae118c215870b1f3e303c42ac5710ada175a385c46f13ed1b8e05280050836104c7cd80531eda12cc29481d10a4e10647ce89c10896327c38586e30ee63dac3d8c42b13ed1b8e20d80050c061d843a282f31e020a2c87b40a5896614a40e885270c061e2c05287610dc61d12052c41b000a104c7cd8c9f089612cc20c8f9d1382149c3c5870b1f3e014c7b685e9010214a40d487730bf61cb47b584051f4a10ac21780130b02199c7cc88550b6211b444280d922aa1ec46ec801d01491c2e9248c0e82fb106c002817d1f41168628381bd0a5105f6002841b08263e6c64f844b08323e740be8dd90b7212cc4a6870b0836001430185931e0216841318f86929b106c00285dd0b26097c780470b8bb6195c327870b0bf617fc6298949848a44b402f90728e17193c32b85b90d8215d442a87730e16435c22d852682fb16e40be816f0ad6326a0b7c05b0066476c6b28077019205ba0bec03300b605f48dc807922ee177249fcc1908560f4449ec00d001e29741f54005895e0012457c105004a22046678b1f0fb100160028011079d001657888af082624fc4578941079a4a841e78005127a3eda49fd2a1127e22f47d489418b22240249fc8bd04ce3c0a49ec2671e0d24163d18c809207107c64048af882622ba467c679117b13fc24748af879a48b41e7856b1bb6003c0028b891bb9223e2c785911f49221e36391968373063c1c081b89107189c1f2844290ab1e2c327885490db0a2c13b485f8ae6123a3eac2210fa9213e2a09216904315c42b685dc903f19fc16544bb897647ea1b1c3630595093e082824f0abe33123e9c3a702921f4a36fc25704b61b7a40ec79b077d1f3e11283f28f9b1e6c6da47c98e621dca380cdc7225a198213fc27f012a1c023d9c33b07351e5628084888f1f31542ee4753937230a23a7c10725b51d263a48417083640c23a4d01d08324052392c769175e0c82379c5f308091b6e3b084d68cfb19f472c8e5d0812396a33ec67d1f9e10347e6467d882e273233dc5830afa161c81b4659804e08bc3d980a48c8f15bc2b585d68c7f0ec43cc86290ee5055e1d781571e2616ce363831e8b3716448db4533a43a0752285d1590cb511ee2a78e70889702ec2258253169d112e05d844b2552092460e444b81760954688443b8dde472a108c20d0422236a21cc03f21c910de32f9042866f02043d0432b8ca61852061c5410a86030a111c0911c91077e082849903bb199c23d41d983b23aec24a8eb683b3126c24b8fba833f165c82c418d833e046a086c79b0cb503d674080d52435036e10489b0817b14ec05e80f50a6e2ac2061c5b707cd02f611180f50a7614e405e84df155d02f6111853b01ea145c4cc82230a26145c28a80c309c2043429d875301ea19b406d832b194206344b1896912ce252405e8437064a20ec49e418d821a088c28a85130e92077c0ec81dd0a761d3c3a9868901ea145c33680db06561acc0c68aad087220741bd8821132506365738af30c7e2a8206dc223021a03d433685510a660eac19586b30ae6481406d86170162063206dc1b501b63f2491040c3821a14e43a481d903ba14ec3a780f5044619b42a98551134a13cc19586b3018644ec54f432b821a16542b580f515723a1c0c640c395da2b8c3448439070625942758aeb0186166c1958a6a831b0cdc0c68d1a8347068c93b43a980624bba19bc419082a2e8a111c0f50cf905b62e38982825b1e4c3c686b281eb0434258810d01ea1bb42858223025a14cc2238737192e1acc55c84ff09da1d6c3ac816d08750c1611283bc844714dc29a8ad10a6e14e456380f50f3214dc56980f50f1e0c14369812d021a136435985950b1e19141114305860a03d408685370a6a1bb4588430581ea1e5429b8ad4825b03d429b844b07521e5456a83a9021a1a2407a867b08961e543c7879d025a138429b8305064a20ec2d98337065624fa2d9c94f06622962182c0f507521e3c3ca810d0d12) (ReplayFast.packedGroup 6 0x126c6264687a486414452c91bd01aa2a0402e919f006229aa1dbc25d04c218cc95c89af07e64ba4921905114b246f42fa8a8101aa29dc142866f02be180c31b83b105120174544837b06c20d941b3831f03fe1dcc31f820103061dd403d807901b2006c17284c90d0e15d42bb822f0fb61fc415b83b71e2220644978a3914762294446874b0e4d2a261f992e9237a17d4921905114b22a0406a863314ee0a1454485f525be0a12544d2e92486438c02e818923ea467c95292a724b60dd21a0c2210f360d0486a4a819afa490c6f64a7780ba003c9388a6b9346413a319c05d07e62a2403d80c91502414454b833f21c629648cf921b11c646f42de863300f200cc0da927114ee4ae4535842b02fa449c95390c7205e1e7a535c07b11c646f47f0927120ee03c47a880c914d52a5e1f98a8900f60324319805d150241440af8a59243646f42de8079006606d49388a7707624ae496f8285247e17f407887731b3a2a5c60681c30e7a0e7a54bc3f3151201ec064863300ba2a0482883b124364b7c8cf91bd0b7a4ae452c9271050a17f43b988e3036a27ec376879e95130fcc02e8a89248603548de8d7d20a229644d1889f00ba0fcc544924301aa35f48288a59237a268c19e92df223a4682544c3f300ba0fac90d91150ade2a0414d80cd0192227c1a38f5d1469268e1d8821f00e2419c0c480991346479253bc05d006a413c0648a771503490c88a829e94ef0ec402e803500f2413c0648633043e419c90d9051237a296419e8099251129ce39c872f0ee50e8e1c083a294d7057c1d881ff09ee06d417e8a6b0386069c28c85090f3e1dca537c2251cf929ae0af83b103fe0c4c1b2836f05fa1dcc4fd879e94c710ac0d743f387e601ec3218a61a5c21f563cd87d49307492424747cf85820c8a3e4c45f0cb90fce02e87cf00f200d401b919f07e63a04467896d0f92106c4c147c98f9e01cc3e48efa94b316fc36888a88f9301748cf83ab0f9216fc26788a88f93089495c87c914c229642b492e9019603e422f861494c34ae44d6879b0c29296630b87c98f221f2487f49e98e6231523e7c9bb054e28441f992b900ba26bc4f480e908be42ac6f683eb0b7e3bec2b883ab0f36460c3b987cf0e62142a3e7c15500e2087c3b9906718c2442c3e790ba93d30fcc74081890cba27367ea86c8936311848b949678196117c07c43f387e6177c2db8e17135e177422f90530f363bea4b0c9752152270a4acc5bf0d8a22a2364c9591e5625821f9c6c901e20fcc77d48cf919e09244b348cf9c8e098471847cfa0ce1dcc0d0910a8d934ae402e87cf0f2626bc33090530cbe16dc70b88a90196233c27185f3233e49c407c81e90d9210123e7c7cf1d8d26be3138fdc935b17bc2f88772933f267c76349a982920cc48ff49a58ffa4be24d1c115003125964b283c2933f227c4a6c0731299256e314895a86270c4c7e549998bde17d48e84817a486205c4cc499da46a0eec3b9499b83ce1d6c8394999a1020a6a4cac679091d264e11380f8930b1e4462847498e923a343a489851d0925c620a8970930b1d2420a8e749307260c12a82611df1260e79c82491ecd25c6205900e92df13fc29649578bea255a4b6c96d1de20954794496d84c209247aa496992d209841248f5a92d33cc412a8ef292cf095471e496583ce0a7a4b1c397224925864ac8eed04aa3c5a4aec65d00e6185c4adc78d0cc125661308f4484f3212c059400986a6002413c4957984e0a0404a829e929b032414f48fb91f60f3a467c0cb0c4e117c83548af8bea31b2447c1530cc51fb68a781248f6301cc32d470b91d601b449346198da24b722d9c4ff1371029608984ff093e27a445e84cd0ae602920d5c61911d5018625488ce800b106c00284131f3610647ce81ab012e026c2258c9f00c237642d981ff02ea49c22d9c0f1030a2a3a030c26d00c1155e2ce823283570184002841b0356095479f41ab80c2104c20d80051f3610647ce844b04da376402d817d04c23c0401a90f11aca06ac0748c608357053c6b2418d83fe0c7c078818300f505f6202894d0355029664d81fe80c3001420d84131f3610647ce80611e7e3e840be85b9014a004c04e824300e641ca052c41b000a3e840308f3f08263e6c20c8f9d02fa112c64f809f014a016c3d880f30aae1c2c0c69087063317ec2828404831b4a0c2ef845f0805029620d80051f4202940308f3f08263e6c20c8f9d10da05f42dc844b193e027c1218245129a13fc28285070fda30a418c9085031a07fc00c80f10aae0114385859321de456a18cc44b193e16cc07881ff063201cc3b98657210e177a2d9c0f310d6458c2ab85b309e921b6215921a8f6321b4002841b00c23cfc02384131f3610647ce8fa1014a05f42dc8eaf0896327c120894d09fe14143d88f9f085a0fec2a7846d0cae1dcc4a785dd0b26223c7808499115d253e2ea86c0929b014c8de840090db001420d80611e7e018c2098f9b1f4216e422587ed080210142b585fb250630d42d947ed883600142098f9b08323e747d080a500c23cfc0be85b91d5e112c64f84f909fe14145398f9f0f6210b42a7846d0cae1dcc1888c531f0e17742c9888f1e02126433381dd222630ea3d8c5070a0a16e4840881708ce119483986570aae091c3b9831903fd05f62178a7100be16e4064824280c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c3da84fb05ce1d943ae83d505c20ba45908d1d19ce1d1469185790e4214f429f852d0a4e06a424f8c671a1d23f63e4890b0f6a13ec3b2875d0a7a14fc2a1802d11fa0b8417487452566124c24f90dd0a5a06a45b081290f7a20a445f8b73081e2d7a5b0c103020a2c342078d6891fb1f2447e82e705d20b845aac7650eba14f40f581f30a7e313a47ec2e70f9212c417088fc8f93242c3da84fb05ce14fc2a18e9705c246a45a78b21173a1f245aa8493093e2d8445f882d0f822e4c2088cea9727150c29f8e97036604a40828b6f882234f25b0c41116bd2d5617391a925792d3e0218a748f9307ac0f981d509f62c845ce8ce7036614f429f92bd0a5a12c424f87171a461f24687490b8b26437c17081eb0df207f43ae83c301e6475419e890a968b339c5f28ba51a3a31fc6874b3b8b0e2d52485c76f03fa45b414f92e091fb14fc0f581f303aa14f43ae87651969238647e88e112152cc65a9909916f52cbe25788fa965b12bc29e85410df213b22d3c4b10b4d2cae00b8284965312c42934b278a7a14fc9664b2589622c12591c05b22b613a403c4b21964200b40118b3696432f9400f8b52963f00b43f64b1983022c6258dc189163314f42a086f909e92c5e2c492989623341c9588c869613199c3348b0918712c362a0853f194a439c69e4b09a50a304a582c6ef22b92c0e5ef86f91c09250e057801300ed24662b9856d0c25245e00691c48d7f199c3348d0f250a327a27ec943122e0dfc48c43f38d7e46121e0c33b07e613f418f875707811aae7c1926d04851a8635586a10ae922ee19287cd11752bde33485810e4217a434d88a30fce1fcc0044479820a125c23c406580ca42fa57ac38b24412bce04e85ff05052bc610b914903a9034e069801895db49940794435814e02a40a743eb9d0241dc90d419f8be6165c2db83d1001a003c1f583ed080a10d43128add213e1dcc2eb878b033d00060008007024d0f765a283dc8c6b00e431a4aeb8e0e1d1231ac08f0c692ba62fe857495cf16e42ed45bb8b7644c2248c6810a021242441c1030cd21f5a3bac7630cc118fe0f887748bf308242fc4459841218fa194c78108b10a5614a83288f2b1a043ca466d81a6220a1b1c11506c512d6013909a842b12d43364211842a0842572c09124692b8e05e8bf095bf02f46844ad9817a2d8256bc0bd1aa92b5605e8c6895a702f46534acf817a3342566c0bd19192b2e05e8c30958f02f45d84ac5817a3562561c0bd1a712af605e8d4e957702f46ae4ab9817a349a027c537009d22b61d38f1e8e8f0cb48b345f98ef648c222cc3310e8d0d764568458865317e41ae40ab865202aa55bc0051ca12a9e05e8cec9543124c24743c183ca0f0254fc61909e50fce3b0875907160fcc1ba4a9d8f023c8a54cc4c91af92a5e016858722212a4e065914a95131b9437687729503193432a920494ef1e4c37c86608e231c34388929494d72a4c6f186731c2529662d88d7493af14443838530849f06cc12749a382be1b447994959869e0b84910460f8b1a183a474c5870791237e3338bb891ab13ac23648a58f16275a446c797077e0b540b7481b8d8e0c823f8c0730cbd1a9e3538e832026104c73c47e59dc6125476746d5841e1b52240c20f09010cd619a90a88fc71e64230865e8f9315ec633474b8ce61d2a3bccae50a511dd60f98772863b1b1c18e474b820e19c61a982bf20ae44620ccc19906e1021e04386708d0f14e429b847c88ab009c041920a81c7115410980e28c7f1dec86d463380e647422dfc797077d15de3b087448a8f18a454e450b862209121f9c1e307810d063c08546856f0e64963420183ce46fa0c6c791071e4c8c899418381aa41c20b7c3430d8e0c7c0f28e7c806f15a42b885d30a15006e1f98a8102de1d2c31989af24361a1c01b83b12572414452c818d0ee61e4c31f879b0402195c8ad857701ea057c3c68183247e0d0402e85bf134601e400d89670432097431b8289045e1f6c3f882b7141e497450a434184ba01ec13888f911d223cc85488de84e3085c92f420183061f2447540378c6626bc3a580f5243600dc1f983b12572414452c818d0ee6195c3c9923f0b8e1e6c3c687750c7e2a042df8687046a017403583411346259c10c82010fc624bc51c898713fe28ec19c8779103609c23f1d1b110f61f8c138832525bd0d0603d83410306171c03588f711d223cc19a91750fca09c20c6d05114b226bc2df85fd031900de1f986330e96486c343816f00ba1f2432e807721e221b401b88199c7638fa3a5c16f07e618cc92191711c2e19748c9879908c91c9e4758183855e27d20b7c3f30c6626bc2df83b1257201740b785f512b21e4c3b9818d2486255c0c183ea831b26bc2df8a8107624ae40c645bf91aa0ede07a9072831b03d42e1905102be29dc142925b06da0dbc0c6416f87e618cc4d792b902de15bc2df85c3244e060e3378c5482df3f541f98a810c6626bc1d892b900ba4ba48b2924301aa46f482885f5060229640af8a77050a1a1c544836106ca0d9c18f81ff02de063431f818300f2006c01b82e50e4e0edc71e8f35082e3ca2393c2610e4e20643a58e95082e3a4a40ccf37082e3cb23a5c74b1e0a105c780474b8986040c83787f910561d2c2648cbf1e4e124c65d474b8af635c2393ce331c3638e472081030afa) (ReplayFast.packedGroup 6 0x45443f68b9703660b5467941eb804214f42a084f502fe13b424984b1093e058c158803503f207ac3b581fc857b008429e854109ea05fc27684930962127c0b182b1006a07e40f5876b1c0a2f7c0fec5930bbe2c8c0fe42b185622f7c12e8bce8563030c158845518910ac652180c283fb0c849558a66831701548c0802080ab00840fe818903fa058c36980c3078e008415884e902fe0154237818b1846125c2c18587166236040f992bc8317030c6048bf3092a108202ac02103fa1dac3ae82b102fe13a437d81630da6150c2a08ded018607e429f818b250a122c244831f01fe005c33285732372101c15e8c0916062fac5f988df17aa2fbc0f9830300aa2e048378029086d0af62a18541004237b4061802d13da34dc6af8ce1197231f46a681f3060601545e482bd086f020c90f418b818614f429f8d6d17f2161c77b802d09361c5c0c587ec856307f40b180c3004231dc37784fb0afa05fc7028b55184607cc2608b6f176d07f635686d3018614f42a081fd09de124c259849f05622fcc5fc8c09084307cc3338b8100524262158c0c3004207e43ae81eb0ed60ac44f6866719aa435449d825d0642345458442b1804207e43ae81eb0ed6338486a893b04ba0c8468a8c4883fb0c9436980c30a7a150427786f9092612cc27d8e05098e15f401683c9104a1e9c2e88349067e07f41588a9a83fb008403582b10f0a251c7858a548257016c8ec40c38256030c010875d0a7a15043b584af09da13bc58a907a825700843b7875d0a7a150c0fe812b1842118c21092a90cb510860fe81f3174a10345f280250186348c95e849f1a1e108445387bf0c3e427467381a9164d10860fe840d03e64af4249853d0042150c231865309f610840618d230d7e1a6436c86d32302330a210c53d03fa150c23180c31a4615ec2c084fb0ca63472206d2d3004104ae0fe853d0a8611940fe81f3174a009c0618d230b1204ac35f853d0a7e036411786590fba06a444e85290a5a124c64141fd80424ae46818d0b03fa341c210853d0a862acc68580212572340c0fe8d07084210342a18453156910360fe8d071a1610dc2068ba4886f10dc68580210ede1d7429e81eb0a86198458d8cc321aa13141da890b19cd10de68581fd1a0e102c68e41fd975240fc685876f03fa1d7429e81eb0a8603e421b44c18ede1d7429e8543207e32ba1eac5710ada176a12cc5b1110907ce2ae8020818712c4061412b8106020458840c396da0084582812b0b4e330c12c84fa8043030c12e8020831706a429540c38eca2cf4010832503f207ac06181f3023a05a40c592cf0da630845c984fb0dde312458489ec83e7030c3698765167a2f3c3e481f309f61bbc87c8c4918422c2424a8aa281871d9429e876b07aa13ec06184c1179e425c25989f68983008419290b288ab318c61c43d58eca2cf4010832503f214f42a081eb03e6062c5e784f102d212bc5c941f38eca171c08e84c11a8a2e1a010c76503e600841ea8c21165a13ec1368b3c87ab0f543b281f3170e2cf401084550da61be437884c118922c2424d8aa288ab45743b281f3004243d45e7853d0a8212c424f8c491872161c5a18c2283e700842c581f308aa2ecc8ae44558df21ed20f9c3d5004207cc22a84c11c0a2efc5d244558df22cb487a8be483e7162c1ea8765023a07cc85a8ba5101a12c424f8d231a1e162408287b50a8614fc74b8d070186340c0268454901b0f5408e8765257a07ce29e853f03e6124c25884af093e2e9468e8d2321d6343c8d786bf020a1f74667889d10e507ce08e853d03d607cc29f85270a520e740ea458b87aa2ccc406811d0b162d4c257929116be4af42098b728b170f542c58b32901b0f545998021166e2c64260458b8822106c5af903f16e50f563b2853d0a7e0f544068b3d16a6162c0178d45166e2c845a284b1093e2dec5b38105169a1f7c3ee87bf113a23f40944b4d901a0f545a9876517422cf25a2c3d516a6351459b8b210eca2cf429e853f0a5206a45a287df17412d1629e85410f7e31140924b218936125c5bd8c7716cd20363b28021168a2d345b084fb07aa2e746a28b211c0a099c29e853f184215f45d884930962127c45f8c49187220b44148b09020a1f0444e869b101a04a25d8c53d0a8214fc27885270da61bc438b8ef718912e7627d80210eca058c0c08e0504ce2e4e610857d184630e463b928518922cec6094b6187aa14f42a1825f184230cc2318653081e310a5aacc231aa231dc9428d5f167632a25a2cb45169b2ea45af876504be30b25a2c3d50eca10245a9825f1841242e0e98b2691fb203451648df8a8214fc5ed47c99872425c5e7402183d607e4010811d031614f42a084ef09622d12010c765182e2d3429e854117be12cc2768bdf212e335401086d30f6a1bbc87c8ce111be330a3dac26709f51d963da876512161f2447e8b4599c214f42a0849f096613d466a8bdf095e1b4c33389ed1985242e134890a96632fcc6af8d511a32342a485c8fd0a7a150427a87b516f61f2424f8b670cce12bc2598b2109261b4c59848fd8f921d9425991448f9314f42a0853f11fa1f2427748fd8eca07e429e854103d6062c27747c9826e14a23dac7b5164a13ea3dac7650b8e356c0f581f903161ab23b2c2e90eca23f43e482e705c22d54257849f168a348a3b2c8fd0f92)) (q (ReplayFast.packedGroup 6 0x2aca3e5d15b0f95301e2e9871103d60e7a3f6c58d250617743f68616980713442224bf982e22fba123c5b9048d2fce09d8146975317443094b678c6a2f6a061c3ad00aa030c5d443798e1a0de255ac14f15692d4e07280eb0062231c0538b6684ff2d4c13f4a5f8f1a297c02a4bf18f1a196a5f7c53d01650586009816094bf16ec52f83ec8eeb057427a47578eae1dd233bc7970ced2fae01083ec97cb1bfc11f4bdf97b614f40d3473d83fa091a399c7330e792f6e07780e7009d2f56973839120992f3e305878d0c1a1cc45e6c6cb00a92f2e19f86a10df52a8e1d8829b20e6017c5d9469980262a8a1dcc3b90d312f2619082cd06452f16363833f11492f0e3c584c0977f0ec402a829f0d9617041224bb98da213d25dbcb45069d2ece0fe8244976301540fe86cb04892eb61888054845708ac1a7830f009d2ea638685749547003455143cb909e0f2a5d2c629076218344d648d9841e23625cec03b04f12e5e01d8dbe972713bc3c5928c970f125c24d8e8a9703044c2464b7b9c4638bc24a8e288e7b1cf402a48b391663b725b9ce231c5a103c7124b6f8396154c1154b6d8b3211ca365c6cf0d9615d25b3c14f009d2d862fd805496bf15ac636427b8d4217c432c4271852209ec1384b598e622d124abc9570535058600b816096ab0d9404c8c2696a70d94027497992f2200a5a6c7310e7601525a2c6eb0dee01525a1c56b21bd014601a823300a2491c14f801523752cf62cc89990c2d2cde3148ef5001e3f548d485991332185c8e888692266309a599c54305f107a60f481fb01f5035e04a80d69663174430b4b2d842e07523b8c75f0ee2196a593d11702512c9636086fa964705c40bd804e96430ef41df81e7241d2c6e7e18fc508123f1a58cc8691c852c560c78458962342047384b0d961a399a574cae90ec22292586c0df01ba37ca532c59914c908ee31482350176182c4ad878d14e60be420685750b8208ec21b85428a1717042854b098f1a1ec2582c2350176103418a85d10ae92c0e296853115ba455a4ebc9d70a512ba6354878b0e8926962cc89a4956b06740274ab3848a487482a804e9547005487e4a9ba5060a12547c1c90382013a545c4c7081a0bf2544c95b0c2d2a062ca816a94e7165446f861694ab085c83348df8c1a1e34337872b11bd290e2cb8616935b1b040f54271829e09c24d4c735098d26964cc861292bb15a42b7895c87d313441f4499d8b8210da4c1c21f01f1251e547818582ea0614027490b8b1a175e63785d691fb14f405748df83fa15d2439c25104d22a2c77c812b1b7901a61d782190152029c07680e720aa01a440fd21d009d203629e80188ffb057426b47ed8e6211523e4c1e903f603e23dad16b0f9a177a3d3c7590ed2197a3c2c79b2385143e287863e8ee70dbc1424711875a1c4402a476f834242ea3b5c48924c906b60d6865d234e29ec07b41ada466165c0d6476588be42323aec1e723dd1ad61d78153009d04d635a8759026a1092387c21f0192013a0dbc3fb0e1e06dc22243c1867a265a160c2c107160f02382c27b0342480c83946ff80c6017c02744798cce11e2374c36b009d1afe2c3919a876f126c43a910f11d10d162de83b71d0106ee0dd804e82af03c40748153068a46ac0278c6102ae0c4c4638099034d1ab63c08f8b211e26a22bec6290f360eac11292210f9a03248b8857d009e14fc841810d0ad215bc0fe87310c2d15f68e787cd244218a43cd83ab06ca02642be8c27050a464c37492828d330eac188830f0afa19fe04c804e8cef1b1c88140db8dfe0e0406d430381de0c0a33ac3ab02de13042068ae880cb1acc03286750cee193c32b805480cb43043594021804201922ddc0210b75067e010819e8cdf0084540465980422a222ecc0211349174601089ac8b4f00844c14271804209c22c5c02114e515f6010899c86270084189455d8042421a0c3c021030d09fe010827e8a87008440f40a5804202920abc02102ad150601091228a7f008478d453d80421ff227dc0212491131e0109204848f008412344c580421762260c02118a51226010905a88ab00849044437804219ba210c021197d1036010867e880f008492f430380424332089c02102250af601092148563008487641ff80421c120fec021227107e6010914083e7008487741eb804243ca0c5c021213d030e01090ca80ab00843b9404f83fe008601080c3082e0152010c04f17521034061802118060152027c055018614fc2a1804f17863a5c2048bac809f030c20a8054804307ac061802100aa013c2048d4c809f2c940c5402180aa030c0278415081207ac0108b0c809f030c2c3853d0a82199c6118b5913d900860618587005a126c1e48829113a20b43e088230fe6062c2e3802100d614f42a0853f0cd22cec0818a9720de21d415f89ed0d360e9c5e582030eee013c84985f915fd062e06184fb00aa105420b840903d635245d691a904c2062a0f5c0c300aa105c20a903f17522f0a0c5c0550186102420a853f0a86310c74b8c2c80ab030c1e380210a7a150402a818b03d613b427a817f092612c424f8163166107ae061853d0a8207cc27684f50962127c0b182bd03f207ac5db8c63179107e60618cd518c633820f5c0c300520af4010853d0a8213d40bf84ed092612c424f8163056207ac27d857d1846) (ReplayFast.packedGroup 6 0x21ac8be8069108a246c50441db806e1e4c05581b90c9e13042e985d50d8e49c406181db0256493c8e741dba2e200dc0dc80ab0f2606bc3b285d30baa193c26080ed14f64aa486b833f1cc2097412888731de2103c77941d7908a28220dcc793006e02ac0d785d3216e06e407b86ab015600dc0dc88670df2206a0dcc037015606bc3c9865f216e1b1c9388baf0df20c8481a91ec835f17543638793075e2cc2055c037178a00dc62780370d8e1e4c1d785d118aa2f2a01bc037015606bc03981b90f321f8c4fa83ab0fda48820dcc1af01564a0c2e388bb006e27d43cd92211b6a0b841cc8a0f040e13d427b820d088e06e48d385910b3621ac312888a837313dc112922106f62bd41cb81d70f021e6c6da82cd05c60eac24f852d0682234c43d8879013e22c486c81db1e46083c4bb89df0372272a103c0ab141e06bc2e3806b040d08363cd928300e640f430b88a0840f249c50986ad139d076e49a8923162a24520ebc93313162774520841d13e106be01b807313ea1e6c9108db5044a15f408691f905c20e6410681d712be3e0493880ed12da06bc467841112d1075e6e3824118aa0432055c79310fa02aa0d6c5010a4d02ae4fa8037835a00dc0ed8207088e118411d865325060a8c4dd91cf22e2303c8ad87090b1e30cc1bd81d7015508ee0ed83b3069e00dc3c681ad05462c244dd91cf22e20bbc4c78ef5001e18f477a80110c1a45c459b82db04750bbe93881f90e12309a103c3b303b60d3c01b878d040e0a8c81e915b22e226ea103c78d12b61c040b641db806e076c103864f054626ec17783b10ab9081e10381db006e1e341518b091376183430583b122e229cc59242078df200dc354807303b6118422381ad1612183430582a30d8210dc4dd83b1239e03245d28b59115e309c2b8800f002e49c477a82cb25ce0bf408e848509b6283c3c481d713a62a1c36a41db866645c44de4037835a0ecc01b81db0efa081c223846110ca14842a681d710f632e41c1874712ee1a944ef42078766076c1a780370cfa151c3cc870102da171c15192d7138e25d44da8207131919f61d981db069e00dc0d685210cfa45c446192252372499407b48c3a2e2230c32e467d85460ecc33e48c3967a263c4ae913c8cfb4b5c4e3833512e914860ed8037118602aa0edc037035a076c2238461048f0ecc65a8a0883b700dc0d683b3048e13940ed4247866645c401b81ad0766091a199c7930e02473c31491e9133246948298c9f181d091e151896125ad00de01b8547137905b6290865c806f00dc1d9834f02da0dec10c81ad048e0a8c4dd91cf019245c419984f70cc6456c95280c914a219f497390df131d19f610c80ed24f207b479946638ad215ac9268663080e0a12123c219054626ec06491711dde0ccc07c82471fed1486364859911d900de3c98073054626ec8e780c922e20ccc01b9193227a3134973433398aa0c9e10c91cf019245c49268663080e309a123d1b9048d08364b38adb18c62a4a0b6c16d035b0ccc193892082db06b403982a30a4211842a38799138e247c4da8661041a05b2290c1ad1e2202aa0d6c521199e1e4c23081ad00e640f43f186610c2e1be42f98b1a8a4308641d98ccf08c2148428b81d312ce03e407b80c5245a1004497834f0cf924be23087c90f3201cc81e87f1191a1982055c92f147227640558235046e45c44e14ccf9e22283a1c1c98b07062902662c2ef0dde30ca661c709186532fe34f8ae89187230c51d477d8f061df452049d393a6245265dc37f13c532e649a8383122932d650a838312f92ce67fd8e6708363f9a422c9f50666249a12bc4150832398a126c113091d06760ce8844849702ec126825704962ce260ac6b50136211203cc3ad00f1093605d8b49049a3052464c4f50da22322657c6cb0b8931f690e8c7c8d87231c0c2469f8d3e1b0c4524ca9846a0904653c0bb03f928264fa81d7141d076e50a892713ea25f40ed8a0897bf15bc1f64ab581de28c45ef476f8062467c55a801880f301e43b78184994b16543594aef83462bba651c4c70d65234e434886b01e6011408d88c111a51b3636685c49943144424f848c990718a45d747d580e21f546418184993f1b043884c8d985a15723c7c58d0f1d256672f89589917397c1904c87881639fa4d1c9a309e9320e03788c718fb1dbc1cf4c77813206149384c6f8e1e3e0a634ceef0d55318e02e919e98a701340258f4a98a317f402a4c4f867e188a626c6e70f264a7c388855d0bfa31b2350cc491cc9188e3c9803714a2196c37d86230d410fa61b68b44804300841f4804e98331b440af8321059e186249ecc19127a08ca624c4132091294e2b48a52988b2bac2984c43875e057c368804f06de0152374c3af02be1ba441d4997932e2fba1b0c36105fe0bf41b5853e86c321341b0853f05f530ee10f8bf322c530e604c82850506067431490fc986b4934140491d89fa2472619c78d0e89091e30d82350176086477782468d071a0c17b4c318c16147c31284f2979b182c3069027179930b639885f10c2d20f63c6883c9843103494a4c1d8d960c7a60bc6cb23c9304e2c68616911b07d4842829e909b0264426462d8f2e0b8487290d50716223400781e722da18b2607c285244e16e4926429b87620a7c14d92390ab9302604c8284956708640df80a90912))) (q (q (ReplayFast.packedGroup 6 0x195c32780550156473c064853f1b7602443b940ab846a02ec10f91d9018e02ac8f341f9846a02ec10f861b18dd06be0b6815b018600dc10f9225225a003400980c7239e479c059866322b5043601b8785021905b60618037043e07e40b690a7035e07f4528815321f60b6c18f41fd818600dc10f81d7239e18a406491e721be212c01d820683af0904529823e82db00dc19e832503f200dc061816d239e151c06491e72322111c2be81d7161207f2103c663016507f64fa8a09142a091c1bf80a904e2278a0ebc629239e075c62a899d115d05b60fc8235017600dc10f80c317ca08fc434800d1d7e05b20fcd17103f21f3477d41f98186257c8b882e102db488477d415b806e087c0ad81f90ba605b4314864f1f0505b6061803703f205b48e780c9189a479a0b6c1f90ba617540ad823501761e4c0618037111e05b4373805515ba07ac8b184eb043e476406386ff0c6a081a0fcc0c3006e05b48538623035f46a40d741d7848a0c9c932403fa1c24394435803e8373092412f825d1b8506be4358ef5007f00fc8b140c3806e087c037807103721e3406181af1626320c09585b9244a473c0648bcd0d6a197c61c8157250505b61a58036818706e43c6803703ae05b45898c830cc2196c306860b14e6030c0fc80550e6238d20fcc7610d9607e20ebcfd5161106e601b807100de087c0d781d7037204ac9419225239e032461c86b48373030c0d78b13006e01c403781b902a607f48e780c90e1e02646308079118e069c613811514a20c7a0fec03702fe06e40a9821f00de01c40d78b13190626c40fe80ed01d21f5463085330a5907f60dc81af0186476c2b780370ad2305c0a9821f00de01c458981fd0d6a260c08a880c83fb476c36781db818a4a220dcc1af006e05d40dc41d7835e320c589803700e201bc3c981d70ba604ac912888f239e1c3c26085fd1871075e3c981af162600dc330865b18aa44f48ed8157239d06e6589803700e201bc122823f0ade473c61c870e835f030c3e6810c82db056c01b807100de030c3e6816d0d9203b4074910d1faa08cc3b88a510ad647745338e6115de06120adc03718b604368b88efa81d7026c20040c3831200de0398036815700343e286fe806f00dc0618461047501a637f8242806f030c230806901561e3401b83af01d613d4368815f00aa10dc5ed870703822ad2075c0ab0f1a00dc986803700d203ac061845f08c221ac08682cd03ae194c2e3844701561e3438b83af0c6e08c45dc8bc90f9e01546458819035e1cb427b8c1110ca1a9c2498589045e1f743ed889d112a1a6c34e85650d6e182421289d50789043607580ab0f1a01a401b865b12be183430586cb12b20c82075c0ab00d200dc1d780eb0a8e145428f810d175e26bc27987530c310436230878d0cc2197c8298c310b1503ae03980c300d200dc05592710f1a03ac086865b250604ac8e78bb9086e0a12086cd65006600d43c683af179a182c53981fd0e623032075c0c308be01a401b80ab021a1e341d7865b0c1a2f3430586cb0371030e034803701561e341d780730cc2197c82992830d96162a055c073015600dc0618657261a02ac03480c32506208432b8461006e0ebc07580e721c203bc0ed915b0b1e056c8e7823918da0c0c1b0415b815601a4061803708c2195c410928301d643840ed915b0b1e0ebc8ec800d02b61dac31a8ebf1819076e1d784f50da2057c02a87cf17b6142438a41d78b362322075c0690186111c23080eb10d6117c01b81db17721f3c0eb42cda506100c1ff8013225e11fa0edd21b134506be434886b075e122489789a2818702ac03492831826228405580692506304c3f180eb01ee438401b80c322e23bbc8ad82790b1e00e40d7837b181906be034823103b5030e034823101564a0c60987e30f4e03ac07b8867006e0ebc30d876b23b20c8c3e782c30546246c0d780c313fd0a8e05380a9003103ae0558069006e03ac22f8461021b385c4d140eba4e200dc1d7810d006203ac8cf80b303820ac2086c10d015601a4941927114f6006c56d84031ce1043605580690f1d02ae4d8810d015608ee22f921b00d2268c01b41d7942a27d465d81d6841b129461440ab821a01a405589b10cba47e407b8a13142a283c4fa833512fa315463441db941e06be78889f4821b01a405589b1006e257c60c84f4815726c403480370156111c22f81af1aca486c01a803303b604340eb837b09ea13dc6958c0c83b749c403480e901e200dc32a8c5523b6473c4cc8285188613d20d7c037035e1b3c0dcc01b0b8906be055806908be26c401b92e9134502ae32e8c550155030e78891cc815719743ab89b1006e49c405580c323b635948e7899900620a14953929a818719747ea8f610e52006c56d40aba3f226c41bd801b15b61ca40eb406980e600dc36383af00d207fc05585d30baa26b2034c0ab0ba6175401b86c70f2606e4230864f0982076c56e80c300d2473c06485fd18da081a034c037015606e432781db00d206bc23087930ba617542608add075e476400680c702b643941038bdb0c6a1bbc6064207a5ce14b20d7c7930ba61b1c2ea80c3098229bc1d78c07035e090c8e785fd18da2f520d7c219075e004c063815b156603ca034c1db03721e4c01b80ab035e1d942ea85d30c9e11842238a6f0d8e030c37c83210736) (ReplayFast.packedGroup 6 0x1e4a459c3af1165213e30588de8d9b02fc427462f8c5e1b323b7c38f13090eb61d6876e8ceb1e5c33a415782ae221a3c9c793193d22ce3c68bcc9143087c60a488f885624f2032c58f00c9025604a8c769117227434b487d877e266c1de4879853e255c0f791328dc317d437091fc90e71f8c0d2852090cb49f4058839505951ca61b680548083004402089d0861b0ebc18685d086f341440c187288533232c14c81ef06f11e7e2ac879e869b00441a641fd899a132c0fe484fa30e0ea2425c1890bf10eee1dd879e8efb29348de877d243615a47b748459c1e094c7b2482784a609246dc481981ce49ea40bc72b0e6a150222bc13f02ba19fa06fc0df1b05095612a826d1b99114e484845708a6241a406c26d04c236da3f1d1bd00a6060a3edcb4509e11e9e0658cca8efb46f490d88cb20f20a623b5c1ef03ce07523abd17920e51ca6740823f1b8e017c22240d3819e034a106ce81041a303237dc1110a851b361f186cc8807326c201469f8a62325c341c18116591a067d684111cad19fe0e281bd009d198e54f834e86e701b447042a19b5626e41b983710d0230ba123c24706e24484150465f8822106c81545d9846a02ec0e481c10dfe07240e085d88c9f42948b48ee5092a3b4a1b6c5fd06da2cac2a1462592ae4b82227cb7b170e3c9473c4425882a102c7f2432791e6028c4c342bd8bd2179c7b9415b961a037c0708d8e82771e34227865e825f056c15e812f027613f419387a6857b056c3ae8327006e1b3a125c0950cfd08c615e872882b710940ad82310d3e056c212824b223a1e6411887db0c4a1bec363893a8c4b165430b8625127508c611887da82b7092c33184250f32192c88e815b0ba61b9c327858d0ef9198e0ad823184964474118464f875e24ea212c4250a9e092a212c24b0f321fc2125c24b1bd209a4128826b1b91100e217804e863b0db43b542c5834a149a14dc97d0702278a125c7e30496206c0fa83af0ba607940f6839b17d61e4c363831d0baa00dc162929522b2189433187570cbd092e12583b107561e9a125c7e3006e100c327824b084a0a6c97044258fc6100c327855d0dce109437787930d051e2633190d288071f8c201864b0baa174c3c986e70efb07ac3c444038fc61e4c3f8424b8fc600dc40e86ef101a194c40b81b908720b54125870b0efa09446cf8dc10806373240bd0e1037120363f187930dce0adc3f887898ba2304a341c68321ca10e40088b328d071a0c3c447e38fb6249c509833109ea0e6c4e747db9bd2056e3ed865302b61d1c01b88ea8a9b02742a647db9bd2056c12547d5a53e3144636424b806e1c2c1258d8c82b743840ad47cf896614c23e6c20511b51f2e25984b105fd1e9e01b92e08f1f14f4056478985ee317417f477d84a209a46e2477384ba09a46dc42878b060a1c1e4476d83522c7a27ec629248d0df627e891d12aa0df44a2476b8bfa1c523b2c1cf01611d7e01b84648eaf11142324751a40e0f120fec1fd009d06e60ad81b91b611d1e88d89be8e6311542ba4729a41a15d2392c5b912911a76961912c854307bc15041a786d6069a34bc69d0abe1a5a388cfdb1bce099c78a470f81924bd2386c4b10a61140e02781130a05068e20b8fec81d7068c075445f83da117a0e1c1cb0386013a2fcc07b006e17e2382c5f3193514460d185108e0300dc4a68ec68dfb071c0df804e865b0ce419689dc8dcb00b48cc41159e3224c2088c1110229121624286148dab00dc29f86148d9f227c84492e08d971db43af86fa8d6f32ac22246ab9426173c50846a596e622cc209841b1d99143e5c48573117907f628781fc880b198c20245fb8bee17ec0f986468cfb1e2c37d46638bee2d82324c0730c7b4744763463589fe122a315d1210e4918961d786c70ba117e62fc807a8c1f147c30745f9898a28440da86488b8b32d44fa459b958229241558a948b1310ac52e92e88afb4964588454d902e14222a3c1a500a514fe039858a8a07140c2474521a37a449c0c1451f8ade15ac2ed405180a23b1a284c053034a2a92279c6e50dda174447744db8b1a176c2b789e4866b0cd44f244c5a5aa26ea260c2b70c2912266558442890b165439a8ba889072c4c02d8ae101920a72230c03700e647e4970445f83ca0752212c7930e21107601b89a4876f00b41db440389362a5a1e5c49b226d09c64a58270848f1c3412343c5841224e20dbc62b036d0336066870487830ec4387438382a60f021bfc02f0ea10d8e27f84a70ad6101400b856d091d0d8611a8ca686830ec429f4313875e0c4a127c02b049d0cd62f784c486670d4c44143278f36432217dc2fb06c60bfa191c7a110460f22190c7cb0bb90c0e5be860885df379c12f8f14859b1e4c3258c20859313d42418c28850f209c3044115822a013a138c0bb04a62d22125cde5083637aa123c2c906e508ee14380130df9081e1038d93081e3662103c41b082238220fec1130b4d07e68c880c5018e2fcc3ae41af8c1a1e348bf9027109d03c607880e9009d05b61e58054821b147451940c394820dfc4f840ab870217e201fc97d142a283c85489f4806f00dc10f80c302da02ac01f824b021a16e40d790fb03f218d443441f9911e087c37f870f0485056e0dc8db304a63bb2055c16d02b6030c01b821f021a08d42dc9085017606bc188928303f2)) (q (ReplayFast.packedGroup 6 0x51c350403f840e232a00dc0370036316c7b4401b816a062401b8051223a1d5405a8189006e177c3558051223a138400d817f00e201bc01f899300f2031404a8a6d221a23b4327856d14621232062c0510036264c04f80b502ea01c410f829b00a2006c0798992812b28ac4f389f913020a5c5124051816a006c0ba8189007e13b402887011b5214c2028c071043e0144064899101ea2b8449481ec80a32c4c0378c6100a2091482885710b82054426b4051962600fc10f883b018a044445083ea803702d40c480eb255229b400d8c5b0d961c049548071046610a42b4916f23b6055c8e8401b816a03ac0c480370036447404a8b1300a1006e05a8175031200fc27681731626006a0b9c0b501d205d40c4803f0e020eac6d48c610a55054601f821f18c20932075c0b5031200dc07585df0f6a1c045898151237103ae05a80e902ea01c403780eb18b61c045898079034205460ab80f1806e1922075c0b5031205443648b13012b00dc01f80ed245a062488e88e302ea01c403780f1033a03ac0398ec723a20254613847a82a302d40a883ab16261c020a8c0b5007e13b40ba81890d92006e07880e9007e067463081a1003603163a9883a816b087c06280b502a203ec0f4886706960a520a8c0b509d6031410f817302a200ec4a990df21c210a43658569032205c44cb4191806e458c68f8f41012620620a8c173018a039c05a8c5b09d6138c10f803704e205440b8926508c607e40c84151843e458c87d8151244a1c02138c173214d07e69308093100a11120b9c34b016b087c05a81f90a9e02d4062817304e200ec01f821f17f227aa14ac75d00722fba0b9c295016b031410f817702e607a405a803b17dd02d610f81730c3602d40f480370bbe06044af906d17c905f601b85de82e703140b990df067a0d1c2b49265048a1c020b9c347006e03140738177013e00fc10f91f30c0214f45ed833d24ca05f42ac80730e023b1c839850b02e505f601b84630e020de4283817c842700e45fc41f1a6262622079c03f23e5031610f80f3018e03144358213187505ce0b9863e83b71cdc396863e82e70dbc3ea41398cf615e42c0901e82370e6c44384ec81cb33d426b403f82e6027c08d806f007e04e42578175118e2d4c15182d701c905ce01f84af043e00dc28d8173254e1f2407c84511b3a031429284010c2a39c20b9c11b02ea03a401f8037118e06141e0813d87563b1a08dc03f109a029c0548139006e10d468f8347038207c2072c49f023500fe0ed80e500e201bc01f8153043e0ebc29e8a310031039609e8a01007f076c01f80e500e201bc10f817301220eb40a782fa82e705cc01f831b060a120c380431b831200fa17dc1a124790b0e33d81a7834e407c2c0901c834f15e42bd9020828f246c89985c4807f076c0b9813d007e4994518914909ce087c3e5803b12a608cc0a382f90ada02441658dab06ee14b201fc21f068e23641a38037007e069c1d88ec6834f076c01d8177043e2fba01fc1db01ce0d1c192813d09d2139c0b9809f095e087c3008187034e1ac401f41a78e02027c30080e7006e0bf4665837919c600dc0d3863c82e704f410f817303b60b0c03883ab02ea2fba0b9c17303b6027c16180e505f645bc38042fb895e1804038806f006e13a40c285df05f644f436442fb8ae20bec3588c7c858705cc0ed821f006e1d748b184e702a20b0c01d8147012601cc11985691e8220648c842c382e613a414ac0370bbe429a0b9c173019200dc1a38ec682e7076c04f84af043e0a540b9807105c20a6e3008bee852b12bc0ed809f043e13741708601006e139c2748177030e177c07d895f1afa0a6c14a8365224e206214dc03709d2177c4af84af03b6027c300926683b70a6c3cf81db01920c1401b8ec6853700dc8f3817502fe01c40ed879f043e0a6c1d78c61060a0c6c53682f905861ad403987571d8d0c6e0ed879f0f950a6e01b91e700e2076c037807902ea1e7c18281a1133d09fe14d8a1483db0c6c18f85c11f05076e13f83ab109a01c403781ed0f3e12bc01b84e902ea06142ef83c101e236d43ac81db047e27342ef86ab0e9109fe42681ed006e05d40f8c3c11d8d07b627381ed03e207bc13f886922563184296427f90d207b40f881ef006e087c9538c6108c61374037827f237a3b1a3cfc18910991a863508e368cbf161c3d5436b8826197c80741a782220dac0d3879f0df52136273821f10291e7e28c879e902b00dc40a80f68d6b0ebc35a8111034d09fe0f881ef04fe21340298bdf0305069e04c81a691b70eac43490c317c9205640a80f291b300dc05a8ec68f8700dc3e14213806e0d1c3aa91e683432b8489e8483078215bc604419d83420672108c2110425095e1088257041623fa3e6c2030f99095e108821312a1068e12b81a286834b848bc83408347068c73448d39ef6020473b48cf919e3faa406c80d2001233e80f8fa11ef22bdc80e48cb9c0237ec2098d90919328dc51e8931150a276a461c0b1039223f2459c60d0c1632bc4594213842623623b9c8e511ee1dcc46b48bb8a4e325c64984c919411dce40188f286fb27244ba89b70156270a177c5951945078e62a86170be6484490981e316050a463b982ee81af0a4406b437386e60df2388c711117638341328db8917709bc1318f3489e713cc63c47938baa) (q (ReplayFast.packedGroup 6 0x4592020c2fb1f8201040028e56808301047c6803b21ca09ac7df430f806e1d9217dc0411f1a3f541348de280830bec0208fbf196e0c3c01b8334861f0bec8d48e5703063ed488684171f4901061708f9705ce3aec17d85c72352395c0d9830f12fa3e940208e430e0a1a02020cfa51cae212c65b8041082e3ed2187cb4f05f70bec72b80051f810c3627f8052860b164c90c42fb85f643847df42fb909609b46f1407982da01e212ac2550dad0b963c8878d113d0b8e285858a85af4a1c1a987eb10260e1a164c405002e169a162c7e7101d0abe0758bf08553148c4fd42a3828213da14ec7590aed0a6e817834e85331cdc39684c70e610a5e60e8245025d0a562da89f684ff38041298f5684e33acc2078eae821304245ed424d8bf2429a123c79b232508e63c6858f0e56182c32589a90e6107be1068035209d056e00d88d480cf019c47582b3055e284440e89f480cf010c8d4859905ce0b3c0c180671faa08cc006850b048e08e483981ef0ed60dc413f815b11d5091e1d8858b0b320d62021c59900860d644ab40438b323bd401a8043048e0b8416a8393025e299414c42479dea010c01a8247025e2c8444f42478b320b3c0338246847318a430842318cd2040c593417782ee236a115c7810ef6290210fc5f901ed03ee00d85f901f5083600d85f883e31b143fe41518b3603a408f815083db16dc24441e9806e4b9203bc5f9003601da0b9c07302e5078e37a81c78cae177a0dfc54f035f1d7c66540658dde0192033c5f51dea003c6138b6d0b320b3c1d8803700ce2a24314879322b621e4609418380ce0ec41d592e080cf019c0c0c65309b50056008801500ed019e8fa80668287492c7a64069a37e4b82033c0410de2019c2ca806913f61ac439a872b068e13b444f864d0c1605b2034c04100ce11b433786550b2a0ba462a861708ca422c2e891bd0266257a033c04105ca0b4c0339105113e1934427887925c1019e02082e50ab21bc42ca82d3220a1854337864d0d66315430b81e3211641fc2e883110c49010602080b10a9e119403382e1038e0e741c881bf18aa22bc8de806912bd019e0208067028646a4606895e8287010405880670a9e11b494b864d0caa11948d482fd122e050c91d836d1766490a022c183088a07bc0f381f50db61cf2020c54f16c6193432a81af00ce1194020818105c201140f481ed067a0cec19f8bcf062211fc164928f0ba2015438a80d306d20e4411541ed88ca0de40fc842f0fc646f42908b5507220e2c86381870dd608aa0f4cd7d01ea0d1482884d116aa0cf419d8b6f009d06060d78b630a9e11943268655030216641678ef5001a142c2e880550c2e355c43981d706764b820c0c54f08ca06bc0338c0d06f210bc17e8b630caa19345458235088e1c140c381e90ad24b1412082c7019a46f418c81f1168a4a5c0c087730e16028c9648df48083193432a859714ea4434006850b0ba201545218c2d1aae1c2438181ed0081078e27284e7069d06be0d782e112bd06be5b1854f12be16641068347069213d43268a7103c618bc0d7420d88ca490c97042078c5e2b720f8c34f07d20b2a0f4c2fd151607a414e801503e107e612089e9195107c617e8a8b059608c48948c5483db0bf43268655181a0c344598a4283d3422c2e08728830324544c389771006262a099c3110481019e5b182d105c61954326854f0302119403391bd0266069e1a492e080cf1194305860d0c9a1b840d3924300ce355c52f41818a9e19340c084b314e21f3c2778527084204c409f850501a6300c33f4143a37a4b82099c18105ce0b4417184f709ea04cc0a184a50eae07a4106861883d30b9c171834f2422257c0f2877d0db632a20d3c465034e21cc97a41a788ca1114439850882e71d5c970405180a2069c58c8051043200dc05480e7014e05cc19d905517b6101c90e8ec7047222420b9c05100360d3c0d39105014e039c0548172834f014410c839700360d3c3e180a901ce029c82a86fc80a3014419d81e9044a07e40d383c30eb6205400d803b01662fbc0498161006e134440c405183f207a40d3910d059e00dc23181ed00a2223c4398ec680a321a402841ed81de07b20f4c1f1034e006c0f4834e83f3069c88281a700360d3c0f4822703db00dc0398ec7173a1f0a0f4cc0d0e01069e170895f0036069c1cc834f00e607b20d3c1e905c2069c0f8c225067606d4063823f12bd069e01b83bb073e03c41b380370036069c1a741e985c207a40da81f0818f031c57641f1806e13120f4c22700360d3c1cf80f106ca07a45ed87c283db0c4439941e9861e257a0d3c073175a267a0d0c1a72042404476a8fa31ef617b4199419d93fe3c2451b4191844e032c22e80fa82ef1d8c57291d082e7006c3ba8a8e82af181c49b415183e225ea0a3d10509ed04462668b8081f3103418e805481d3006c01b8fd2818b362c0028de0816b153c038cc450a51006e00d80bb046a0eac380406f8bbe147c2c689fd0c1e1b042c5401b803602d45a980b502fe087c0628037016a01bc00d80710a660e5c3aa80f8818b02d407486c3003502d600d80c5026e02d410f834711b2031608880c50036029c05481371a3d044606280e7003605dc54740f3a6020b12075c75b0ec61d12062c01b006e1e9c97340b58eba464204ac827055101e62dd83ec80a3) (ReplayFast.packedGroup 6 0x180c059897d04f2024406b816901a60ba47e840d7842643fc07440d381da37fc08f8169119e0b3c7e840c38076074c8a980b301da039c0488dff00e641cc1768ed3018605a41708fd08187006c01b8114815f001c209840f1dfa1edc48040078c06001c73f836b04ae001c73f860306d612bc916825f1c0d001e05781631dfa403c126902502163b6c016854f018606a40698f3117421f643ef87a30f7e4c7c0928121205a124c24b800701fe40a44ca86791aa6147428088bb0986408c1ed841f037d034e0d4801b02c6403c01d8b971efe034c81684b1172e3dfc2f4854f201e042c76d802d0b06180c0df846d0c6e189c06b9029092e041409187bb112a182438b8d2f1925035e2ce84b10cf204b432d40d383a63fd40d4810b1db600b42c18d4109361c8457b8c671f5240a40df81190d0a127c069811081870d64057c145015e02c205bc7410e1902be77e900f039206a40a2824d204a042c76d802d0b063504301854f01c640b425880571c0e040424b8293205219e40578f3117421f643ef87a30f7e02dc278848d0de203fc7eb8169024102de8168d41204a015c70380af1e6207d405b84b10a9e074c7fa84c30992408c02682631fae1bc41ef83db217a16b420f84271eb611a42ec8849108e035c1239193116221dc15082110f1a1b742a480c313fd02be25886790392350401d80ae8203350481280571c0e12c42a781a909de040454784cd20520414372410183ea12c4812854f1a8227cc7eb8263118600ec79840e39dfa403c12690250a9e074c7fa81a9028a042c76d802d0b06027c6a08d3f1a86126c3908c67079640a47d4849f02321a1424781110a3a02dc488896b15fa082c2a480e310ee059437281010f5d051677e900f049a40940858edb01de039c0a282939a82124c24d8497205a40a433c82ad0a05051612690251dfa403c085814485070a04298852909ee32243c5873315d50a06258870d0e6e1cb46448054828b40940768e07028a097c79841459db640940768e070b0600b41e482691fae20a444e80ed1a82180c17482e100a240b47fa86d30e421a5a085cd410072073c14081450213042c08491868503073c01c8d4102e1095e8868f30849b111c4b881cd23e612bc4b841118392044454740af815e230c0468110849730fc0ef4213803600dc94041cd839a106464341cd839a3a1209ec13d0425091638086ce84770a4c11d40cf819e458209cc6030271084612b85450421082610487cc81af017c06b42279b7e026601b809883f7116c3138799087a110c0fd80cf09f6101424f84cb16b5058633081830cb5046e18a811a81ef0a04142888d0495026607b82270132153c1a540f7841a026407b90c300e618541d8801b0bea10744f28161002649546138709176e09320b0c615013210742fa89e5019201cc14f801b049a026403983b105c503de04c80c900e60a7c07b8615041a0e4c1c880ef018e31cc12240f78c2a083404c83b10036186c07b900d00e622bc3848161168a0a6a0b0c615041a03dc457870901320324039829f23520ec400d8161049909168d488af0e1203bc064801b052609145e18313031a13d43748c430e760c2a0b0c55d2071026630a81610bea0a0c04c902f23f905863a18393003617d494e828323fa2bcc370839902c2089c1cd914d0ef10e6e94e87430722006c259847309ea166436a86eb05fd0e6694e85f505061b54269824b044a3b1a1c9c01b0c2a4a742918525191214fa1c8c59508e50dde37c890a86e3165c5c1421f8036087a1b7c4610c850db692185c324b10da61d084ff0ae61b8c247919502250d9621581be85f7164c573407ba1fe03c200ac0151b5e01ec1368ee880f70bec717807b1dd625041b242fb85f63ba400a826d1b5d0bee17d90e11d310bee00a825f1b5d01ee00a8daf04a609b41348e9f1dd23b0403bc5b905f500560378e99002a0984774406f806a01cc2fc83350d3201da02dc05b00ed005653d8ed7002a3b8c6028415082e10247758e2f1dbe17cc523850502f601ba00ac0150bbe08340ad807a802b194c7758a7b002a0c741b28e2e802b083474f801504923a6401a84fd041a298403d436780623bfa1b2c41b1dad0d862f984ff1712270400b848f0b4e15b439c865520b10c3e0268a5724e5081e4958c8f088a1d841f741cd8826409202cc20702d9015e03a81cd00ae016454742ad8cf204420abc2ad02ad04f61d8830f02790d6600d80b0869b006c0a2c4b3028908e60498588821b148c086421d8b2a08e440b41bb82fe0d3403a84f725fa016402b821d0375084e08781cf04250bc624f82f08697032407d434580760bfa188d01b2042126476a430b80360d3c1d7908316ce0c2a0f5c5870d3504ce00d83110a1604cc1a792652185068e0d18b3881f317f47a081eb15ba03e460e416182c2092a099c7610eb20d84099433580364b843c2864284f71cfc2588a81251e31542f7827b18d5062e17f82f700721d940e7801b13c105ee328858d031611544a785dc82e3006c0bd81710f1d0cce24d86be863f06cc4be4041863e3d0c02082491e190c7e0208f0d063e09847df431f863e0ccc6f1431f94f63e942fc91b9063e395c20d8fc10d02163442585f3182d0c7e18f83338082097c786431f9bc60c7602d803100ed0c6e01b870a842705ec10942fb8df2))))) (q (q (q (ReplayFast.packedGroup 6 0x104003849b00ce19740608195082a3ec20cac6411581030632e8fb3208a2b02042c49f0c6a005c3464049876e2cec10187f325d6063c6e586690206126c01680c106be17a44428049032a16944564049809202143d040c18d7a0e9c0a48103005a202440588070ffe22c40f0889b19923e2c06085a50c72179414786208423063c541835b0746231419b804903c1082e26184c924e63e9a0f9c28d25d507ae3f992ea80f7126c03d41d9971613b20eacf95036639520e6c6692345069e10d81d4832b1f4c45b8f8a82eb16042c38fec82d30654286885f209505460d98025020619a41a98cef025104e657b80d3202101ee2c381030cd22f72033c07b0b320b8447680670c86166403d88ed05c2019c2cc807b11da0b841b781a725c20cd48b2910524220c142da81e51e65048e6fc8def076e375a03dc18305c201ea089c65f11d1037e01b8150808713fc4e082c8800f0b9c003804301be3b9c425826d1b59037e17080df00f7026401b807b0c29037e0c1804305c2019c1b74043800e0b9c021884b1b5a1be42c9915b04a63a72021c2e70df2212c2c985d7006e194c8ad91a90086044c47580df1b4d044e19a870a800f05a420d82e7000e05a408984151c4d044e17382cf000e387c0b483c702260ba400a81230e4204e470e85e915ee0d4c0928493089e203c1c3854f09fe4aba09cc2e7059e001c70f8169078e04e408982e9002a048c390805302ea13fc227417589f200542c0869b1146215c5cc84ff1c5105a688682e702d23b4c425826d1b4905a6173859310961be46d2915b04a63a6a0abd15b0a9904e600382e905ce00541678669000a387a089c00705ce180c88686a4800f4ad4870811300760ba4173801502461c842c082cf000e09c4334813901222e5c86f80b3006e15ac0d48c6d06a24c041c38a3f101e18142e541398cd21c842c081391d9a3a8c8328353024a2cfc44988a30b924b0209cc40f1d4e17a409288930c824b02092c7e70fe619a4004411382262d0c1d0411780764722089c2cf05c204b40898139024a4a8417482e7002a048c39081170bd22bdc1a981571dc210547684157802a16043f2892d0c8a4a8c3fa4117a5423a8c20a8ea882270ba41738015027219a416782e1025a04941f881230e421604192811315ee1a6c5eb88a30fe6215c1b48eab125a1d3c5cc924509f2477c86e90d310de10ac2f187ff1d4a22142d885e082270b9c17482e1024a0b3c096801502ae12540898bd706d23aaa089c2e905ce00540ab84950126048c09281390632338c33492a100761c842c085e906a605a41d084ff0ae643743718b5b091e044c215815d232a045c02780bb0b622f9a0b4c2e905ce005409187210b02153c5fa8365168a3b640b4864f0b52190479d41698b260a5466e415785ce0ba41708123024a0b3c0968139254200542c0844b1d4617a41a9836506d23b2c768861d0b4616a432781458b26337209cc2e705d20b3c09292a11d5e0b840a2815719c604b475085e917b2024c18c813906d23ada09cc2cf05ce2f64174801502461c842c08667145a04e445186370c82221475c85a30b2617ec0f988550ae9055e5ec836903b105169508eaf082a3ad2092c49302460ba4173801505c20b3c096814502d22bdc0928bd71d5a18dc32285fb02ae3aa20b4c2e7059e0ba400a812309260b8409681450e423a8475c85e902d24b0444988970f46227434b86d305ce0b3c2c9830510963ac42ee8da1009a312a0b4cbd90c6e19142fd8eb502af434c671850503e6177a0a2c2cf05c204b424982e905ce005409187210c82049475085e9258204e444c866710563adc42584a11b4222fc757412589261c842c0866915ee1a6c09c88a30bc6215c86984f9173213fc755412385ce0b844258123024a3b1209cc58106061a6a096c5ff0a8e31b2092c26d1b45048e87082e105ce443476182e105ce106c71041158d36462445f41138ace1f5c44e80ff154207aa085c33f103502de2a781d3016d04261b184a707a6003c008850e815f161495f8860800f001c2078413020239d40e680af021241847154109895e2404916821514fa23ec0df856d1b2e3a3c0088e89083e123444084c309921f6473d87a325e10406003840f015e3bf402b80310201015e003840f081602bc77e8057020308b44064057a02a112c076805702ea230a071c0912161035e08492fc8187040c334911e815f001c209840b081e02bc7948e750896405401d80631da6073c3b281090699018e003840f082639d4205901501863fac3018063172e3de406b8fd101c6167408087170c0e0b747d0874b06a6406425482a1252616fc31183b514f104067e88b971ef20ed4080835305ba3e82080d119058a0e12074c5250a3a26e2071c007081e104c73a840b202a030c7f5901f0e42018c06b8fd1172e180c1da80e31bfe05a42a78101124a21f40744101946a2814157846c81d32494963881d11ba055c4b940e39fd62e5c7bc901f0bce038c5c690f11ea9038e3f38893258218dc60540d785d23fac5cb8f79203e034c1678fa081a7040c334867080c7103c2098e75081640540768dff003e039c077801b01863fac01d844b0f8a01cc5ed80d30352029c0ae8953203e04e43908c672032044c248801900c6491c06b81691fa2153c24f87da81a701cc0768dff0076) (ReplayFast.packedGroup 6 0x6a4372849306d23c8201fd10d007e0b84174884b0092019c8028fef0b0633f4003806302060b9c20a841b081e3ff47358ff90076024c6718319168a014405681a903c23b2437240498b260b84174803f00121be4129915b1ea500fe170800700c6002488680490142045c7f5830505c2001c0318009007e44340338175009202847f180bf022e3fac2c98669003e040c16786f902ae3dc42f4808114b2048a05fc2e1007e44346248048816b071c05a40a18936044a024d10d007e00240318067000e0b847f683b7013e3fb40d18669020606a405086a100921c5c0ea4049888e007c797836512de14b47f88fff09f2013496881de807f019c170803f1cd200ec82f82e100ce00fc67b8cfb00c619a40038009003e040c7f68175093601248018115117e0edc59d89ed0eee208c0b381650fe60844975404985c2019c01f90e11cd100fe170800700c619a401f910d001202fc07f811f060a06a402486f90b26160400f81030222456c2ef85a318a600dc093404997360124731412780760654056807f01260af48744111828a00fa05fc03f022203fc0d48063000e002400f810300ce0b8417481270df202fc2db9222817f1fcc6e58301221a007c08181a502fa02fa093c7b9024e124c0f180b4834b2cec73140bf807602b405f807f244a314c3d0411185c22a9c01f80ff0012018c00381a5023e012408841a59676044688681108247456c7a44111a1c2398a01fd10d01fe06a42c080630cd2212c033800705c20ba417381230926126c24c803f08963fa42f48111016a153c37b853100a21e34236411185c23fac73180091fce044417084248247018c003800905c2048c089c113154e0122089c669003e2cec4f6804902c61b4c0fb82f119e101262c08669003e044c19989ed0e3a1c6441180491049044604984ff0d1a10047f1841f009a16a41ee40ff81fe044488680ff02470b847f5811784da0022088d10d00120b842c986f922b6094c7a440ff80c60edc00340d3954e0d94674403f800e0b8424984992542112c7318f711fd2437c5cb81950ad615b4088400984260b84004884b221a37bc1748007059e106c2078d8f1be200ec8e481a902450026109910d000e018c081884b059e0ba4173803f01a62ddc7018dd5005a17a408b840f1c16105420d8e0f1b3603fc09487b90fce1fcc00481e114d503fe701841b1b36124c07f8a5a822f034c0d98d9b221a380c0d4803b0349034e88685810e42034c24d83cb15ee03140d48d890076103c8e48dd081a71c8433481031b9e2bdc1a980d30926296c66c81f31bf613fc6c881a9032214a201fc213221a212c174803f1c06045c20d8d9a822f084c16780c1172e065401b93011add00fe109910d00c6212c033800705d20b9c33485810e42082c451869b0926126c52d844b061a00fc08b80c121be2e5c183856b02231c3c088420b84264434031884b00ce001c3f9885725d60d44060821b1b2231fc1058dfc8437106c2078d9300a60c3427c81df1b29084e88680631096019c00382e105d238646fb8e010436374c10988750f721fcc42b92eb06a2030401f8053061a13e40ef8e1084370ba4033884b1c32001c8868e010936018c1708df706a605449758d990ff200ec3df88750352034c8e48e08842706a40d981951b31082e186803e83ab00b424d8112822f06546e780d3022e37ea0d2d1c9081e382a0cac03b24ad03fe5bb8415081e383c1b48e0a818b00940d9823081832d7c86f406390960b3c060806700c6438406240c181fe030403182cf221a438455b40ff859e0ba40208007003e030407f8721059e0ba402080070936044c2b28ef70da6030403185df0c6e0a1a07fc2cf01820b8407f841b1c9d03fe87080628183018c2e382cf05d201044258067000e0b841928f951bc232c4659801f221a0c1437c8fa31f4e161c24d83c9009a208c3d1819507be130c07f803b03aa03020cac49b0ac616bc2d689ed02261ddc38d888881ff439403140c18936007c2c383c9105a1f047ca909d0dca2c7c7dc80ff02c6127c245848d09e2069428a88550aa6145c01b921106e5018e16782e91096019c00382e10182018c7de8de1221a3e8c020857b093622fc4118857105a1f04414889d032a3ee43d1801f0a9e127c105821301fe123433289ed02261b4c38b84f10a62058c3b642138dca45440d4816300e21bdc2784195803e04140ee909d145a13e40d487170a9e14b2031d10d059e0ba402081950e4203044258067000e0b9c1098ddf195a3e8400f821b0da60144031841b1ca5018e65680410e42160401d8063012602b40d481e118ce3eda10dcef71f41084e16782e90082065439080c11096019c00382e704da37645a380c5042601443698ef6842700ec6ec802d168e01043908581081e376c04980ad035207846338ddc83c3127c1b4419590960b3c1708dd704da3e4a060c2cf00ce03040ca910d1f45065616782e900820304170910d1f1e1c847ce840b1f362adc049803b21be15ac86980b30a3a2852060c007059e0ba4020884b0666208c42b849b00ce19ec17080c1020a199c61186e513da06540b181a903aa1b4c7d9847903ba130c27c84f5032210247d54191807643740498191015906560208667093600b40898721082a3e42060c2cf00ce030424f8fb9082a3eba060c2cf05d2)) (q (ReplayFast.packedGroup 6 0x21c2fc81890d9201bc043c95f011209ac04340898112257c6e48251010d02264af8269010f001c6f4407f813202c2038c49f1179019e17e800705f1018e0258593060a16dc17d85bd1afa03d48ad90511d02195c26791bf01f2157202bccc3153501460f4846c80970ec41d58efa8093153c2588215037e10c402484ed09de35f437786ed0de2056c09788a90ad215bc0b5865a809306fc21883650a9e12c426484d1099e0f8c02489d700963d44377805121a21964236872d0a4e11042ca8d2e80a312c43b389fb1925012e258854f06ca13240df8431099e01244eb83e50866085400d846d14aa1d9c5278c930e7e1d04025812f0d06027c30083050ee1012e00d8c57165a027c0f786008093076c64b40438ed2153c0df843113ed00262dc869c800f4434003804b0086212c033800905f609fa01fd101113d0026003804b00860024033803721c23d3c73b4007809200fc0038009003e018c24d858717c1012e021804b0c6e3852025c049007e018c02585e9024a015a025c00700c600240248581007e1c84021801f221a012c24d80c302c61be418d85de8097001c03180090092160401f8721003e010c2e3866902060c94025830500a206cc63f8413018a07cc24983a506ae01fc026807102c604843dc87bb0f7e1e8c3f98811112a229c6e583890c121a543c185610bca1af444485390a760f8203fd007061a4022038c0070092018c02186f905c201c43f98dcb0602051c1a74071801201340038049007e1c8403181f306a2010c37c8581003e040c4078893071218241d985e3069e0c0483787f90f5a01fc142405180860b9c174800700c600fc02480090b021c8487083050896007c081832517462e7c7368071009a06a41188493089e014473785e7011604840b38165010e224c30440878cd2040c3f987a1010e221412c8dcb01121f442d78f1c8117160433487b90fe609646e58e45060245b2038c04321c200fc02487210b02018c33480070012007c081806705c20b3c174830500e2124c24f80c50d3639cc73688a3009a215c3d081dd09f20fd40298e6e80e31be405a8e710afa1422025c44b000e018c01f80490e42160403382e105d2012c7268c7f082603147bb8f75092613fc02885290a5e1544075829d0591014602186f90b260b8416782e708be1dac0b48187034e0c841a7404ba1c2010e004826d008600fc024804b0e42018c33481d5000d010e028803f0092012c0218063000e01c497587f5112a20443f487210b0207cc0d48195070a3de42f48609055609d2038c051008600fc031835106a603047bc4051a56a010a025c0430076417c021803b0092018c033800705d20b0c028804b00fe01c497587f90f7e1a4c43a407180c60124334803f000e07541c083b680970124003849b007e002400f80630206019c038808b009602843f98dcb25d60c041a980bb06a2030205dcf7d20a23cf2050c8230665022e08187a10f521ee445187f700f501c6026832280a3019c17482c30086018c024800705ce407405092eb0ff201441888071000e002400f80630206019c3d6804b009a3d5c54c900a80e30b9c174806706220124003849300c6028497587f9106e002403f89b3038201c480585a91902220c2f183f707424042038c06705c20b3c04284c920221e54045837500e10146003804900c6010c05092eb0fe6019c01f80510011028601f806300ce0d441a9807181823dea028c03b003e040c3dc8129035206547bd91c90271010e03180490cd200fc0038009003e040c03382e9221a0b0c05080bb036602fc80e804302a204a47bd87b90f460144805804d0b5232045ca8885083e0fdc840901080a3001c01f81b30012007c0318049039a0c04033905101c1010e03380a1000e212c0318009007e012488682e9058602fc05d810305c20b3c173831100a2402c04284c9008639c2028c2c3017602fc18880510932407468d8d170366007c081804d061e1eb43d287a909861fe441887bd0086372c9758c810242405c1f9814d06aa108c0b392ca80a3234c041830d2021010e24983110a9e0364805901d089606cc00f87950086014427881630d3e048461987b908d21e8c4814043a03a153c06c900b0b52112c19f86f70dd62d14038804301e6068411d80e184b63d5a06cc4c903b102fe05d81b30206126c37240bb8cd2007c0818e7709361b941e481d50362208c38f835b03d5028601f80490e42019c174910d0586018c0038117014206cc06282d708260f2c8b48f79061a403a050c7210cd2075473a40858992021202bc89325810126024806705d20284003803f00ae0c7c74840a1807e0ba4033804900ae018c17082cf221a02843538547224d02867c2819917a1015e01d90e500ce0ba4024800904da40da024c2e90012012437c85df221a164c12980bb00ae195c8ad92231eb216d422a841b081e392c7af85050f11015e004825300921be4886859310960ba48ad8845082a3d62024c04911d6028402b807323a2212c17490df01e215a419d824104a9015e01d800905c20b3c096826d00ad028600482e9221a02fc20d826d203d012600482e901ba012405080bf84da3a3a050c00905d2164c37c915b04a6392a024c03b21ca036401d910d0012038400380630206019c17482e70586045c6bb9033203e103c8168093015a) (q (ReplayFast.packedGroup 6 0x77c5da807b0c9a195404d850100aa049426a80cf07cd01ee29b885d03be2ed43fb87bd113a126c0168047174e24648568b9b00f62e4408c849f0992123203cc05900f206045dd4079821e01e40c08d42821f126c06fc1811a2501e620880831a26194c29d853706562da438b85e30c8e0fe4369888b108101665638ac308222b7a007c01d0016037c563805915be165c1b891d707a2003c28c86f280b317cc0878ad702721cbc39c8059092a04ac55e891909fe03fc31383fe80b300a42f98047157201643ee8829096a22fc5658ad90b323d1c02e8078827300a42f98617251e1664565812b008e2ae402c87dd177904ae24d849515c64c5c55e405990ba4c2c02c410f8be6304c2f9872f02f6279206fc54f01be1854039853508da02648e8926b0339037e29a80df141d04363488a3903064a3206fc53b08b6281a06ac0730a7614e429a86130c2e195404d8707028e2864067c45b145d026e29d85370a6a286c22d8a32812f334c5b2408189422ed203fc4a1157901660428abc808b051c02c850515ba14042e1804480b700dc8c585131219011e4748041a15e0f62019cc851a0a05e484d401d803a14d430a8033148e145450740338066005400e86152466006c020804700e6008402d91d1093a2f8c93580de80b714ec29c805b0a6e14d428c8a32808f00cc020800b002a007429a804700fe06bc8de8a37054e270a03fc53b0a72016e22e84d9155d011e07380ef0a76011c428845d1559011e48c8615003614d4023849d2202148c319819c808f126c24a8bf70e7201cc0c38166808348cc5618adf0066006c0058041092a126c55e810f15c5010600a8acd2612210442e88430fc2002c019801b26162af40878ae3005a426c8d48aca8067007430a80b1004314dc29a810c803b007401b80150a6a00840d791bd01624a5c9764021803a116c01b800b0a7614dc29c80b11436286428e84d909be288c50b86911441007600a8acd00421e64039801d0cc22b0c8d493091596210c3f788ab04920a2456a825f02562b62010c015006e14ec29a8a1d11e646f4937401d806e291c28b80b0802b026429a8015003a28dc47982b500fe185488089fe803b417403f4015915e48ec2fa80730a7614dc29c8535140e282c5078a0d01aa116c3cc871320a619b45df400b80162f1c0238d7f01364c0a005c05b1a96011c6bf8abb0016008469a400b819e311c02d8d4b00662de400e80471afe01340f5883902723264040800b012e35ac0828107002a0b6c02041398b3217cc04c81ab197a185a067c0471afe016c6a5803316f22aec1338bfb1af1026e019825f16f1025e0238d7f1576127c0e1405b808e35fc29b84111a4243142cb91d7221a00542498c47245e35ac979824f10b633fc41f8b7503c100ce55d80471afe00cc04b8d7900b6098462340978b6e083432982d908da137c8e3402194c610ac04b809b004206ba019c033188e016e0038cdf00b6094463d4033808e35fc55d80331af216343298ae7049231ea019cd35008e35fc55d8f811a420f6441987a3107e208c1bf80331a9610449848bc704463262019c0471afe2aec7c08d21092614dc29c85350e0a06fc2a781c3085a10bc5648ad11ad604e4067849709ee005401981f083c34c2464c417982f24c22023c04703c6311c0f081ef16f1011e69a81e116f207cc53d8d21008e106c5e341f380de078c62381e116f2016e01a805a808f07845bc8abb0a7614e40768765002a07cc41187a307b6011c43841f3805a160c55d83c9081e124c24b8d4b009635aa0f0c1e3188e07cc5e3803b03fa160c2078d4b03c247220fec1f3178e34848d3826d1af107ce0f18c470836443469041eb8a7614e497841e384be2de40f18bc71fbe106c69041e383c63bf469041e981da0d9a0f1cabb01da103c6a5809323c6071c00a8d6b1742125c3ec885725e507860118abb039e00540e38d6b092e4bcc42e8a44834b4a0c41087230b1e1aec0d2419ba3a20902022cc290089056e0ad867c82ab0d4c00240f58336085c0aa80f502ea10cc10341db83c2006c0ed889e83c31e1400d872683bb00ac84a822e83b71e7460d41d98866017405d40218ab600820a1c14323fd012e025836881ef012c07b41d580960a020e6c04b0505071e02581e08387012c1b04059809601620ddc04b128d06c602581ba834f012c10e4171809605c20d2c04b053101e602580788347012c13d417b809605ea032c04b00c9011602580448343012c461419f80960bba0ccc04b09e5061e02581fc830b012c22b417d80961bea0bac04b080505b60258a8e82d7012c20241698096070a0b3c04b1701059602586d482b7012c242415780960b320a6c04b1699051e025816c8043012c010414580962c8a09cc04b030904b602587ec8253012c5d9412780961bfa092c04b0b75048e025819e8243012c337411f8096196208bc04b0ba10456025858a8227012c0c341118096150a052c04b0149040e025854081ff012c27d40f98096131a07ac04b20cd03ce025842081d7012c20640e18096230206cc04b0561035e02581fe80ab012c02a404f8096013a062c04b1761030e025878d0e0e1152060c04b0ab902fe02580d68177012c10b881e816b234434580a18d72451a04fc5df00dd022e3148e7d0cea0802044c6f922d5021e24f89b880df) (ReplayFast.packedGroup 6 0x153c01484ab09fe4ab4013402f805e00140078bc10016125403c4047800a011c5da8005009e0bb45cd404f801612549858857114600140078bc10b024282023c005001e2f0417680270053103c5d54027800a2e6c25580210a6e14d427f830d0b664c5c4e08b8f05422e4407f83530aaa2a32010c00500162b1c0138029157a008456f849b027a2b8a014c4951dfa2b7a013c005158e003c562800b004e2b7c01e8029157a4c2c42d8857107e228c8f984bd15c63d8c55380e303a62b349849275158500a60028ac7004e2b7c01e84a7079d009e005800f158a00145638027159600a455e804f008e103c56183a10ae6461c038404f881e2b0c27f90dd010a0d72014c02f00f1009e0028ac7001e2b14005803b004e013c55e8029081e2b8c3c38ac2809f011c01d85370a6a103c0ca8ac3012613fc1d080ad21ba06442fb8037019647445258b0f219e0aac55440478352073c0e98ae3154e1c841e58ad3093e16cc0274027800a2b1c005800f158a009c5718029157a011c0d481c90382074c06c8aa70e420f2c56981190752013e2078ac2808f103c561820d0d9900a601d930b10ae103c4518ac31ec6024c8588aa6804f0014563820d0ec900860058005158e00f40108ae3079e14dc8d6859f1596092c03f4021896e23ec0238abc800b00140078ac500422af42098ac30212106c56f402188362cbc56f40058052106c0058059004e00840024047895a3fca010d10d08de14ec8308109094e00845f691b5079a48b41e788811a8615b45ae80110fb212343d18c810992011a002c02700b20014005804f1a764c2c43087e120c244345f688811855013e0138059000a002c49f804f095e14e48da922d11f6358c03d8b64809f443441c88350fc221749858021110241845fb402780b2001400580290b0214dc29c85351a0a020c68686672616218442c885d0fde20c42a781af0856340404b8c59004e014c57f8c85185217a413b85670512168c120402780b234142a7800b0052020c0d7842b085a10bc0028027001e14d428381b707fa013c28c851d134e028c487801b0399013e29c853510a2146c0278b0b1356181c0518b07006e244a027cd011a1a4c2c42b88a310b220c443087c10cce30a402781e501ca12cc2c98be31a26187c36c8ce505c23302027c09718b214e4093804f244a0574689803524e62d42041c0591a0a001429b853509fe153c24f8af8804f016468280050052002c60f80271a1a13fc04180871939020e0058c1f0052001402c8d05004e34348d787dd113a13fc29b85390a6a2c5c3038083161e2bec26c8b00810713fc04d4027804e01e6057930a80b3104c01440058926002c01480590106153c0d780cf000a343424c8be30052153c0d78005001e01e41b2842f085a16840a282bb140632240e684d702b2029404e8184814b07446728c290a6a321451d85370a6a1e2c28e83950222055454640058a9e14dc29a807909fe16cc186842f0a4e14a40029301190a029454681cb06a63392067c41b0051025e29d853912fd020e2a780290e2e124c29c8535037e149c04184ff085a14141fd8a2f0e2e153c2988527037e14d407a80f301f9020e02c802900f3104c20d8d0480b3124c005802900f211bc9509061120246d40848a7d1fbe15b4008848d0992025c0418058812f104c01040838a76220420987d91a8634944828b5c80f300a400584932542418429c8079093230dc8da888114fa3f7c6b184130fb2025c69d87a3127e01ee9398d2880f323ec5fb405988262fb2014c00f0052346c02c8493001e4a8462091b51fbe35cc1338b7080b3003c0148d1b0a6a153c2578abe8053003c014800b082207dc6a38d670a6e14d42a784ff15a1011e0848d24804330ac0848c36803b32149848d04801f4adc0078adf0042194c00e4021a56e003c56f802117c612cc023401da56e003c56f800b003a2e8c0108be300b2153c25985390a6a00dc04d8327144e28bc28e810d1475003e007841100f1011e2a7846d0036011a03cc01d00b7009456340598caa1ce430a404799120592019c5390a6a07dc9718ac8801f003c56180258a6a1732010d2b7001e0074005805900f201ec01280211a0a126c0238d250a9e00cc06981b30a6e14d45198a270a3625f2019c1bf0866153c29a90ad0e8600dc62a8f4102d20c9a010c00b003a003c95b807b00b214e429a84110042124c24c8d0d0a9e00cc85687430c9a19540d68055099628ba019c00b003a003c95b807b0822008402c81bf0a9e12646868083023a14ec29b85390a6a33940d9803307f2210c3f084b5183e16644be8a33145e1dac26484870d6d00ce00592b7003a003c03d841100b204742f185ed190a026406a859903060bfa010c07b0822020c02c853b0a6e00843ee884107f2178c019402180b201ec03c8411010614ec29b889d0042210c98483f9190a159404c86d903063302010c4110fc200842fa8033896a307c2cc80d480431f843f784110b8e14ec29a8c85004242b401b8bbd1156026c60f828b18b243c45a880dd00b623ca010cc850a6e21740ef8d0d004a339401981b302a2307c4be8c9d2232166401083510c2a185c94586550136045c28b86d1163901ee03c805917462eac03d87dd10824c245c785f501aa22042cc8b8480f7126c0168047174e14dc29c853510ba)))) (q (q (ReplayFast.packedGroup 6 0x14e429a826d1a26163c032854f037e1cb439b8ac91956011200fc0030052005a007c003002e00a4007401d811a023c0dd400f800a128c007801d004e4a4c1eb853b0a6e14d400f843b0bbe030c56881fb1561007e00e800516d6007c66b82e904be30f2013c0050de21bbc66b801f84d22daa00ec01d003e009c00284a30006005c133804b004230ac2078c40804f0014174801d003e00142518003002e09bc0258021199a103c66d401f800a128c0018017009600845ae840f16e1007600b85c70039003e00284a30006007c1ec9069001d007e002858f0b2a005c6b9804b0201003e002859d0b2a000c00f8c41004e003c6a34027802e4c2464a809104ce39245b8401f87b220e43f080050b3a103c0078ba11855003e00284a30006012c00b40038046000400b800515be2af4001856b0b2a2b1420783a11585000e0018ad9002e000455e802315be003c00ec31d00dd003e00284a3002e1bbc1069293034e2b1420783671585000e0028001157a128c0118adf07ae005c29b853500062b5c3779293034e2b142078ac301261cb439b84ff02062b440fd840080070014133826f15960ba45674001802e000401e84bb00090006001800100662f8a000c00f00064bcc43088590f8220c404b8c590a7614e40138d13003a16a40b1800107c1007629d8d13190217e45a8400f80062b7c00b8005092600cc0078105005e327400e804300922d4441c8835003e1f8442e86870abe08bc16e8c1e803b000c2498033001e005c0178c9d020a14ec29c81630036013c60f8053005608bc0ee87d903521e8c4178857003a1a1c929856316a201341f0405395be16142bf80df1a35013e16e8004805f000c0028adf002e124c019800f016e33940828673005e218442c87fb0fc220c415f835106a632144578d1b0092006c5cb8c1f00561614117404995be153c00b80050a72010c5a892731a261bbc7a8404381da47c2019c003002e00b456f400f802e00142d58be28007000c24b849308de003c0178859106200ca007c3d7001e09b40214047836e0724103817501260572021c017000a010c01680488087001429b853515c62ff4032858f0dde153c0df872d0e6e010c58e8ad1036e051a007c00f002e011c0148ae280930b7c569400f802e2b640168b348007000c41187a310ae4bcc01940038a6e14e4007847708ea000c2af83c8808f05fc2fc400f90b220c4007803387b2025c00b80050066011c3779229041a2f4c25c81b0808f005c5fe8ad718e203b46b04033812e07ac5a08033004f48a4002400f90b220c404b81eb000a003c0138b6b24522d02013c00f10b220c404b8005004e2b549148ad6804f003c42c8831012e005c013831d18e1009e04b8017063a009463a840f03d23192012c0270009005e00b854f0049009e3778653034e183a012c04700b614d40518025006e241a012c01708da005c0d7801b004e005c0028025085a0752012c05b004a106c2088027000a351c39f870c808f009c29a89a0808b132c02a4027800a009c39f8b29000a009c2ca804f002e2c7455586550242189c02480470089009e429851b004e00941e3805b0a6a104420d8d47180213fc21f8abe809f06bc00b4027802e014c0d7804f00a6009c002805b004a104420d8d470e7e325c2988059002e2c742ca802108820f8c10340598a6e14d40298ad0804f005c2a78005002e016421784bf0b420514216802680b3005c0d780538a9e005a027c4b90009005e02d802500a6005c55e804f000a2b8c16f8ad3004a14dc29c81070ce611f443087e105e62e84565404f80b60094027805388362b12027c04f157a005e012800500b6005c2088ac2802f17cc5c4801700c1013e02d8025000a125c979885d1052106c56285950e7e10445619059009233e456b40498e7e12c4328864b0dde067a023c5f10e7e12c408f8ca4804b0094002821515bd0106179800480670f640f58b6a805f19cc0838686804f001429b853515a2280c282811e8047085400240218a9e19e439f819918d606b4326811e801f010467c400b80920016002800f0046002c95091b5245a2e145ff8bba80170014011800f01020014011802116fe002c29b802704962e12013d10d001d008e77e800e80434184007401d8126024400e400f8016003c0118d1b004e00bc0e98ce50e4200842a785370a6a28cc28e8a3a805f008c013802f006200ec5a8825f183d00be0118021004e00b45f1800f1a36002c29b802f093e34340ef885b10ae20fc4518f6319ca038c642930923923412017c02706b200842a785290a621c1c013802f0066004c28880b10a7214d407780e1099a28ba019c0b3004d00be01080270a9e003c67181cc8047009c0108023005b00e40e784b302e202fa011c0270042008c014c03101da250a011c0210a9e003c00585390a6a008c0fb8029005a0d9456480330992103c6b340298016008c0fb80210a9e00bc01481c717ed00a624d83330052011c411402f8016008c0fb80210a9e003c017849b06662144411849f008f1e8c0f58b64805f30042078bec805b00842a7800f00162fa46948d31093600a42078d248047008c0168b34804f00145d1802716fe00140078bc1005a002c24d840f175600842a7802903ee2ed2014c5370a6a127c27f8af8804f00140078bc10042011c5c2802f176a) (ReplayFast.packedGroup 6 0x447488283b906f2119a012c163146e23244688a3f00470cec15b4021a4a2190a00cc037142100560a4833b13b5004e0da800d8e4e00dc7b4400b86da1132004cc5b0bf20034004806f0016004c1a490a6802741443cb81d7069249a4290400b8012316c2fc8677068605bc16e90a680130d240048089004208a423685d30baa01440068c5b0bf21e5c00a8019004644b412186c70026002a00cc797077e174c2ea800d011600648de40158ba6175462d85f9002a06e4828808b1d0100568868063025d0026010822903ce02240068c5b0bf21e5c37c83bf00120f5422982910b2607b42ed40098c4e17548468a7f088617cc00a81230dce055c335812f237a0022010c7970df24352006c00d0f2e00843d88021001a1e5c37c911d035e1fc2011c12f221a06e200cd24d0031008662d85f90f2e0d246da911d077e0084321870b20860a446f3826b0c5a3832006c00d00e6185426086eb0229003601b802318b617e43cb8073207a29dc330911d21aa1b9c2e9844d03ca045c148815721ca4434006829680471e5c0d78229220a39f4011865301a207e4037402388ce02640c08c7300e6066c03740219b6a4474235401f8b7216345824019a46a0302005c05f047a002c2224017986a0a12008c00f11c9002e02a8add02d5001600f8019000a1ac435486a3073a008400b8523042e04dc00582f5002221946df803113d5002e00b82e5000a0b4c980833d00321aa400b91010e5a0704089808d00e64b840058a9b1545006600286b10d5e1aa4351839d0042005c8808523003e085c09b8b2d231e1dac0cb87370e5a008c00c8a9b0015008e09b8217231e117c3a68af105ea0b2c315811b00a9008600291010a4629b417982e912a6155c1ce86a90d620b74578876b001a13c439b872d107604a4122401f85520012000c0011521007600087ae803301a444f4011a1f6054c01881a0800b0074008839d0a46007c0028137042e2cb40338af105fe1d340cb852501d200d47ea8019053a2ba402e89f6800b00140a0801d003e148c5c984f6800b007400f8011073a148c22f80670a3a0bfc29289b9221a00840028ae909ed00162928523000900862fc878d197e0abc09784f10c1618343978cf501ca01543148e80803f0074008839d0a46007c2fc80210f1a009417f8525128243942c98023025e0034305864b22120312012c78d073a148c0a0843921f20bdc09785b90046192c075917e803f04dc57892a905fd007600b9101003a050409b82d1003e060c01283770c9601dc53b8662804b007c00b81832202227c4ad92e0803f0e7400b9101003e0abc44f401f803a06f40e2813f0262007a011ccc509ed007e00b9101068200fa00ec011073a005c88085230ed6019c010801d198604ec0d792e1048a438c290401d8042005c39781830c1605ec41e4011802e440444f801d003e00441ce803900ce45ec01d82ff002e4404619860b02f6002a00fc01d073a005c880801f039e019c0e480210046089c93e817280471e341ce801710c60a7466182af01d6035c07b88648043005c01f401f839e00741ce80172202019c17f91a910c62e5c0e48395003e05f4839878d1171007e00b81f50341007600b801d03ea068400e81f5073a148c018803900760e0c606810b089100761ce801f003a00e41a2401d803a007c1ce8523004205b40af81cf0a4a062c03384f10466164c18b88a48043054c05d401f867e0cf429182a3000e0e748808c0d0489007648b8017802e007429280a9014e039c0b6815d00360aea00ec2190036148c2fc8814802f087c00b80c90152264400e927f058e4c0200ed10101e1005e10c80fa802b01cc30685f3029a1b040968660801f235c107800f10f6152a007c6bd066205243c087c70ffe22c48ff86df0611002e039889f05ca0582002c6151912056c27b40038b1e03e42ba40018006000400285b708750006000801700062ae400286ef096202dc0d240038002005c002800b000629a468040038002002c6968ab90006005c00284b1005a0082005c00b0006003c00a806b017a1c4200ac0150046002c56f4015800600140058ad70de200745718015157a19e4251808518d62b0c2078ac4803b0bac00240038006007c0008017003a2ae40c48042803b005c02e8189233d000e0008017003a2d2c5678003198d007600e801f95b200040058b56803b007c007801d04ca2b2a00ec01f001e000400e8265184900760018016801f000400e800f15be002c680401d803a0004002801f008212c40128ab915c6005455e867909922d6c561840f03462b12012c0050962000400b800b00432fa400a8d2900960084692840f1a61007e0008d2d00162b5a00ec0170002007c00e8b5715b22d044368b5d081e46a45b8401d803e005c00e831d0002005c62f8ad518ea08e42078c64803b46a400b400381da0074001401f846a01ba00ac49725f622fa007c005002e00ec25d400381da000c018814f24a6076c0ec81ae8007017403a40018006008c0008017001e343400f8d3b081e359c00a80251922358c984906907b1007e00b800f0002007c61b825f16ca07a4001401f8002003c00183d7002e00ec00f8d3b0a9e005c29d85370a7214d48e48a33143a011c517401f8002003c0118d0d000a103c0d18d66801f008c0078003003e2d4400284a30cf2)) (q (ReplayFast.packedGroup 5 0xf1406d80ab08b221dc345868f0c7619140058000800f0014001800d0036089400383bd1b52004c78c82a7138e173c19c89c913860dec1cb838b12fa26dc1be818f08b2036c3228581016a4802005c0a111a1001e00d8005000600340da8f19000e08d415389c3138e25e400e4007800618dc04f4005800a001c00182b3001a44740da834711ad001e00186370c86006c78c4005801a1e747c480030c6e0034002911d02c617e404f879d045201cc063813300aa0cec882822902ee08fa002c00305660034882911d064a18dc2f5877f0b9e0e5c19d897d11ca080c0b1870b1e1d000e0028a11001a11c40068785124e00343cd8037001201cc00388f714720a9403682c10716271c19689dd103a2594005814902c216e4392827d22ca000c8ce876f0455001e0068785006e001c47982c10021001e006879b006e01cc152806d000e270c160838b136a207435685c702c1001e036800d0f360e344be87850bf200dc004800b000e171c05880a3003d002e006879b006e01cc22387f10cc2002c8b2400780da0ce400687850bf21e6c0048073002a40f43308de7000e456c04a4015801a1e6c01b800900e600541c7818d086e1c2440e8965019a0c54551816103060b4c02b4015801a005451d83290582277a00ac339001a0024006879b006e01cc1c5881d02c2003416080730f360e2c4b29051046a20743bb80370f0a0e344be82090ca6223403e89d9026a3cca002c00d002a25f494b800d002a25f400b801911ea00141928009147a0d1c19d8f891262276c3ce806d0d7a05244668a36800b0c940028a3f001228f43448691145205041a3833b1f120e5c49889db0f3a019c0368149146e0ae40a14019800a28fc0068009147a006c49881b506763e244e289db0f3a08dc3188a37100221fc2404017802a25f44b1800c802b00640d480b1001a00543c2892700320054010800d0f0a17e40d4870b002e06ac00fcd9704d609846c680071b09005e00687850e1617e4004801f014613d400b832504ba0cb440e883b05aa361200bc00d00124a0c00687850bf201cc6c6833b000e005c6c38d84803f003400492831042171c3c2870b041217e43cd807311ee23cc00783390f02239484988f106761b443d9883b056e363402a915b003e1c542c885051fb1005e2dc80170e49008600680d10325007619d89b4802b00644f78015126200740a5800c803b003411088f5146e007486a82e50ea228fa00ec3470019005600c88f5040a27bc0c7800d001217ac3218163067201b42fc8021247e1d1c50f80b913de0e9400a801d1af500864f78643001a01cc223802120e60a7c1399127004a) (q (ReplayFast.packedGroup 1 0xa242f58005001a0acc47985cf05660004472832f001e2a741a3912b116a258c47c887f078a25f2000c77f0676008c160896311f2239c96c897d031e) (ReplayFast.packedGroup 0 0xd0012000c31b80070c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34119 : (runProg 6 (evenMask 217) (s34119,get4 s34119 0) p34119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h84 h86 h88 h90 h100 h102 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u20 := (R (R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s34119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7722,(R u1 Z3 1)⟩,⟨Z758,(R (R Z5370 u22 22) u86 86),Z758,Z758⟩,⟨(R (R Z1919 u97 97) u102 102),Z6163,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2750,Z6846,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5667 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2112,Z6306,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4860 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,Z5854,Z1341,Z1341⟩,⟨(R u110 Z2327 110),Z6535,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3140 63),Z7217,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5081 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1510,Z6032,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7471,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7768,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R (R Z5395 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,Z6196,Z1978,Z1978⟩,⟨Z2829,Z6890,Z2829,Z2829⟩⟩,⟨⟨(R u38 Z256 38),Z3830,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1181,Z5731,Z1181,Z1181⟩,⟨(R u108 Z2164 108),Z6416,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u90 Z2995 90),Z7069,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4939 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,Z5903,Z1392,Z1392⟩,⟨(R u110 Z2387 110),Z6567,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3195,Z7245,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5153 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨Z2593,Z6735,Z2593,Z2593⟩,⟨Z3317,Z7594,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5417 u22 22) u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2027,Z6227,Z2027,Z2027⟩,⟨(R u24 Z2872 24),Z6916,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2182,Z6455,Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z7117,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4989,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1426,Z5967,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6618,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3222 110),Z7330,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z5321 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1655,Z6095,Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6766,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7632,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5611 u36 36) u100 100),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2076,Z6260,Z2076,Z2076⟩,⟨(R Z2910 u88 88),Z6980,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u24 Z372 24),Z4756,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1325 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u108 Z2275 108),Z6492,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3097 u44 44),Z7152,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z562,(R (R Z5018 u36 36) u100 100),Z562,Z562⟩,⟨Z1478,Z6003,Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z6662,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7380,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5352 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1791 u33 33),Z6126,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6816,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3496,Z7687,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7735,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1925 38),Z6168,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2775 u22 22),Z6861,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3771,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨(R Z2130 u97 97),Z6314,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2965,Z7024,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4865 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5858,Z1366,Z1366⟩,⟨(R u110 Z2331 110),Z6543,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3154 127),Z7224,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5085 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6038,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),Z6716,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7575,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7805,(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z5400 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,Z6202,Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z6895,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3849,Z284,Z284⟩,⟨(R u24 Z1190 24),Z5743,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u110 Z2168 110),Z6424,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u90 Z3004 90),Z7075,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4944 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1400,Z5923,Z1400,Z1400⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6579,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R Z3203 u46 46),Z7254,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6068,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,Z7609,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R Z5466 u36 36) u100 100),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u38 Z2032 38),Z6232,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2880,Z6930,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),(R (R Z5775 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2217 108),Z6460,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z7127,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5004,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1433 90),Z5982,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6624,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3235 63),Z7343,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z5326 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6100,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2652,Z6776,Z2652,Z2652⟩,⟨Z3437,Z7640,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,⟨(R u24 (R u20 Z987 20) 24),(R (R Z5616 u36 36) u100 100),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R Z2080 u102 102),Z6267,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2921 49),Z6990,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z386,(R (R Z4788 u22 22) u86 86),Z386,Z386⟩,⟨(R u90 Z1329 90),Z5824,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2284 108),Z6503,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3106,Z7171,Z3106,Z3106⟩⟩,⟨⟨Z579,Z5035,Z579,Z579⟩,⟨Z1483,Z6018,Z1483,Z1483⟩,⟨(R u113 Z2525 113),Z6668,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z7396,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5357 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6135,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),Z6826,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7691,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,Z7746,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),Z6182,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2801 u86 86),Z6872,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5707,Z1167,Z1167⟩,⟨(R Z2135 u97 97),Z6327,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2977,Z7036,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z4888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5864,Z1376,Z1376⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7228,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5137,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),Z6051,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2570 113),Z6721,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),Z7581,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7830,(R u65 Z62 65)⟩,⟨(R u90 Z910 90),(R (R Z5406 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2009,Z6207,Z2009,Z2009⟩,⟨(R u127 Z2850 127),Z6901,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3860,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R (R Z5763 u36 36) u100 100),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6441,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u90 Z3010 90),Z7098,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4949 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1404,Z5955,Z1404,Z1404⟩,⟨(R u110 (R Z2400 u102 102) 110),Z6595,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨Z3212,Z7269,Z3212,Z3212⟩⟩,⟨⟨Z683,Z5190,Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6075,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z975 20) 24),Z5595,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2039,Z6246,Z2039,Z2039⟩,⟨Z2896,Z6961,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R (R Z5779 u36 36) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2224 108),Z6467,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z7131,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5008,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,Z5991,Z1447,Z1447⟩,⟨(R u110 (R u108 Z2492 108) 110),Z6632,(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨(R u63 Z3241 63),Z7351,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z5344 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6106,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R Z2668 u36 36),Z6785,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z178,Z3739,Z178,Z178⟩,⟨(R u20 Z994 20),Z5649,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2084,Z6283,Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z6994,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z397,(R (R Z4793 u22 22) u86 86),Z397,Z397⟩,⟨(R u90 Z1333 90),Z5834,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2291 108),Z6511,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3113 108),Z7178,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z595 108),Z5046,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1494,Z6023,Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6702,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7434,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5361 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6143,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6831,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,Z7703,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3615,Z7756,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z786 79),(R (R Z5391 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1940 38),Z6190,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6883,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z5712 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6347,Z2146,Z2146⟩,⟨(R Z2989 u26 26),Z7052,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4910,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,Z5879,Z1387,Z1387⟩,⟨(R u110 Z2380 110),Z6562,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3182,Z7236,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5149 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1539 90),Z6058,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2574 113),Z6729,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3298 127),Z7588,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R Z5413 u22 22) u86 86),Z960,Z960⟩,⟨Z2019,Z6212,Z2019,Z2019⟩,⟨Z2860,Z6907,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z5767 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2178 108),Z6448,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3023 63),Z7104,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z498,Z4980,Z498,Z498⟩,⟨(R u20 Z1414 20),Z5962,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3217 110),Z7290,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5316 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1644,Z6090,Z1644,Z1644⟩,⟨(R u113 Z2624 113),Z6757,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7621,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z979 20),Z5603,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2055 u36 36),Z6255,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2906,Z6972,Z2906,Z2906⟩⟩,⟨⟨Z353,Z4740,Z353,Z353⟩,⟨(R u90 Z1321 90),(R (R Z5783 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2269 108),Z6486,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3086,Z7139,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5014 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,Z5996,Z1465,Z1465⟩,⟨(R u108 Z2497 108),Z6647,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3249 127),Z7361,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5348 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6118,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2695 u84 84),Z6808,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3759,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5660,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2107 u33 33),Z6290,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2946 113),Z7000,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4798 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1337 90),Z5843,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2295,Z6526,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z7186,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z602,(R (R Z5076 u22 22) u86 86),Z602,Z602⟩,⟨Z1499,Z6027,Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6707,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7450,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5366 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1897 u33 33),Z6148,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2739 113),Z6838,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7711,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7730,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z5371 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6164,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2753,Z6847,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5669 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2113,Z6310,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4861 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5855,Z1343,Z1343⟩,⟨(R u110 Z2328 110),Z6536,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3151 127),Z7219,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,(R (R Z5082 u22 22) u86 86),Z608,Z608⟩,⟨Z1516,Z6034,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7486,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7773,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R (R Z5396 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1984,Z6198,Z1984,Z1984⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3842,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5736,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R u108 Z2165 108),Z6419,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z2998 90),Z7072,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z481,(R (R Z4940 u22 22) u86 86),Z481,Z481⟩,⟨Z1393,Z5907,Z1393,Z1393⟩,⟨(R u110 Z2390 110),Z6568,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3198 u46 46),Z7246,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5154 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6063,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6737,Z2594,Z2594⟩,⟨Z3318,Z7595,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5447,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2028,Z6228,Z2028,Z2028⟩,⟨(R u24 Z2874 24),Z6921,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R (R Z5772 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z6456,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7118,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4991,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1427,Z5968,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3223 110),Z7331,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z5323 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1656 u88 88),Z6096,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,Z7633,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z984 20),(R (R Z5612 u36 36) u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6262,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2911 u88 88),Z6982,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z375,(R (R Z4784 u22 22) u86 86),Z375,Z375⟩,⟨(R u90 Z1326 90),Z5817,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2278 108),Z6494,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3099,Z7157,Z3099,Z3099⟩⟩,⟨⟨Z565,Z5029,Z565,Z565⟩,⟨Z1479,Z6006,Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6663,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7381,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6131,Z1808,Z1808⟩,⟨Z2700,Z6817,Z2700,Z2700⟩,⟨Z3510,Z7688,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3595,Z7739,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z763 15),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1927 38),Z6170,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2781,Z6862,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),Z5697,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2131 u97 97),Z6319,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2966,Z7026,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4867 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z5859,Z1369,Z1369⟩,⟨Z2338,Z6544,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z7225,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R (R Z5086 u22 22) u86 86),Z612,Z612⟩,⟨(R u90 Z1527 90),Z6040,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2551 49),Z6718,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z7576,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7815,(R u1 Z43 1)⟩,⟨Z810,(R (R Z5401 u22 22) u86 86),Z810,Z810⟩,⟨Z2004,Z6203,Z2004,Z2004⟩,⟨(R u127 Z2846 127),Z6898,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3854,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1191 24),Z5752,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u110 Z2169 110),Z6428,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u90 Z3006 90),Z7076,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4945 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1401,Z5931,Z1401,Z1401⟩,⟨(R u110 Z2397 110),Z6580,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3208,Z7255,Z3208,Z3208⟩⟩,⟨⟨Z676,Z5179,Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6071,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z7610,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z972 20),Z5499,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z2033 38),Z6234,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2886,Z6931,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1287 u81 81),(R (R Z5776 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2218 108),Z6462,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),Z7128,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5005,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1436 90),Z5983,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6627,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3237 63),Z7344,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5340 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1758,Z6102,Z1758,Z1758⟩,⟨(R u20 Z2654 20),Z6777,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3452,Z7641,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u24 (R u20 Z988 20) 24),Z5626,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R Z2081 u100 100),Z6270,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2926 49),Z6991,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z390,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),Z390,Z390⟩,⟨(R u90 Z1330 90),Z5826,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2287 108),Z6504,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3107 108),Z7172,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z588 u44 44),Z5041,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,Z6019,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6671,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7397,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5358 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6136,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2718 49),Z6827,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3522,Z7694,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7747,(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),Z6184,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6873,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R (R Z5709 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨Z2986,Z7043,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z447 65),Z4890,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5871,Z1381,Z1381⟩,⟨(R u110 Z2375 110),Z6559,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3166 127),Z7230,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),Z6052,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2571 113),Z6723,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3295 127),Z7585,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7831,(R u65 Z63 65)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5408 u22 22) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2010,Z6208,Z2010,Z2010⟩,⟨(R u127 Z2852 127),Z6904,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3861,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R (R Z5764 u36 36) u100 100),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6443,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨Z3012,Z7099,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4950 u22 22) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u20 Z1411 20),Z5956,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨(R u110 Z3213 110),Z7270,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z688,Z5192,Z688,Z688⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6752,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z7616,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z976 20) 24),Z5596,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u38 Z2044 38),Z6248,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2897,Z6968,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1318 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2225 108),Z6470,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3071,Z7134,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),Z5010,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,Z5992,Z1452,Z1452⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6642,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨(R u63 Z3242 63),Z7352,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z5345 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6107,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2678,Z6791,Z2678,Z2678⟩,⟨Z3463,Z7650,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,Z5655,Z1023,Z1023⟩,⟨Z2086,Z6286,Z2086,Z2086⟩,⟨(R u49 Z2932 49),Z6995,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4795 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1334 90),Z5837,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6512,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3114 108),Z7180,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z599,Z5055,Z599,Z599⟩,⟨Z1495,Z6024,Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6703,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z7436,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5362 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),Z6144,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),Z6832,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,Z7705,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z7757,Z35⟩,⟨(R u79 Z787 79),(R (R Z5392 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1943 38),Z6192,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6884,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3820,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z5713 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z6408,Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z7058,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z455,Z4917,Z455,Z455⟩,⟨Z1388,Z5883,Z1388,Z1388⟩,⟨(R u110 Z2381 110),Z6563,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3184,Z7237,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5150 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z6059,Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z6730,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),Z7589,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R Z5414 u22 22) u86 86),Z961,Z961⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨(R u24 Z2863 24),Z6909,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3868,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5768 u36 36) u100 100),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u110 Z2179 110),Z6450,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3024 63),Z7106,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4981 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1421 90),Z5963,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3218,Z7291,Z3218,Z3218⟩⟩,⟨⟨Z702,(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),Z702,Z702⟩,⟨Z1645,Z6091,Z1645,Z1645⟩,⟨(R u113 Z2632 113),Z6761,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z980 20),Z5606,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2064,Z6256,Z2064,Z2064⟩,⟨(R Z2907 u88 88),Z6974,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u24 Z359 24),Z4747,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1322 90),(R (R Z5784 u36 36) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2271 108),Z6487,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3094 u44 44),Z7149,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5015 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,Z5998,Z1468,Z1468⟩,⟨(R u108 Z2498 108),Z6648,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3250 127),Z7374,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5349 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6120,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6810,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3491,Z7670,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3760,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1063,Z5661,Z1063,Z1063⟩,⟨(R Z2108 u33 33),Z6291,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2947 113),Z7006,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4802,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1338 90),Z5844,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2318 u46 46),Z6527,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3119,Z7187,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5077 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1500,Z6028,Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6708,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7451,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5367 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6158,Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6840,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z7716,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7732,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R Z5372 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6166,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u38 Z2756 38),Z6855,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5670 u36 36) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2115,Z6311,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z7019,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4863 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,Z5856,Z1362,Z1362⟩,⟨(R u110 Z2329 110),Z6539,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3152 127),Z7220,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5083 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6035,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),Z6714,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z7488,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z7800,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z5397 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1998,Z6199,Z1998,Z1998⟩,⟨(R u127 Z2837 127),Z6893,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3847,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5737,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u108 Z2166 108),Z6420,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3001 90),Z7073,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4941 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,Z5911,Z1394,Z1394⟩,⟨(R u110 Z2393 110),Z6571,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R Z3200 u46 46),Z7249,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),Z5166,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6064,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6738,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨(R (R Z967 u81 81) u84 84),Z5457,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2029,Z6230,Z2029,Z2029⟩,⟨(R u24 Z2875 24),Z6922,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2212 u44 44),Z6458,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7125,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z507,Z5001,Z507,Z507⟩,⟨Z1430,Z5970,Z1430,Z1430⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3225,Z7340,Z3225,Z3225⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z5324 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1657 u88 88),Z6098,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2645,Z6769,Z2645,Z2645⟩,⟨Z3433,Z7635,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z985 20),(R (R Z5613 u36 36) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6263,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2912,Z6984,Z2912,Z2912⟩⟩,⟨⟨Z380,(R (R Z4786 u22 22) u86 86),Z380,Z380⟩,⟨(R u90 Z1327 90),Z5819,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2280 108),Z6495,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3100 108),Z7160,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,Z5030,Z567,Z567⟩,⟨Z1481,Z6007,Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6664,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z7382,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5355 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6132,Z1809,Z1809⟩,⟨(R u49 Z2701 49),Z6819,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3514,Z7689,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7741,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1928 38),Z6172,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2790,Z6866,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1135 24),Z5698,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2133 u97 97),Z6323,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2968,Z7034,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),Z4876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5861,Z1371,Z1371⟩,⟨Z2339,Z6547,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7226,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z5087 u22 22) u86 86),Z618,Z618⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨(R u113 Z2568 113),Z6719,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z7577,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7816,(R u1 Z44 1)⟩,⟨Z864,(R (R Z5402 u22 22) u86 86),Z864,Z864⟩,⟨Z2006,Z6204,Z2006,Z2006⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3858,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1192 24),(R (R Z5761 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,⟨(R u90 Z3007 90),Z7079,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z486,(R (R Z4946 u22 22) u86 86),Z486,Z486⟩,⟨(R u20 Z1402 20),Z5943,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6591,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u110 Z3209 110),Z7256,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z677,Z5180,Z677,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),Z6746,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z973 20),Z5587,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z2034 38),Z6242,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2888,Z6936,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1315 90),(R (R Z5777 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2219 108),Z6463,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),Z7129,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5006,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,Z5984,Z1439,Z1439⟩,⟨(R Z2479 u44 44),Z6628,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3238 63),Z7345,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R (R Z5341 u22 22) u86 86),Z714,Z714⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6103,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u20 Z2656 20),Z6778,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3456,Z7644,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3735,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z989 20) 24),Z5636,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6272,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2927 49),Z6992,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z392,(R (R Z4791 u22 22) u86 86),Z392,Z392⟩,⟨(R u90 Z1331 90),Z5827,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6507,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3109 108),Z7176,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z590 u44 44),Z5042,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,Z6020,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6672,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7413,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5359 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6139,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7751,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1936 38),Z6186,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6881,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z5710 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2144,Z6343,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z7046,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4905 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5872,Z1382,Z1382⟩,⟨(R u110 Z2377 110),Z6560,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3175,Z7231,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z5141,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,Z6054,Z1536,Z1536⟩,⟨(R u113 Z2572 113),Z6725,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z7586,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,Z7841,(R u65 Z64 65)⟩,⟨Z917,(R (R Z5410 u22 22) u86 86),Z917,Z917⟩,⟨Z2015,Z6210,Z2015,Z2015⟩,⟨Z2855,Z6905,Z2855,Z2855⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3863,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1202 24),(R (R Z5765 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2176 108),Z6444,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩,⟨⟨Z496,(R (R Z4951 u22 22) u86 86),Z496,Z496⟩,⟨(R u20 Z1412 20),Z5959,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,Z7275,Z3214,Z3214⟩⟩,⟨⟨Z692,(R (R Z5314 u22 22) u86 86),Z692,Z692⟩,⟨(R u24 Z1617 24),Z6079,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2622 113),Z6753,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z7617,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5598 u36 36) u100 100),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u38 Z2045 38),Z6250,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2899,Z6969,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1319 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨Z3073,Z7135,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z545 79),Z5011,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1453,Z5994,Z1453,Z1453⟩,⟨(R u110 Z2494 110),Z6643,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u63 Z3247 63),Z7359,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R (R Z5346 u22 22) u86 86),Z718,Z718⟩,⟨(R (R Z1763 u97 97) u102 102),Z6108,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2684,Z6792,Z2684,Z2684⟩,⟨Z3465,Z7660,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3756,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5656,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2104 u33 33),Z6287,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2940 113),Z6998,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z401,(R (R Z4796 u22 22) u86 86),Z401,Z401⟩,⟨(R u90 Z1335 90),Z5839,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6523,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3115,Z7181,Z3115,Z3115⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5073 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1496,Z6025,Z1496,Z1496⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6704,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3264,Z7445,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),Z6146,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2733 113),Z6836,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,Z7709,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,Z7766,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R Z5393 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6194,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u63 Z2815 63),Z6886,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z5715 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6411,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z2991 u26 26),Z7066,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z459,Z4920,Z459,Z459⟩,⟨Z1389,Z5887,Z1389,Z1389⟩,⟨(R u110 Z2384 110),Z6564,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3188,Z7238,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5151 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),Z6060,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2576 113),Z6731,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3300 127),Z7590,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z963,(R (R Z5415 u22 22) u86 86),Z963,Z963⟩,⟨Z2024,Z6223,Z2024,Z2024⟩,⟨Z2870,Z6914,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5769 u36 36) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u110 Z2180 110),Z6452,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3025 63),Z7115,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4983,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),Z5964,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6608,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3219 110),Z7305,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z5319 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1653 u88 88),Z6092,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),Z6762,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,Z7630,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z981 20) 24),Z5607,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z2065,Z6258,Z2065,Z2065⟩,⟨(R Z2908 u88 88),Z6975,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u24 Z365 24),Z4750,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1323 90),(R (R Z5785 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2272 108),Z6490,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3095 u44 44),Z7150,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5016 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5999,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6651,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7375,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5350 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6122,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6812,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3493,Z7685,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3761,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1064,Z5662,Z1064,Z1064⟩,⟨(R Z2109 u33 33),Z6292,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2952 113),Z7009,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4849 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1339 90),Z5849,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2319 u46 46),Z6530,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),Z7199,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z605,(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),Z605,Z605⟩,⟨Z1503,Z6030,Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6710,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7459,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5368 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z6159,Z1912,Z1912⟩,⟨(R u113 Z2744 113),Z6842,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7717,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7733,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1923 u97 97),Z6167,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u38 Z2767 38),Z6860,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1075 u81 81),(R (R Z5671 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,Z6312,Z2121,Z2121⟩,⟨Z2961,Z7020,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4864 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5857,Z1364,Z1364⟩,⟨(R u110 Z2330 110),Z6540,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3153 127),Z7221,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5084 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6036,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),Z6715,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7568,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7801,(R u1 Z41 1)⟩,⟨(R u79 Z793 79),(R (R Z5399 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z6200,Z2001,Z2001⟩,⟨(R u127 Z2840 127),Z6894,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3848,Z275,Z275⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5738,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u110 Z2167 110),Z6423,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3002,Z7074,Z3002,Z3002⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u20 Z1399 20),Z5915,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6575,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨(R Z3201 u46 46),Z7251,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z669,Z5174,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6067,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6741,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,Z7603,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R Z969 u81 81),Z5463,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,Z6231,Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z6929,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2214 u44 44),Z6459,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z7126,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z5002 u36 36) u100 100),Z512,Z512⟩,⟨(R u90 Z1432 90),Z5978,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2475 u44 44) u46 46),Z6623,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3233 63),Z7341,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,(R (R Z5325 u22 22) u86 86),Z711,Z711⟩,⟨Z1712,Z6099,Z1712,Z1712⟩,⟨Z2647,Z6772,Z2647,Z2647⟩,⟨Z3434,Z7636,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z986 20),(R (R Z5615 u36 36) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6266,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),Z6985,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z383,(R (R Z4787 u22 22) u86 86),Z383,Z383⟩,⟨(R u90 Z1328 90),Z5822,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2281 108),Z6496,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u108 Z3105 108),Z7170,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z576,Z5034,Z576,Z576⟩,⟨Z1482,Z6008,Z1482,Z1482⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6667,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3256 127),Z7395,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5356 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6134,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),Z6822,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7690,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3598,Z7745,(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),Z6174,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2800 u102 102),Z6868,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R Z2134 u97 97),Z6326,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2976,Z7035,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z4885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5863,Z1375,Z1375⟩,⟨Z2340,Z6548,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z7227,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5124,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,Z6043,Z1530,Z1530⟩,⟨(R u113 Z2569 113),Z6720,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z7578,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7817,(R u1 Z45 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5404 u22 22) u86 86),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨(R u127 Z2849 127),Z6900,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3859,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z5762 u36 36) u100 100),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6440,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u90 Z3009 90),Z7097,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4948 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u20 Z1403 20),Z5947,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6594,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u110 Z3211 110),Z7262,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z682,Z5182,Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6074,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),Z6747,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z974 20),Z5591,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2038,Z6244,Z2038,Z2038⟩,⟨Z2891,Z6960,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1316 90),(R (R Z5778 u36 36) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2223 108),Z6466,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),Z7130,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5007,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),Z5990,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u110 (R u108 Z2491 108) 110),Z6631,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨(R u63 Z3239 63),Z7346,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6104,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u20 Z2665 20),Z6783,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3458,Z7645,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z172,Z3737,Z172,Z172⟩,⟨(R u20 Z990 20),Z5638,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2083,Z6282,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6993,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z394,(R (R Z4792 u22 22) u86 86),Z394,Z394⟩,⟨(R u90 Z1332 90),Z5832,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6510,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z7177,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z593,Z5044,Z593,Z593⟩,⟨Z1493,Z6022,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6701,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7432,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5360 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u97 97),Z6140,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2727 113),Z6829,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7696,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7752,(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R (R Z5390 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1937 38),Z6188,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6882,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z5711 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2145,Z6346,Z2145,Z2145⟩,⟨(R Z2988 u26 26),Z7050,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4909,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,Z5875,Z1383,Z1383⟩,⟨(R u110 Z2378 110),Z6561,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3177,Z7235,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z5144,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1538 90),Z6056,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2573 113),Z6728,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z7587,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7852,(R u65 Z65 65)⟩,⟨(R u20 Z922 20),(R (R Z5412 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2016,Z6211,Z2016,Z2016⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z5766 u36 36) u100 100),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R u108 Z2177 108),Z6446,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3019 63),Z7101,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4965,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1413,Z5960,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3215 110),Z7277,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5315 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6754,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7620,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z978 20),Z5601,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z2046 38),Z6254,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2902,Z6970,Z2902,Z2902⟩⟩,⟨⟨Z349,(R (R Z4735 u22 22) u86 86),Z349,Z349⟩,⟨(R u90 Z1320 90),(R (R Z5782 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,Z6483,Z2241,Z2241⟩,⟨Z3075,Z7136,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5013 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,Z5995,Z1454,Z1454⟩,⟨(R u110 Z2495 110),Z6644,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3248 127),Z7360,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5347 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R Z2694 u100 100),Z6807,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3467,Z7664,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3758,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5657,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2105 u33 33),Z6288,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2943 113),Z6999,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4797 u22 22) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1336 90),Z5840,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6525,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u108 Z3116 108),Z7185,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5075 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1497,Z6026,Z1497,Z1497⟩,⟨Z2541,Z6706,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7447,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5365 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1887,Z6147,Z1887,Z1887⟩,⟨(R u113 Z2738 113),Z6837,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7710,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3619,Z7767,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R (R Z5394 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z6195,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6888,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R Z1180 u88 88),Z5726,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6412,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨Z2992,Z7067,Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R Z4937 u22 22) u86 86),Z472,Z472⟩,⟨Z1390,Z5891,Z1390,Z1390⟩,⟨(R u110 Z2386 110),Z6566,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3190,Z7240,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5152 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1550 u86 86),Z6061,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2577 113),Z6732,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3316,Z7591,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5416 u22 22) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2025,Z6226,Z2025,Z2025⟩,⟨Z2871,Z6915,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5770 u36 36) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u110 Z2181 110),Z6454,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u63 Z3037 63),Z7116,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4986,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1424 90),Z5966,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6617,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3220 110),Z7322,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z705,(R (R Z5320 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1654 u88 88),Z6094,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),Z6763,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z7631,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5609 u36 36) u100 100),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z2066,Z6259,Z2066,Z2066⟩,⟨(R Z2909 u88 88),Z6979,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4752 u22 22) u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1324 90),(R (R Z5786 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2274 108),Z6491,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3096 u44 44),Z7151,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5017 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z6000,Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z6652,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z7376,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5351 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6124,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6815,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3495,Z7686,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5665 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2110,Z6302,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z7013,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4855,Z406,Z406⟩,⟨(R u90 Z1340 90),Z5853,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u110 Z2326 110),Z6531,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3128 63),Z7200,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5080 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1504,Z6031,Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z6711,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7465,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5369 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6160,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2745 113),Z6845,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z7721,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34119 ok34119)
