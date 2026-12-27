import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 828743701471100948) (lf 90117)) (node (lf 1026915284114751620) (lf 927840484519739416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12322920488879339913230) (lf 864790090139303988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440393833) (lf 1004411580903374904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2885787659) (lf 13087637548) (lf 891802890871013412) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 837755298235498524) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 67626206978123) (lf 1008926169741606984) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 14497079388) (lf 1056863) (lf 1056863))) (node (node (lf 83417800140907063963435012) (lf 1008913531129298998) (lf 97861098766386) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 122606686879756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 828737102790721544) (lf 3178773) (lf 3178773))) (node (node (lf 87971467575444) (lf 702640712344371216) (lf 134148203970620) (lf 87971467575444)) (node (lf 95509714830349899919687724) (lf 6862999537914772619308) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040943823) (lf 105014366863396) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 828760191729549324) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 3539327) (lf 7748524305053594992660) (lf 1204363)) (node (lf 1400875) (lf 136347495497752) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 9298140896832749518900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956283609) (lf 14497079356) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301739535) (lf 13825064995) (lf 1044953871812460580) (lf 5301739535)) (node (lf 31339638579237) (lf 1116978477548503068) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767837) (lf 1135043453861691476) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 801715503818178568) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 1116999922454822970) (lf 101159633649720) (lf 3691192343)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (node (lf 7986815079) (lf 6375948300) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 118756383162376) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 6641602564839673528336) (lf 127550328897604) (lf 1319067)) (node (lf 11806492703664705601568) (lf 837764096207568940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846332147) (lf 1004403883113906214) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 6174507020) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074084997) (lf 1135014318145765392) (lf 747687702123823140) (lf 11074084997)) (node (lf 33538124898317) (lf 105563585773596) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 1135009369000837178) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 14966030404) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 16644333688) (lf 801734196187250730) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 95669054717996) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827023) (lf 666607518017028104) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 972858892499451912) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598984) (lf 113262784806990) (lf 8560181064089500958776) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 14362001480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282160193960349040712) (lf 860278798225293332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391789) (lf 1098997065461956616) (lf 3391789) (lf 3391789))) (node (node (lf 2214830097) (lf 9298140877041540218896) (lf 1044953874899468370) (lf 2214830097)) (node (lf 1630279) (lf 927836086876094508) (lf 1630279) (lf 1630279)) (node (lf 112434676557187077582258228) (lf 860285396771553322) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3244381) (lf 127557845188620) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7305658333200028598407) (lf 13087146008) (lf 972875387053162532) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 774704903452196892) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571270) (lf 1116998268757901376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084797) (lf 115455096930378) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 107214061338670) (lf 118758664863786) (lf 10403094675)) (node (lf 1098979476296319124) (lf 11677532206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 876579) (lf 945860934235734024) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 747672308961034248) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1117012567442522202) (lf 127550328700988) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056427) (lf 945837291984273428) (lf 2056427) (lf 2056427)) (node (lf 3391803) (lf 118758261948428) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 13825064984) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 9150593962542034059310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135043461982748852) (lf 105015306387506) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3342697) (lf 6789167512429386874900) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 891794094777925652) (lf 155659)) (node (lf 30239724199943) (lf 1116991671687872536) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998018190) (lf 9298023803242437673012) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950943288) (lf 118760075100216) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476787339) (lf 13087703092) (lf 90166128050212) (lf 11476787339)) (node (lf 100617462112403) (lf 9297996768450533867548) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855771) (lf 1008919572671791182) (lf 138003407855771) (lf 138003407855771)) (node (lf 974959) (lf 127558315868264) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371454885892) (lf 102265520717882) (lf 97862709444658) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 12214403126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 122607492284428) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 828737104401334280) (lf 3375385) (lf 3375385))) (node (node (lf 10738704532) (lf 100065222246416) (lf 118760543928388) (lf 10738704532)) (node (lf 532543) (lf 810742496564248620) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 122606552956964) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 101159633616908) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 118757188517908) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119852807913496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970954113218) (lf 9150449851752004452406) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641107641) (lf 108864469516356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745239183) (lf 1335380) (lf 6789167522324991524902) (lf 11745239183)) (node (lf 33538661834773) (lf 9298086840443081441308) (lf 33538661834773) (lf 33538661834773)) (node (lf 12839366271999406669852) (lf 9298276029010826690656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445859000902036996286) (lf 891787497707765768) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 13086916680) (lf 101161244262456) (lf 5838921751)) (node (lf 106115288719541) (lf 138550948364346) (lf 106115288719541) (lf 106115288719541)) (node (lf 16040927463) (lf 14497079308) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 891787497976676360) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 810727102596153360) (lf 945864779573641286) (lf 1826977)) (node (lf 1153027620231119008) (lf 7600923344060025405484) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577880243) (lf 122606687125542) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 14496071692) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1006706695) (lf 107214061027352) (lf 765702100633337892) (lf 1006706695)) (node (lf 11611234469) (lf 117658213859356) (lf 11611234469) (lf 11611234469)) (node (lf 12544308438262509879316) (lf 9298140900131284402234) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599027) (lf 134148203995204) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187977) (lf 837764099630121004) (lf 828755794891046954) (lf 1187977)) (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 12987084341976450695200) (lf 860280996443275272) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 6272631650169745866760) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 119859854393428) (lf 945857082992246840) (lf 6107144219)) (node (lf 138001260109979) (lf 16643981384) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638249700) (lf 860288693830090772) (lf 15638249700) (lf 15638249700)) (node (lf 3162419) (lf 828743699054886924) (lf 3162419) (lf 3162419))) (node (node (lf 4362346521) (lf 810733698323546136) (lf 9003056058540317540434) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 1008900880974118956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104933028083) (lf 105014769516586) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408225) (lf 6789140490831622602772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271621) (lf 10940022812) (lf 828752495416639524) (lf 13745036271621)) (node (lf 12953444525) (lf 9297933718055750565916) (lf 12953444525) (lf 12953444525)) (node (lf 9076798001593970114710) (lf 1116998268758130752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 14966030410) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161207443) (lf 107214061568046) (lf 9002902914162754109482) (lf 14161207443)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 765686708007419912) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 136352529055856) (lf 1044943972181000252) (lf 33537319477261)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980467885) (lf 81370236551188) (lf 16980467885) (lf 16980467885)) (node (lf 3350935) (lf 765703198936973324) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 15033171992) (lf 1368227) (lf 1368227)) (node (lf 1477237857281687560) (lf 819754095744565300) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7986667575) (lf 105015306436658) (lf 7986667575) (lf 7986667575)) (node (lf 3408241) (lf 9002776801278559600660) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1044916484390223892) (lf 1138821)) (node (lf 100617059360903) (lf 1116992771199516696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843345) (lf 1135006070465953844) (lf 1843345) (lf 1843345)) (node (lf 13872528070710125199416) (lf 1098983324787834936) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 80999653353768227677749252) (lf 13087752250) (lf 8560181053094384680996) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 137453853434010) (lf 1008923970718318676) (lf 137453853434010) (lf 137453853434010)) (node (lf 2105583) (lf 127550328922204) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 107214866645050) (lf 97862709493810) (lf 810733704834072708)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1908965) (lf 6375833612) (lf 1908965) (lf 1908965)) (node (lf 3490073) (lf 891787497708158984) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 113259361976336) (lf 6174621764) (lf 778273)) (node (lf 1581247) (lf 6863008545114027376684) (lf 1581247) (lf 1581247)) (node (lf 202318730371182) (lf 90166329573412) (lf 202318730371182) (lf 202318730371182)) (node (lf 3195211) (lf 118759604289548) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 107212047974416) (lf 9002956945263654748180) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 138546787287064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 7600923351756606799930) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136904835801273) (lf 6375948356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745222791) (lf 14631067738) (lf 801731998103519270) (lf 11745222791)) (node (lf 64324987412501) (lf 1116978477548601372) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 14965833791) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 1098953083653816328) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 10939662408) (lf 945857082321043512) (lf 14429642887)) (node (lf 105565532897460) (lf 117660629778496) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040911047) (lf 6376095756) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9002902895471056437256) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 9297969740255699828752) (lf 1044943972181180486) (lf 1826971)) (node (lf 680003) (lf 9150449846254446313516) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 945860936248999974) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 1044943972181000204) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 10939334680) (lf 972870989006585892) (lf 4765048839)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 105558754000960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 945864786217418822) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 107213927120940) (lf 9002839863767970807850) (lf 1812111379)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272225) (lf 122604673794056) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 738665110243147784) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 136352529055828) (lf 1098997068683182136) (lf 10537361547)) (node (lf 1126004372998078618) (lf 13825343566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925227) (lf 105013293121556) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 1044916484389896204) (lf 3326259) (lf 3326259))) (node (node (lf 6510092321) (lf 1134992876326060056) (lf 1099005860212703324) (lf 6510092321)) (node (lf 127008023109831) (lf 1008900882047959084) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104933028021) (lf 105014769565738) (lf 139104933028021) (lf 139104933028021)) (node (lf 3514795) (lf 972867689397911572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 89620667236380) (lf 828752497564123172) (lf 79174032212100)) (node (lf 12886327468) (lf 810733699665920028) (lf 12886327468) (lf 12886327468)) (node (lf 136354476007638) (lf 981897974504865864) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020088513050675216444) (lf 118761350226002) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 9002956957358282653738) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 100067638165556) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990887) (lf 105013292728332) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8560054936911655288840) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 9663873040) (lf 118761349333052) (lf 51131384569877)) (node (lf 35738221912093) (lf 15033303136) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876141) (lf 1099000914557960212) (lf 1876141) (lf 1876141)) (node (lf 3473729) (lf 828755793682972684) (lf 3473729) (lf 3473729))) (node (node (lf 10773132750418740527108) (lf 810742494416699416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175256455500754599946) (lf 837768491569725492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 122610043469874) (lf 16712130743) (lf 16712130743)) (node (lf 3506545) (lf 8560090972305744085012) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 118757188468756) (lf 1138823)) (node (lf 1035927981531652258) (lf 105560632983576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026216531) (lf 981883680853753908) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775456473) (lf 122608834625596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1171471) (lf 13087801408) (lf 945846087875969060) (lf 1171471)) (node (lf 8929061900174174208146) (lf 927827290380369948) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 1117012562409111636) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 1099005860212703327) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 981891933633462330) (lf 1098997068280528946) (lf 810733704834072708)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876133) (lf 14965833740) (lf 1876133) (lf 1876133)) (node (lf 3473693) (lf 74772965195784) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 123154966773776) (lf 1098993765584617540) (lf 188431)) (node (lf 1581121) (lf 837764093523214380) (lf 1581121) (lf 1581121)) (node (lf 7852679251) (lf 860280998456541222) (lf 7852679251) (lf 7852679251)) (node (lf 3342667) (lf 4563894284) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 981891930814890000) (lf 1044916484390486036) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 95667980976156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 9150449853951027707962) (lf 64327135158341) (lf 64327135158341)) (node (lf 9187586568371679461560) (lf 122609640030276) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9346855575561) (lf 917539) (lf 91264028999718) (lf 9346855575561)) (node (lf 31339638464533) (lf 9150593952646429409308) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 105012487356424) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 666607515668217864) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 113262784577614) (lf 1098979471933341752) (lf 31337759285257)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 15503777959) (lf 127558314950668) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 8560235080896750436360) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 981863889644453904) (lf 127557845188682) (lf 1564815)) (node (lf 11953868501719538221060) (lf 1008900880974020652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528305913909) (lf 105014501277734) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391835) (lf 115454895603724) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 6789203550022498926628) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 6862963500321660567580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 9298086860234290741312) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 1044943978019749958) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422773267) (lf 1008900885470511148) (lf 93464662868010) (lf 3422773267)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 891817738707189768) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 972867688592605192) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 117660831318102) (lf 4966613052) (lf 14698111123)) (node (lf 35738222026797) (lf 15033172052) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255266859) (lf 891794096455729172) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 828752495148040204) (lf 3506487) (lf 3506487))) (node (node (lf 12953329809) (lf 12214255640) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 6715425586424339398702) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298276040563618513076) (lf 1044940128319766570) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3309923) (lf 6789149498030877360148) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9664798854) (lf 107212853379100) (lf 118758262145060) (lf 9664798854)) (node (lf 12886311056) (lf 9297969746852769595420) (lf 12886311056) (lf 12886311056)) (node (lf 1794139) (lf 7516880968) (lf 1794139) (lf 1794139)) (node (lf 140754468946164) (lf 122609640112210) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 46731190542357) (lf 107214598111286) (lf 1098971775352143914) (lf 46731190542357)) (node (lf 101717107957927) (lf 113261777895476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 90166329114636) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 801715506637062152) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 1116971880478343184) (lf 14496268348) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 16912449648) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584211023) (lf 860285396368900132) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 118758664650764) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414894044026257412) (lf 819754091852234776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 8264979113515059462196) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943)) (node (lf 3277173) (lf 7305739396888977145876) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 8560117993903508357140) (lf 155653)) (node (lf 1026919682161262724) (lf 98961684070424) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714439) (lf 8265006135112823734324) (lf 16040714439) (lf 16040714439)) (node (lf 70926621122665) (lf 105015709089848) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033271307) (lf 11678277678) (lf 90164920090660) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 8264979100320919928860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398212635) (lf 1117015860944044104) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 14496292956) (lf 1007735) (lf 1007735))) (node (node (lf 83418980732527781374738436) (lf 107214598438966) (lf 118759201669170) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 138550545711156) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 105014769303564) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 7305739390291907379208) (lf 3277077) (lf 3277077))) (node (node (lf 87971467575444) (lf 94567664025616) (lf 1099005860212703292) (lf 87971467575444)) (node (lf 95509714816837451367415836) (lf 7084360466799689891884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943791) (lf 90166329376804) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 97860561813516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 107212047581200) (lf 891794096254402580) (lf 1597579)) (node (lf 32438747504683) (lf 113255335444504) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 9298167918430513791028) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283577) (lf 12818546748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301723147) (lf 13825761358) (lf 1098997067341004836) (lf 5301723147)) (node (lf 31339638579221) (lf 1134992876326420508) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057693) (lf 9298167937122211463254) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 828737101985054728) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 105564055601216) (lf 101160036302904) (lf 5838675991)) (node (lf 66524816023577) (lf 123157785346106) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 115461539381260) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 74772965261320) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 774698306382430224) (lf 134148203970628) (lf 1319063)) (node (lf 11806492703664705568800) (lf 9150422824656682041388) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443662547) (lf 105014501015590) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 127550328635404) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074183301) (lf 107212852920344) (lf 972868789983297572) (lf 11074183301)) (node (lf 33538124849165) (lf 10469572636) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045589) (lf 9298086856935755857978) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 127556167467076) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 16644595832) (lf 9002812842170206535722) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 98967589650476) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 1004384089891045384) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 666607517815701512) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345582600) (lf 1117005970372755534) (lf 9002902921859335503928) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 14630469704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196222757368004680) (lf 1004393986301149204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522861) (lf 1044909887320719368) (lf 3522861) (lf 3522861))) (node (node (lf 4362346525) (lf 9298167898639304491024) (lf 1098997070428012626) (lf 4362346525)) (node (lf 47834058006599) (lf 8265069181109560524844) (lf 47834058006599) (lf 47834058006599)) (node (lf 112434528969722038816768052) (lf 828755794152849450) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3277149) (lf 127550328897548) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1122313) (lf 136352529055768) (lf 801730899799851044) (lf 1122313)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 1135012667535818816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558109) (lf 122609640030282) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013707411) (lf 963877534318641198) (lf 93464662933546) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 113261375242286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 106994141370981130044981282) (lf 1004418174752014344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 6567806576947399835656) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 123158389456992) (lf 134148203774012) (lf 1286173)) (node (lf 68723570860085) (lf 14362214486) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925291) (lf 1004418175557320724) (lf 1925291) (lf 1925291)) (node (lf 3506491) (lf 90166127788044) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 688152) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 6863008549512073887796) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 122607492431922) (lf 2023543) (lf 2023543)) (node (lf 3506539) (lf 765693304540315668) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 81368827002900) (lf 286739)) (node (lf 56628540203047) (lf 1135006070465789976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843407) (lf 927840484519903284) (lf 1843407) (lf 1843407)) (node (lf 13872528070710259515448) (lf 122610043519032) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476885643) (lf 12215148598) (lf 1044925280483311652) (lf 11476885643)) (node (lf 133602945179827) (lf 864776895194464284) (lf 133602945179827) (lf 133602945179827)) (node (lf 137453853434066) (lf 8265105228598277226574) (lf 137453853434066) (lf 137453853434066)) (node (lf 115457138689183988937637950) (lf 134154915668084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83418980840616371656237060) (lf 107214866546746) (lf 1098976173398458418) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 113261912113206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 105015708942348) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 8560117987306438590472) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 102264245534736) (lf 108857825738820) (lf 270363)) (node (lf 516155) (lf 7896017206044386557996) (lf 516155) (lf 516155)) (node (lf 1076488969238724782) (lf 1004418176631062564) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3293511) (lf 891813885987192844) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 878297594512916496) (lf 1098959680724090900) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 123151745450008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981902380672499858) (lf 963870381587365942) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956185305) (lf 108858027065412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892722831) (lf 1597524) (lf 765703200144965670) (lf 13892722831)) (node (lf 64325524299827) (lf 981870486714220572) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 1135043453861691504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 118756382703624) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 117660831105096) (lf 1044936275599523896) (lf 12282159251)) (node (lf 136901614297269) (lf 12885491776) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577798375) (lf 14496292876) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 7748524298456525225992) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 7600869285471334072336) (lf 8560235114981610897478) (lf 1269911)) (node (lf 565315) (lf 864785692092792876) (lf 565315) (lf 565315)) (node (lf 16846315731) (lf 891817740720455718) (lf 16846315731) (lf 16846315731)) (node (lf 3424597) (lf 6174572556) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 107214597963800) (lf 765702101170208804) (lf 2617319431)) (node (lf 1417387) (lf 119857237147676) (lf 1417387) (lf 1417387)) (node (lf 1761367) (lf 9298167921729048674362) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 134155384815684) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 94568939323436) (lf 972878685990748202) (lf 1319057)) (node (lf 101716973740181) (lf 11543314476) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 860285394489851912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 6567779555349635563528) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107127819) (lf 123151745450019) (lf 9002956965054864048184) (lf 6107127819)) (node (lf 138001260044443) (lf 16912449608) (lf 138001260044443) (lf 138001260044443)) (node (lf 136355080093924) (lf 81368088805396) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227955) (lf 81367887151116) (lf 3227955) (lf 3227955))) (node (node (lf 6509830169) (lf 837755296490422296) (lf 127557845188700) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 94565516869676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905641320629) (lf 93464864260138) (lf 136905641320629) (lf 136905641320629)) (node (lf 3440993) (lf 738671706776043540) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 828752495953510436) (lf 40133852274697)) (node (lf 11745468561) (lf 7600842270470639566876) (lf 11745468561) (lf 11745468561)) (node (lf 136904298930391) (lf 1135012667536048192) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227619388) (lf 127550328922186) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 93464662982698) (lf 12013756563)) (node (lf 31339772796967) (lf 11677859886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1098983321566609416) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7305676339897124077576) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521677) (lf 138551552344176) (lf 1098987168514752572) (lf 51129505521677)) (node (lf 35738221977645) (lf 14630649946) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925293) (lf 122605479362580) (lf 1925293) (lf 1925293)) (node (lf 3375425) (lf 801731996492808204) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 917528) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 9150404814656219037748) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130803) (lf 122607492481074) (lf 16712130803) (lf 16712130803)) (node (lf 3441009) (lf 801722101559345172) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1098959680723976212) (lf 1204357)) (node (lf 127005875364007) (lf 864793387331960856) (lf 127005875364007) (lf 127005875364007)) (node (lf 15034073232) (lf 927840484922605620) (lf 15034073232) (lf 15034073232)) (node (lf 136905775554793) (lf 12818350140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887580933094851559428) (lf 12885426211) (lf 9002902910864219226148) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 864776897878818844) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555817045) (lf 1135024762163740756) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 134148203970623) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 963872585778118714) (lf 945853784457363506) (lf 85771907383428)) (node (lf 31339772813337) (lf 12214730806) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443580645) (lf 14965768204) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 74771757236232) (lf 3522841) (lf 3522841))) (node (node (lf 221207) (lf 9664364560) (lf 118761349333060) (lf 221207)) (node (lf 1564859) (lf 819749695819005996) (lf 1564859) (lf 1564859)) (node (lf 1657395039200723048) (lf 1044940127917113380) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 101161244229644) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 118757188665364) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 1008926169741606936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 864793388674187322) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360920) (lf 14965882948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13892968591) (lf 14631329882) (lf 801731999311478822) (lf 13892968591)) (node (lf 33538930286629) (lf 1134992876326518812) (lf 33538930286629) (lf 33538930286629)) (node (lf 794719) (lf 12818571332) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 6051198663690790535176) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 13087146056) (lf 118759604387896) (lf 14429905047)) (node (lf 1116998273120780468) (lf 119859653066816) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040911015) (lf 14966030348) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 74772965310472) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 9150449830861283524624) (lf 1098987168514932806) (lf 1237135)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 2007157) (lf 1004418176765280294) (lf 2007157) (lf 2007157)) (node (lf 3490135) (lf 1098987168514752524) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 13086818328) (lf 765702102780821540) (lf 11208302727)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 1008911876090298432) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 963864889196724268) (lf 93463052255274) (lf 3422724115)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1153045214564909216) (lf 105012487815176) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195139) (lf 7305649318299359805448) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 138551552344148) (lf 1044936275599786040) (lf 12550643867)) (node (lf 1126004372998013082) (lf 136353267253326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449960523) (lf 81370236354580) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 1098959680723648524) (lf 3424565) (lf 3424565))) (node (node (lf 10805813393) (lf 11543085080) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 9150593961442522431532) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905641205941) (lf 122606955610154) (lf 136905641205941) (lf 136905641205941)) (node (lf 3539297) (lf 738671708923527188) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79174032212100) (lf 107212853280796) (lf 8560118002699601379364) (lf 79174032212100)) (node (lf 11678351504) (lf 810733700471226396) (lf 11678351504) (lf 11678351504)) (node (lf 16644776150) (lf 1008919572671742024) (lf 16644776150) (lf 16644776150)) (node (lf 14020102025498824769596) (lf 122610043732050) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1220629) (lf 837769597188259894) (lf 118758665060394) (lf 1220629)) (node (lf 65424633258023) (lf 102266661453876) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892547) (lf 81370235961356) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 9002776794681489833992) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 810727101253746704) (lf 115454895603772) (lf 51131384569869)) (node (lf 68723839311917) (lf 136354475212896) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072749) (lf 860278799299035172) (lf 2072749) (lf 2072749)) (node (lf 3506497) (lf 93463052107788) (lf 3506497) (lf 3506497))) (node (node (lf 10773348927599370608674) (lf 94562832187416) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12175328513094792527882) (lf 7600896326860307644468) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880279) (lf 105015306584114) (lf 16577880279) (lf 16577880279)) (node (lf 3539313) (lf 9002812830075578630164) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 81370035027988) (lf 1204359)) (node (lf 1035923583015338118) (lf 1116998268757737496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 1008905279020630068) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775456441) (lf 6375948348) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973579) (lf 589859) (lf 8560235096289913225252) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 85767544700956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1135026961187029076) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 666607512983797768) (lf 2056415) (lf 2056415))) (node (node (lf 98966516703364) (lf 1008908582051905594) (lf 1044932977064902706) (lf 98966516703364)) (node (lf 66524279136281) (lf 12482838586) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 108858027065356) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 1044909887320457224) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 9664593936) (lf 14496268356) (lf 778263)) (node (lf 70922862567481) (lf 7600896322462261133356) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852679219) (lf 860285396503117862) (lf 7852679219) (lf 7852679219)) (node (lf 3359055) (lf 4966547468) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 1008913528579162128) (lf 1098959680724238356) (lf 4630683653)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9298023806540972556346) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302006923448) (lf 14496292932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 18143082815497) (lf 1335408) (lf 891803990382575654) (lf 18143082815497)) (node (lf 64325255864357) (lf 9298167905236374257692) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843423) (lf 74773166129160) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 666607516205088776) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330320810210796666888) (lf 963883583041880142) (lf 7748524324844804292664) (lf 10330320810210796666888)) (node (lf 136352328261812) (lf 138551351017536) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076870068535266164902) (lf 134153237331980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 9002956938666584981512) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 1008885487811330064) (lf 134148203970634) (lf 8191210140627507527822)) (node (lf 11953940559313576148996) (lf 94565516771372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727329169461) (lf 1044940128051331110) (lf 68727329169461) (lf 68727329169461)) (node (lf 3490139) (lf 1044950569250865164) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 801730897652367396) (lf 11208417415)) (node (lf 11745452199) (lf 7084324429206577840156) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 963875879145603136) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 1098987173548294214) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 1008913530458210348) (lf 1044928579018129450) (lf 5570256915)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 876647) (lf 1004411577682149384) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 738665111853760520) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 115454224400444) (lf 12550627467)) (node (lf 35738222026781) (lf 917588) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 1004411578487455764) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 90163980304396) (lf 3522871) (lf 3522871))) (node (node (lf 15100813457) (lf 12482723864) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1116988373153153070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135043461982863540) (lf 1099000916034355242) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3178857) (lf 747678906030800916) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9664798852) (lf 1008913529384468508) (lf 90166127984676) (lf 9664798852)) (node (lf 1466419) (lf 7084387479601361141788) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 136347495596104) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1098993770618060882) (lf 1056891) (lf 1056891))) (node (node (lf 46730922074117) (lf 927848737836482614) (lf 828760191998033970) (lf 46730922074117)) (node (lf 101717107957911) (lf 12080283700) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 122606552645644) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 8560090965708674318344) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 85771570872336) (lf 127557845188668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 138555109113976) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584210991) (lf 860288694903832612) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 93464662720524) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499013) (lf 837768490630152216) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197556295) (lf 9297996781644673400884) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 105015708975160) (lf 16577650871) (lf 16577650871)) (node (lf 3309941) (lf 828743700263141396) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 9002839851673342902292) (lf 90119)) (node (lf 8412526040113556504708) (lf 963869282075574296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165199) (lf 864790092018352180) (lf 13893165199) (lf 13893165199)) (node (lf 66528306077753) (lf 945860937456959544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033287691) (lf 13087653934) (lf 945846087204765732) (lf 5033287691)) (node (lf 92487031319405306755432466) (lf 837755300114546716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 136347495825480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 14967046236) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840616371656237074) (lf 1116999922186387510) (lf 97862709379122) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 93464864047116) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 7748461248061741924360) (lf 3293461) (lf 3293461))) (node (node (lf 10738704538) (lf 95667175669776) (lf 108856617779268) (lf 10738704538)) (node (lf 95509714830349899516968988) (lf 810742495758942252) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911055) (lf 122606552907812) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 1098976173398310924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 878287698908119056) (lf 8560181044298291658772) (lf 1335443)) (node (lf 58827831894059) (lf 981897974504865816) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 1135006070466281524) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641238745) (lf 6376095804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301723143) (lf 13825065027) (lf 1098968476817260580) (lf 5301723143)) (node (lf 64325255864371) (lf 927827290783072284) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 74770817318920) (lf 1958111) (lf 1958111))) (node (node (lf 3691175955) (lf 1116999922857476160) (lf 945857082320977976) (lf 3691175955)) (node (lf 11511308769138242404404) (lf 12483166266) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 7047274535) (lf 115455096930316) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1044909887320522760) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 8264916043329066860560) (lf 1099005860212703300) (lf 1319055)) (node (lf 12953526433) (lf 9297996777246626889772) (lf 12953526433) (lf 12953526433)) (node (lf 16443662515) (lf 105014501081126) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 134148203708428) (lf 3162451) (lf 3162451)))) (node (node (node (lf 90169886703749) (lf 1335320) (lf 6567806592340562624548) (lf 90169886703749)) (node (lf 1351112876580225060) (lf 113260167282716) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327135043605) (lf 1135009369000935482) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266907) (lf 127550328922180) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224996691971768328) (lf 16912769148) (lf 828755793951522858) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585337444088922204) (lf 860278797419986952) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050817) (lf 8559955857719852957704) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 118759604437048) (lf 1269787)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355080093924) (lf 1004400583371014164) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359023) (lf 1098953083654471688) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 10469212184) (lf 1044950569250947154) (lf 6509830173)) (node (lf 47834057990151) (lf 963864884029325356) (lf 47834057990151) (lf 47834057990151)) (node (lf 112434676543674628493180980) (lf 860288695306485802) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3318163) (lf 134148203970572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 138551552344088) (lf 8560090981101837107236) (lf 13745036271623)) (node (lf 16040452239) (lf 774704905331245084) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061571222) (lf 9298140903429819285568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558077) (lf 14496292938) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 1044928579018194986) (lf 14161191059)) (node (lf 1098977826827436180) (lf 11677630510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892581) (lf 122610043125768) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 6789167505832317108232) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 1117015865977405536) (lf 118760543928380) (lf 33537051025421)) (node (lf 33539064438813) (lf 136353804124246) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 118760074805268) (lf 16846250155) (lf 16846250155)) (node (lf 3244349) (lf 1044925280483049484) (lf 3244349) (lf 3244349))) (node (node (lf 417827) (lf 14362001432) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 7084369478396991160372) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 891817741525762098) (lf 8121147479) (lf 8121147479)) (node (lf 3285391) (lf 972870987932844052) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 118757188403220) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 864791188308672536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695889) (lf 98961684234292) (lf 1695889) (lf 1695889)) (node (lf 13872496543863466164280) (lf 105015709237304) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 93468824289419) (lf 13087719478) (lf 1098968476817063972) (lf 93468824289419)) (node (lf 102816485367955) (lf 7600923335263932383260) (lf 102816485367955) (lf 102816485367955)) (node (lf 122060489244826) (lf 8265123242996786741326) (lf 122060489244826) (lf 122060489244826)) (node (lf 2105595) (lf 134154915053663) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 927843788759089210) (lf 891810588928819250) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 12214501430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 101161445556236) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 9002839845076273135624) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 105562780467216) (lf 1044943972181000260) (lf 270359)) (node (lf 516151) (lf 810742498443296812) (lf 516151) (lf 516151)) (node (lf 1657395039200723048) (lf 118760074936356) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375433) (lf 101160036270092) (lf 3375433) (lf 3375433)))) (node (node (node (lf 872488965) (lf 878301992559493136) (lf 972892978165727252) (lf 872488965)) (node (lf 102816082665643) (lf 7516880920) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089988771729391762) (lf 1008906378532257846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185273) (lf 122608834625604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222795) (lf 14362632278) (lf 765703202292449318) (lf 11745222795)) (node (lf 29140480991253) (lf 1008892084881096732) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839492372788973043740) (lf 12818571276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 74772964802568) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 119859854393416) (lf 1098979471933276216) (lf 14429642899)) (node (lf 136902151184567) (lf 113262583201856) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638257863) (lf 14967046156) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 972886380290555912) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 810727103401459728) (lf 9002956972751445442630) (lf 1269903)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 16846315699) (lf 1004411579695415334) (lf 16846315699) (lf 16846315699)) (node (lf 3359063) (lf 127550328700940) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 107214866432024) (lf 765702101572861988) (lf 4764803079)) (node (lf 11611234469) (lf 123155772080156) (lf 11611234469) (lf 11611234469)) (node (lf 12618104422856248672326) (lf 1135009369001164858) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599003) (lf 108858027098182) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 107213927022636) (lf 828755796099006506) (lf 1204243)) (node (lf 134702591025331) (lf 113261241024556) (lf 134702591025331) (lf 134702591025331)) (node (lf 1585337444088922144) (lf 860288693024784392) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1157563659344150720) (lf 6789140484234552836104) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 6107389979) (lf 123158389325908) (lf 118759604584504) (lf 6107389979)) (node (lf 855786745484361882) (lf 13825114190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16644907238) (lf 81370236289044) (lf 16644907238) (lf 16644907238)) (node (lf 3277107) (lf 81368424022028) (lf 3277107) (lf 3277107))) (node (node (lf 4362346513) (lf 864776894657298456) (lf 134154915053660) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 1116987273641623596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104664576181) (lf 122606955561002) (lf 139104664576181) (lf 139104664576181)) (node (lf 3473761) (lf 7305649324896429572116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205138888510980100) (lf 13087506460) (lf 7305739405685070168100) (lf 9740205138888510980100)) (node (lf 12953444497) (lf 6862999529118679597084) (lf 12953444497) (lf 12953444497)) (node (lf 136354476007638) (lf 9298276011418640646208) (lf 136354476007638) (lf 136354476007638)) (node (lf 114852675792889672658288700) (lf 134148203995210) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 878301994975412276) (lf 1098971775351996458) (lf 14161240211)) (node (lf 31339772698647) (lf 136351119769646) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876131) (lf 1098953083654496264) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 972870987127537672) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 1135043458626453624) (lf 14496120892) (lf 33537050976269)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (node (lf 2072805) (lf 1044916484390510612) (lf 2072805) (lf 2072805)) (node (lf 3408193) (lf 91263491948556) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 16643981336) (lf 1466531) (lf 1466531)) (node (lf 58829174300683) (lf 9297978767246163886132) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712130791) (lf 945860937054306354) (lf 16712130791) (lf 16712130791)) (node (lf 3457393) (lf 7305712375291212873748) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 891794094777991188) (lf 1335429)) (node (lf 127005338427527) (lf 1135009369000722456) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728595) (lf 927840486801653812) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 6375899196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9887652990688889487364) (lf 12886237248) (lf 1044925280483360804) (lf 9887652990688889487364)) (node (lf 8929061901273753084066) (lf 9150449837458353291292) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 1008926169741606996) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 134153237332060) (lf 2105535) (lf 2105535))) (node (node (lf 98966516703378) (lf 963877535123947578) (lf 9002956961756329164850) (lf 98966516703378)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241445) (lf 12818350092) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 945830694041911304) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 117657408552976) (lf 115454895603780) (lf 221199)) (node (lf 1564855) (lf 9150404810258172526636) (lf 1564855) (lf 1564855)) (node (lf 202318730371176) (lf 1098968476817285156) (lf 202318730371176) (lf 202318730371176)) (node (lf 3260747) (lf 1044936275599491084) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 107212048072720) (lf 1044953870738718740) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 136347495825432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 8265006138411358617658) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360888) (lf 115461539381316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600842263877932630150) (lf 15033720928) (lf 828753594928267302) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 8265105201110486532124) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 14965882943) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 6567707497755597504520) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 136352529055816) (lf 101161244327992) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 123158187999296) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781959) (lf 127556167467020) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1044909887320571912) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 79170474934288) (lf 9003056051943247773766) (lf 1564823)) (node (lf 1728707) (lf 927836086473392172) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 118760074952742) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539287) (lf 134148203823116) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 113262784528408) (lf 8560054952304818077732) (lf 13355786375)) (node (lf 61026049810471) (lf 6641602571436743295004) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 1116998268757803072) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 122610043633734) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 981879287706239020) (lf 93463454908458) (lf 5570207763)) (node (lf 101716973625493) (lf 11543642156) (lf 101716973625493) (lf 101716973625493)) (node (lf 843877) (lf 74773166587912) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 738665110645800968) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 1098979471933538360) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 138552290541646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449960491) (lf 122605479165972) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 747687700647411724) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 11677319192) (lf 12953329821) (lf 12953329821)) (node (lf 127008023044231) (lf 9298167914032467279916) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104664461493) (lf 118760074985514) (lf 139104664461493) (lf 139104664461493)) (node (lf 3162467) (lf 8560027921910960783380) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79174032212100) (lf 927848736091652124) (lf 9002839860469435924516) (lf 79174032212100)) (node (lf 105564794618000) (lf 8264952078723155656732) (lf 105564794618000) (lf 105564794618000)) (node (lf 136354476007638) (lf 119852807913544) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599029) (lf 115461539463250) (lf 16980599029) (lf 16980599029))) (node (node (lf 46730922074131) (lf 878304194132918326) (lf 1044953872215113770) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 122605478772748) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 801715504489578504) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 1044950569250865212) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 138553498501216) (lf 68723839311901) (lf 68723839311901)) (node (lf 138554170441900) (lf 860280998322323492) (lf 138554170441900) (lf 138554170441900)) (node (lf 3522881) (lf 891806189405683724) (lf 3522881) (lf 3522881))) (node (node (lf 10773348923200854310916) (lf 94563637493784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519691862294538) (lf 837768492375031860) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880247) (lf 1044940128856637490) (lf 16577880247) (lf 16577880247)) (node (lf 3178869) (lf 828743699323617300) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1044916484390289428) (lf 1335431)) (node (lf 1035927981061849222) (lf 1135012667535654936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 98963563380788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775325369) (lf 14965882940) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140973575) (lf 1335368) (lf 9002956954059747770404) (lf 1140973575)) (node (lf 1482805) (lf 1008892084880998428) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 1117015860944044116) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 738665108095467528) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1098976173398655026) (lf 1237015)) (node (lf 35737953542169) (lf 113262180548666) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892455) (lf 122608834625548) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1098953083654209544) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 136349106503696) (lf 127557845188676) (lf 778255)) (node (lf 11806492703664705601592) (lf 837764094328520748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7718199347) (lf 1004400584578973734) (lf 7718199347) (lf 7718199347)) (node (lf 3440975) (lf 115454224334860) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630814725) (lf 107212048302096) (lf 9003056024455457079316) (lf 4630814725)) (node (lf 33538124898341) (lf 100066027552796) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 102260219117626) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854496202495295672) (lf 14967046212) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10035172900632860393480) (lf 917571) (lf 118758396362790) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 1134992876326748188) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827035) (lf 122604673400840) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 7305577260705321746440) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598996) (lf 981897981551394894) (lf 972886383511781432) (lf 10330428900450345598996)) (node (lf 1531963) (lf 13825065032) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 134148203995148) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 118756383358984) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1134986279256752144) (lf 1099005860212703306) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 1116987273641525292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 112434676557187077582389332) (lf 1098983323579875366) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539291) (lf 1098993765584617484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355901063) (lf 119859854393368) (lf 801730898189238308) (lf 13355901063)) (node (lf 11745452175) (lf 774704902646890524) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415255) (lf 981890277923520576) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1098987168514957382) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 878301994572759086) (lf 1098971775351881770) (lf 5570453523)) (node (lf 828761849185206420) (lf 100067235512366) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 942183) (lf 74773166637064) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14496071740) (lf 14698111115)) (node (lf 68723839311931) (lf 16643981396) (lf 68723839311931) (lf 68723839311931)) (node (lf 13355992209000575352874) (lf 81370236403732) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3277113) (lf 90164517175308) (lf 3277113) (lf 3277113))) (node (node (lf 15101075617) (lf 12885426200) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 9150512897748741242926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117027414004498612) (lf 860288695843356722) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3211625) (lf 972868788909555732) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138699) (lf 1116999920441557020) (lf 1044925280483246116) (lf 1138699)) (node (lf 32439284441139) (lf 837755297430192156) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626206978131) (lf 138546787287112) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056887) (lf 1098993765584724050) (lf 1056887) (lf 1056887))) (node (node (lf 46732801155093) (lf 107214598209590) (lf 972878686527619122) (lf 46732801155093)) (node (lf 135802102669491) (lf 123157382692916) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 105014500835340) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 9002812823478508863496) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 6641530507245635469328) (lf 134154915053628) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 783720897994670124) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449960527) (lf 105014366797860) (lf 7449960527) (lf 7449960527)) (node (lf 3227973) (lf 1044928579017981964) (lf 3227973) (lf 3227973))) (node (node (lf 810742502000967812) (lf 864790088797028376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 43435743043599) (lf 864790089333997620) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150697582724241866934) (lf 105015709040696) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3342709) (lf 7748461254658811691028) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 81368424349716) (lf 155655)) (node (lf 1368103) (lf 98963563118616) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 9150449850652492824628) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259515496) (lf 1004418177973239864) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033517067) (lf 12080930868) (lf 118758262210596) (lf 5033517067)) (node (lf 102816619602099) (lf 9150422815860589019164) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357895706) (lf 1135043453861691464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 127557845901416) (lf 1007711) (lf 1007711))) (node (node (lf 83418980840614172431630340) (lf 1135014320695902262) (lf 1098976173398392882) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 105015306240012) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 972878683709046792) (lf 3326229) (lf 3326229))) (node (node (lf 10537353364) (lf 98965710602256) (lf 945864778902454340) (lf 10537353364)) (node (lf 1564735) (lf 7600869300864496861228) (lf 1564735) (lf 1564735)) (node (lf 16040911023) (lf 1004411579561197604) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 101159096745996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 10939924496) (lf 9002902902068126203924) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 117653516222488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605092909203) (lf 864791189650931766) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641238713) (lf 134153237332028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301985295) (lf 13826023502) (lf 9003056033251550101540) (lf 5301985295)) (node (lf 33538661834789) (lf 7896134290838605381660) (lf 33538661834789) (lf 33538661834789)) (node (lf 12839492374438441861204) (lf 1135026961187209306) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958079) (lf 74771354189832) (lf 1958079) (lf 1958079))) (node (node (lf 5838659603) (lf 113262784528456) (lf 118759604322360) (lf 5838659603)) (node (lf 11511308769138242387992) (lf 136351925076026) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 6912794663) (lf 122609640030220) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1098953083654275080) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 7084360451406527102992) (lf 1044943972181033030) (lf 1564833)) (node (lf 17248559289) (lf 864785691287486508) (lf 17248559289) (lf 17248559289)) (node (lf 16577880275) (lf 91265841004582) (lf 16577880275) (lf 16577880275)) (node (lf 3227987) (lf 108856349327372) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 1597464) (lf 6789167521225479897124) (lf 1105927)) (node (lf 1351112876580225036) (lf 10469670940) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12544200348022960848916) (lf 8265105217603160948794) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255135803) (lf 134153237332036) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 16913031292) (lf 828755794488393770) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 102266124582956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401457348640) (lf 1004393985495842824) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249018081) (lf 9002677715489687502856) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 117660831105108) (lf 972892980581646392) (lf 3959660571)) (node (lf 138001260109995) (lf 917576) (lf 138001260109995) (lf 138001260109995)) (node (lf 136355080093924) (lf 828743699524943892) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522863) (lf 9003056017858387312648) (lf 3522863) (lf 3522863))) (node (node (lf 2214797329) (lf 774704900767711256) (lf 1098993765584699474) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 981879282807242796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 112434676557187076642734132) (lf 105014769451050) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3375457) (lf 6567779561946705330196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133315338247) (lf 10469269532) (lf 9002812838871671652388) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 9150359765465805717532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 9298167925027583557696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 6376095818) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 8560181056392919564330) (lf 12013723795)) (node (lf 1098979476296204436) (lf 117659421818926) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1925349) (lf 74773166784520) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 765686707470549000) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 1135030264486920288) (lf 108857825738812) (lf 51129237069837)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072811) (lf 118757188689940) (lf 2072811) (lf 2072811)) (node (lf 3277117) (lf 1098968476816801804) (lf 3277117) (lf 3277117))) (node (node (lf 1351843) (lf 14630469656) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 819754093865517108) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 1004411580500721714) (lf 8121147447) (lf 8121147447)) (node (lf 3375473) (lf 8560054943508725055508) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 81370034962452) (lf 1106053)) (node (lf 10847144912192639614982) (lf 963870381587218456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190289) (lf 98963563282484) (lf 15101190289) (lf 15101190289)) (node (lf 13872528070710259417144) (lf 1044940129259290680) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 24740957921293) (lf 12483584058) (lf 891802892347424804) (lf 24740957921293)) (node (lf 133603213615283) (lf 864776895999770652) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331868826) (lf 981902372551442516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 134155385634932) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 927848738104918074) (lf 9002902918560800620594) (lf 99516339626117)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 12818284556) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 74771354583048) (lf 3473689) (lf 3473689))) (node (node (lf 270351) (lf 9664266256) (lf 1098987168514752580) (lf 270351)) (node (lf 516143) (lf 9297969755648862617644) (lf 516143) (lf 516143)) (node (lf 202317723713640) (lf 122610043355172) (lf 202317723713640) (lf 202317723713640)) (node (lf 3162443) (lf 945857082320945164) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 878304191582781456) (lf 945837291782946836) (lf 2483101701)) (node (lf 102815948431499) (lf 136347495596056) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970752647314) (lf 864793387868880954) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956054201) (lf 12818399300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706443) (lf 14362894422) (lf 9002776811174164250662) (lf 13892706443)) (node (lf 64324987412517) (lf 85769423847452) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441811996) (lf 122605479125012) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067569) (lf 1044909887320064008) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 123158389325896) (lf 891813885987291192) (lf 12282159239)) (node (lf 136902151184565) (lf 12885590080) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638257831) (lf 12818546700) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 891787499184635912) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 810727105280507920) (lf 1044953874094161990) (lf 1564827)) (node (lf 614467) (lf 864785693971841068) (lf 614467) (lf 614467)) (node (lf 16309182643) (lf 122606687174694) (lf 16309182643) (lf 16309182643)) (node (lf 3408215) (lf 134148203773964) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764917767) (lf 107215269134360) (lf 7748398213060121411620) (lf 4764917767)) (node (lf 1417381) (lf 10469900316) (lf 1417381) (lf 1417381)) (node (lf 12618104422856248672278) (lf 9298276008120105762874) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 122608834658374) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 927836092177694764) (lf 8560118005998136262698) (lf 1543675923)) (node (lf 99517816152213) (lf 11543412780) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821465) (lf 105012487749640) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 738665109706276872) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 13087146068) (lf 1044953873154637880) (lf 10537361555)) (node (lf 1126004372998078634) (lf 123159127523406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16644907236) (lf 122605479100436) (lf 16644907236) (lf 16644907236)) (node (lf 3309875) (lf 118757188075532) (lf 3309875) (lf 3309875))) (node (node (lf 6509830161) (lf 1008892084880637976) (lf 1099005866923688040) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1135001672419541036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104933028069) (lf 1004411579963850794) (lf 139104933028069) (lf 139104933028069)) (node (lf 3490145) (lf 7748371182666264117268) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143286557491204) (lf 878304192388087836) (lf 972878685588095012) (lf 9740205143286557491204)) (node (lf 12953428113) (lf 7084360458003596869660) (lf 12953428113) (lf 12953428113)) (node (lf 15034163414) (lf 113255335444552) (lf 15034163414) (lf 15034163414)) (node (lf 14020102025499227422780) (lf 134155384815690) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161436819) (lf 98966985834548) (lf 8560235099588448108586) (lf 14161436819)) (node (lf 65424767508519) (lf 138550143057966) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925351) (lf 1099000913752653832) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 765686709618032648) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 702640708586242064) (lf 127550328750140) (lf 51129237020685)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980418733) (lf 1098983322371915796) (lf 16980418733) (lf 16980418733)) (node (lf 3440961) (lf 118758396182540) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 16912449560) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 7084387492795500675124) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130775) (lf 118760075051058) (lf 16712130775) (lf 16712130775)) (node (lf 3482023) (lf 972875385979420692) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 945837291111743508) (lf 1597573)) (node (lf 819750800901554310) (lf 1008911876090232856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618231379) (lf 963869282075836468) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 14965833788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9887652997285959254020) (lf 12885450816) (lf 972892979239469092) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 9298023790048298139676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 119854284357716) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 134148203995228) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 981886984287633466) (lf 118759201931314) (lf 98966046916740)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 2007269) (lf 6375899148) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 118756383096840) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 119856431841296) (lf 1044950569250865220) (lf 778267)) (node (lf 1564847) (lf 7084387488397454164012) (lf 1564847) (lf 1564847)) (node (lf 1990771) (lf 1099000915631702052) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 1098979471933243404) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 1098997066267262996) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 94568469331996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 864793390553235514) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812229816) (lf 115455096930372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 15033983072) (lf 972878685722312742) (lf 1187857)) (node (lf 64325524332597) (lf 8265123215508996046876) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 122609640030271) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 6789068426640514777096) (lf 8658034785) (lf 8658034785))) (node (node (lf 13745439023113) (lf 138551552344136) (lf 1044936275599589432) (lf 13745439023113)) (node (lf 136351858475188) (lf 12885819456) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781927) (lf 127550328922124) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 945830694713180168) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 8043708236831480463376) (lf 115454895603786) (lf 1826967)) (node (lf 11953940565910847266882) (lf 94563637723180) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68727597867061) (lf 122610043371558) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359067) (lf 118761349333004) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 13086916632) (lf 9002776810074652622884) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 6715389547731715719196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 1135012667535720512) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 108858027245638) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570224147) (lf 981891932693938220) (lf 118758664798250) (lf 5570224147)) (node (lf 134702591025317) (lf 136350985551916) (lf 134702591025317) (lf 134702591025317)) (node (lf 876645) (lf 122604673859592) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 7748371176069194350600) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 108856349327420) (lf 12550627475)) (node (lf 35738222026805) (lf 14630469716) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255266891) (lf 891817739512496148) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 801730896981164044) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 12080021528) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 9298276000423524368428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135043461982863588) (lf 93464864456746) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3260771) (lf 9002749779680795328532) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9195012228) (lf 85767544397852) (lf 90164517371940) (lf 9195012228)) (node (lf 12886327440) (lf 810733702350274588) (lf 12886327440) (lf 12886327440)) (node (lf 16644833497) (lf 123151745450056) (lf 16644833497) (lf 16644833497)) (node (lf 17249050869) (lf 115455097012306) (lf 17249050869) (lf 17249050869))) (node (node (lf 29139004497941) (lf 878307492667850806) (lf 1044928579018391594) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 12080185396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 105014366601228) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 972875385174114312) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 1008885487810838544) (lf 1098993765584617532) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 16643981424) (lf 33538661785629) (lf 33538661785629)) (node (lf 1957999) (lf 765702102982148132) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 945849385739436044) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 1116987273641295896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 7896044232040197341236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781975) (lf 1098983324385181746) (lf 16577781975) (lf 16577781975)) (node (lf 3195253) (lf 828743699860488212) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1098959680724041748) (lf 1597575)) (node (lf 8486322024707295297670) (lf 5637734424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 1135006070466052148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283625) (lf 122609640030268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 1597512) (lf 118758262407204) (lf 3154255887)) (node (lf 33538930286643) (lf 85769423749148) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057749) (lf 1135030259721961556) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 765686706262343688) (lf 2023663) (lf 2023663))) (node (node (lf 1677910035) (lf 107214866874426) (lf 9003056040948131495986) (lf 1677910035)) (node (lf 66524816023605) (lf 12482936890) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449944167) (lf 12818399244) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 945830694041976840) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 134154915053636) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 8264979109117012951084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577896691) (lf 860288695038050342) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 14496006156) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 6272640672762163413028) (lf 10000343173)) (node (lf 24741897609229) (lf 102265050841116) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045637) (lf 1116994970222919738) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 6376095812) (lf 2056315) (lf 2056315))) (node (node (lf 1224988445433233416) (lf 1597552) (lf 6789203553321033809962) (lf 1224988445433233416)) (node (lf 33538661720085) (lf 9298275991627431346204) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827031) (lf 860268901815189512) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 7748299118475156291592) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 891813887463702584) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 688200) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642313) (lf 134155384815628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 1044953869933412360) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 8265123208911926280208) (lf 118761349414994) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 1135001672419442732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 112434676557187077582389300) (lf 1099000915765919782) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3178845) (lf 14496268300) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13356032135) (lf 123158389325848) (lf 7305712384087305895972) (lf 13356032135)) (node (lf 16040452267) (lf 7600833263271384809500) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 1008911876090396736) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 1099000917913403462) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10134659219) (lf 927848737299611694) (lf 891806189405896746) (lf 10134659219)) (node (lf 1098979476296319140) (lf 105564793733166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 942187) (lf 122604673908744) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 9002749773083725561864) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 119859854573658) (lf 6174572604) (lf 14698373275)) (node (lf 33539064504365) (lf 16912449620) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958123) (lf 122605479215124) (lf 1958123) (lf 1958123)) (node (lf 3359035) (lf 945846087204503564) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 589848) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 9298086850338686091310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135041812513980596) (lf 105015306321970) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3309929) (lf 9002758786880050085908) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812045835) (lf 11544059948) (lf 1098968476816998436) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 7600896313666168111132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133398278171) (lf 1008923970718318664) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056879) (lf 1099000918718709842) (lf 1056879) (lf 1056879))) (node (node (lf 46732801187861) (lf 981891933365026870) (lf 9002839868166017318962) (lf 46732801187861)) (node (lf 101717107859607) (lf 12080513076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 91265840758796) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 828737102253850632) (lf 3522833) (lf 3522833))) (node (node (lf 87971467575444) (lf 702640711539064848) (lf 127550328897596) (lf 87971467575444)) (node (lf 95507501207548606221221916) (lf 6715425585324827770924) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449731119) (lf 90166329311268) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 1098971775351734284) (lf 3260741) (lf 3260741))) (node (node (lf 1026919682631049378) (lf 98960878764056) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12322920488879339945998) (lf 7600923348458071916596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 891817741928415288) (lf 2039929) (lf 2039929)) (node (lf 3252619) (lf 972878684514353172) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p31002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5da955c43d23294aa6222843d232d1ede35b84b72546105c3db87b9103620543e387af0992063422752a78a22152a38ec7770e394a960e8927ca5470534323841709094a86327834e899b12cc26650bd9fba42f40b68f6ea53f181c94ec7cb100b201c40252998966071425084c89d5b3ab44ee831913b13ab6191831b160d3a6e94c8ead02e205cc74d4ead9d8605b4756529b8a5e151a94cceb91d4a05bc78c5297807e01c294ac519049e0802949c26304e14a3e81d91a30876471a216c5af08592e8e94789ec94cf2e8c54a8a8706b2299a948cd711cfe10ec7255177a02645dc21d9162885b03bc216527d89661afc264922514212e8e93e8bb106b62e8a1a8c39306a14a3e59c831716294a36072842ea517005c00f8070a513006c0385287897e12ec238528580a60872941c4bd097e10a2940c5370a661aa293fc22d069d0a0e0f28282a4fb0d941b88c38a4f70ed4072842ca4f3193c1a84fcfa4f23f3c2198fd2a4f3110421d909887531b141d45277876a10b293ac523009a150c03792738fbe1bae3e286eaa4e300fc03b51f783d214bc10c4745a3ee1d12937c09f04b149b60e9926886a70e4c1a9526b8726193c1a9526982a60612933c6ad0b6e19b28d7c5070a8546262c385830a010ee61d583b8980f078c040822a97d72fac8ce83e523112fae1f383e3235d28367c881391e9d28261f38507077927e650689f914122f941918bea94130c5c18d8c0693f3283450489f9063227f2932c6970d1a18ea931c3930b4216941a7526183c6021c11547818f8a1e0292fc51b0bb11c163e28704a4bb0eac0b79215228e496e3c187078ed21c1a7a2cf371e8a10e4791525989de13c432d4a1b8a72286a92bc5110a5e48ca92ac69d0d321a5c109830d0366099a888c69d0d32085413350eba2220cfc875525387221b2c0ee83a8a4a31aec927c57b0f9a1fbc3f68590a49b15ec1c7809f04ad492e40988150fd10e86358838903a20dcc1d052498af61642923c6b3073d132e25986bb099548fe0f382db247d491639d8726a48748cc36086a88c5b0ecc26084bf07bd186e30d862d0d51490604382288e9320343a4523f8086080a91ec0ef08610bd61c682f48dbf1b7c3bd52218712488291dc0310775086e0f4805f04c6086a91cc2f9143548de40d8744a46b1f2438ac8150e2948ce32586490a0148c60f4821a943707a450d522d87220ea2915c5130c4e151a913c57b0b2548963b987cf8fa21f3a910c1d107454876323814d0681486e25e83930cb21aa28a8c5af01de0a5a0c4c59f0a0217b42ee4187830e06840c45147856211140698108a28b14240fb480f8a4e01441e6478583ea1b9e03687290dbf203c37343b7876e487231ed06f244245421dbc3b71e0e146483781df0dbe145c8a885030f0a0edc783913307ce1b7c8a283af0a06489231cc63d0d1e18e236fc03122651b468f98778876f3e44281851722a21b44899921b076e1e0436f872f0a3241bc91381f50486449a368d133245641bc01e83ab03be145c8a885030da200fc7ff82c5242a1e0436f872f03ed1b46915906f007a077c368851722a2140c27684eb0052451c3c086df0e5e07dc16282af245a3ffa917c1df058208f40fc522d81c643f28a3c3ab242a0efc7ff843901ca451a915c6d12453010490c46d18da2489e28c906f007a44ca368c6d1244e1464837522780a642dc0f0851722a2140c3c2d22103ed1b4602a913d008e006c899872f0dbe1e0439386d10f0a148c1d6851722a2140c27584e907c20f341de844b087210b48a352258e5e1b7c3c083baa4471e0436f872f03e948861609126a43f17ec0998308a437486c90ec511229d486e00c801107ce3c1c90cc0c900e91e3e3c7880d0ef1485e3c7880d0e4d0ede1d583b7087e453290ac50b007611141df52138b5a196414c5211887a0354084520f8bf604cc232520d838a067c264871f10361f1a905c10924131cb4381c7e50e05481e309861f0d51481609185e50282480e307811b8e221f4440441158a2a07fa03dc11b0026045203cc07b001e01e2900c54523ff186431586a88caf195c1a751fd8a02162c2d086a8a3f7038406f81baa3b313042c484088e7307b416991d88dc71b8c39c478b8f8a1e2a8fcc68b0b2620648fbc81b0fcd47d6406878ea3e71b443c251f181c6045a8f7c785101a1f6a39dc80d0e751ea601081188db71b6c3d447dd8a861b5636a87dca3db039408951eb8042044a3a6c6db0e991e1e36a878683fb079c16a81fca3d3145410047978d5e164a3a5c1e703f91cf636f87968e6b1cd4407873c8403079c1004733901a1cca39fc74b0ffe1cfa102c1e70409479e2928542a3cb03148f1c7cd0df71fbc37d51e1825a04c401451df825e04ac0144c29813e030a50dc05f043928461c483a08bc30b2c07182968bb7178427485da941b284450d8321062a283250dca1118520c4c50d4a11863e0c4418e8a10a3bb0d7c61951dba26610cc8a351d981c6169414b51d7834606ac0c251d5834a06b40c2514ba2aa0b0483850ff887e10cc8a54f2d87c20f9c79641f583be07d27c1d0ff23ae47527adcf831eb60abc7d251d7a3ae41fc1509106a1ff43fc15b829f0566419a8ebc2a50576416a8ead1d521ff43fc15582c120b143fe83a82a721fd475683490fb055e44b28e9c1d1073d) (ReplayFast.packedGroup 6 0x54c9355355899a4d4e9668142a6a3039408b534f8be61aa29a6c57f07fd16a62d486a884af15fc12b534b83aa49a29a4c04304094d1e2a193458daa1ca29a1c7730f9e13329a0c037012d4c1e1ba9306a67f1a7c133533d8d624b4a99dc1470c860d0a99cc56304654cde3598a110cde4cd63f2876ca6671f5c998c7b108a14cbe03580c2a65b03cc09d52e3a5c61642995c1cf00d64ca626692cd028149d635d927524c14c3e35e930ea64f1c3437c53258e621e0a991c06b018a4c868f184cca63f477c185531d814e100298dc1c3094649f298cc659091d4c5e1e185e902521142978c57925e14c56050840107ca164a989ca1125ee0302988c57b261f4bf4986d2e50b214c2e0af84908e3b1c7440b530980a648c2983c6b314214c1628c81fea607055424853018a720f7296fc643141215ec11187e7246e1d7c96f8256a5ff057c32c84908f7b03e40bb459582761c4c3de458f8b2a19fc2c752fd83864bee35e8a10a5f3088c12b52f78dfa1dca97ac6bf14214bce0208202a5e302841ff52ef8df6030a976d2e30b254bae289854aa5d31fb42c952e78af20f0c20052e58eea1fca971d2d909994b86388877287d30f0c1f452df832a0d0a96ec41709094b6e96992d98f9e1fc296bc6ff01854b563cd86f6a5a3032403c52c78afe0962961c0c30dfe164a951c7a525a149fe96992758cde49be3f287c8a4bb478c06147438e86205a92bc199018547968f29260a48f067c3ec52418182164437fc6ff0fe548ee00c8070a45f142c961520d8142030a8e9c6b1228f128c969514581de16bc14c4c29896648323dbc5e50f6d2e8e1f292748f0b00bc3c244c98d6e1322504c6af249120861c992c6903f12d4951481d8062282240dc38f24dd20661cb927e902b3ab45d1481383d2495a406c389248d201e1d5923a8fff00ec92e47f98ab649023f7c50d245d1f460ef91448f8b00ec8a3427f83ca09fa0f8c1df03e10e8e1c483a284af0e3c12b422b83c608aa114c1e304510fde1d783f68f77073461443c7875a0f1a1e6c3ad07990bde1c682f6841f0784107420d83c2083212cc38f04b10fce1d783f283ef077c0fb41f383be07ca113c1e3044d07e60ef81f8850b0794142428183ca0a023bbc38923a50e7e1c4839e873b0e241ce43bb87560eea1dfc3ab077d10861d8842087930eb41e443cb875a0f2a1e7c3ad079d10761d8841c883f0ec420f4487896a121a1ffc4b907fd1c863bb87208eeb1ddc3ba475b8eee1d6a3a3c7770e8d1d0e3bb87428e271ddc38946ff8eee1bfa0cfc7d1033d1c6e3e8871a8f431f443d047698fa21eea37ec7d10df91c463e88710801b1da400647318ed21cc237ac7690de91bb63b486ec8ea31da43a846dd8f8a1b72379c7c50de51fb63f787ec8f3f1fbc3cf47ab900e1eaa3a9c8070ea51ec640387b08fcb205440947b9902a1ee23b0c8150ec11d0640a87408fab206c3ea46e190361b823d6c81b0f591e6e40d879a8ebf206c3af475590361d523f1c7e50ff11f0e3f287c28ecf1f943b3475d8fca1d723e0c7ff0f811e4e3ff87928ecb1ffc3b246f18ffe1bc2392c80d0e491b3e40686ce8f4b20343d2468b90421a2a3ecc81f0d151f5e40e868a8fab2064345455d8fc61572271c7d709c51c963ea84e28e471f64271419f8e46067a390c725033d1c7e390819e8dc31c7c0cf400d8dc2003236ec6dd00191b6636c800c8daf1b5c00646d38da60032367c6cf00190d061c5834086870e2c1a14485896a1212226c4b70899113e25b844e88a312dc2284401897210021f8c3af07e10fd61d783f487df0ebc1f744238762108a969c4b30991131625984c4898f12cc263425d83d6097295bc1d1256d4a861c992a087530e441d4528583d24a1293cc39324f14a361da928ca47314e491c5261839e132a910c6bf244144462ad9260816302c4888523d8b5e48f290ac3ab2429484e0f69212a43b0e2c90e411583ce0452407c3ad101d195e1c9865683fb010c0fe4267872e099a101c1e7040507fe0f381fe88131304204423183d608c211ac1eb046908ce0f58232891712f424545e183da1782183c395060d0c2e1ca830a861b0e541864429876a10a21aac39306a90d3e1c9834e869b0e4c1a6421d83d2087210cc1e90431087e0f4821e846f07ac11b429383da0a4a14bc1ed052d10c61da843088570ed4215421783d2085a1eec3b307b911a625f846888cf12fc2334465897e1192182c39506090c261ca8308853707b414d429583da0a5214cc1ed053108e60f5823887bf0ecc1ef43db87660f6a1ebc3b307ad0f661d983d8885f0ed42174461897e1182231c4bf08c5134e25d84d2891f12f4247448d897a1232248c4bd09214af61d992bca5070ed4941523f8a3648fa907c4bf241d45460f69150a43f0e5490f52d18fea170a967c13d259b1f2c386c8070e19086e29c821aa59700ec1de52c9a4b60ef23d9c7d10f651d5e4038756a58f08b41a652c582a605fa961c5c3077a4b063c087fa84bb09740448234a57f1c143fd52bd80be14e41ef40ad816202b401443bd87560ef295dc01709d6080295cc4f3003e48c295bc4b30d7e1322956c6bf094203e494c923525594ad695a843d0872406295ad02d088a464a959cb2b13be0c5c58452b18c9a19e2216c3b508594abe1b884a125494ab60e1835b028e)) (q (ReplayFast.packedGroup 6 0x252a1fd40919a5502ea048cd8a68f50246644e878f02201a6dec2a71c2536e63d987d89b6b139410c4cfd99fa27da6d8c395072220526d5c55b07e5369628493470fa1368e25c80a7033d1b4e3c386d29b371b743974d73872a0e5c29c805f043d35067048e8b0c0a3a1a67ec395072e47da662c4ef0032087a4fbcda513ee35cc01e850f1b72366c6a0940b053a50fc219843f1b6a36c46de85a31b46505467e8dab03f21cbc3c083bb07c63312a1fc9f71ae600f4287940b053a0efc3c18731287d511e04194458e5e1bcc04b54438ba211daa1ec523078d366e6cd8db908823692a1dc0870ab60fd29ffc083012d366e6cd8db8988b0d6c1ba8c449b37366c4fb8d730072502c14e93ff28761cba9ffc9f71ae6502c14e943d27fd51063138338a87f50f40fc543b8e0a50ec084543d99fa368aa1dc1711b4550e62d185d69b3703540698db11b3650ce1c983951b7703bc2d7829a9b3f07c439580949b330004001822b0e7e0a1267ec9f71ae608ec11e8d989763092ca1b4b95872e0e4413b4a578a3608024fbccfd2872367ca19940b0726069c0d783950722368c5d889f705b635040bf816d14ae296452d831906ba299c2e88a6893ef50cc67e8da31762069c0d789f71a8205fc0b68a3693ef36f4a198cfd176250e46cf86950d46010c5ca8dbb0c6a18144fb4b95a86647a24fbcb9513ed2ec61208d98972b0e541c88bb1062e2e52a1cd43328160b5c16482d51b4636f46cd8d4119fa36940b6859b01a6502c14e87c50e021d24142833f1b333664a1bc393072e4ce2a1ac319062e041c95f85c2a867502c0fd9294a863169414a542f86b62feaa16c081012d1cae378872aa8570e541c88629066950a65378a6d06ba29e2a13c5ff066950961f28523283f01341e652098072041c90481f6a82f0f8429191aea82b114c93d541388a6504629683dca81b167406e8420a8170e54a08940d1b36502c578540f83f2170c3f1872ca81b50346b983950722504ca078395072e50445ec839317c62dfc11193391b31503ea088da3072a0e4c5f1833f04963662a06d41107260e54a138d9b281a146ca0781ff17c609246d1833f1b315036a138d9b1b4a5094a088395072236f4a0a8d41283e00ec222941717ca166c141874f0e921c143fa81070b860c8ca06542787260e5414a829309d2004c1015417a8160ac46cd54159b7a0e4c1ca8391274e010ca0b8d9b04060a9428a8d9f066750541995425a84a35cc2878da4a84b140ca11c24f03fd50461ca839106625042a10c59b0b85507e1c98395019a034c1498d9aa82350441c894191b3d3316662941d872e0e440648276a837168c946541993ae0c5c57a54179b7a0e541c88043040614546dd941516020ccc3028d9ea82b1a541ca86a307220cc431a541385425032a08d40b1b3650446b982a71b455046a058d9b072a0e44a078dbd054a5032a07d40b1b360e541c8923f1a820a8ca06c3311b3d502e1c98395052a0a4c9d384e90b4a004c6a082031b7a0b146b95409872a0e5c0298216a80f0e2c32187d497e3501c5fe835d17e1501e1b1836f185d501635e9313839a4c4aa01ca7118220da45f8442789e20f6c21384688b5316b42d454018c8619ba9ffc03903e14ff62f28606a69b029c9a653fb83a606129fcc04b006201bc36f83b8a7ef072c9fac13d0e1a1f2c266531982be4c629d1c6b127454fce3638636a6ab072c0359354a7e31b1c9f652f7a5ee0e8a1a0c1470c860d029f7c5f906194fb60eb84d2a7d71afc9f353e9839e4dba9f3c1cf09990bde2f4812905ed4cee1be822326754f9609185e5089d4f8e13d85b305c94f862518b5e8eb71d6c3e953df8af216429e9c31b27a53d3e0b881731e9d4f7629f8b7aa7b704cc23453d9839605029ebc5e50c154f4e09093d281db03b407481baa7ab06149348151046d4f4e35b932983964ca29e8c1c906de1acc18e839ea79f0e4c0a981baa79b054c1a9536380d64d8a9e5c49f25494f260a880af01194f1e16793488edb0a749d38f8286870d0c3b0c7610ed94e2e9c583baa78b158c11a52f583a24bd29e1c15324f14f062d285dca77f075c93453bd8ed60e8a985d39b02be4c2c1a9454f8faa4d6a2a6c54d09ca153a9ddc22d06a54ee635d81cf26d94c860e7932101854eb69d6815905254ede28b85d8a76b012c10753b380d605029d6d151275a0a528e9c1c523a54ec6320866ea75f1a5c2fa85fb24f6123a9d6c5ad091d1e7e3cf87cca43b09f490e53ab893e072c9d153a98fe216429d3c0e305254e960998466a7474b4c9d0d26f0cd94e7e0e3936ca4ff1ac493f539d876a12329cdc15d0921059e37d816701794e662dd80ff20754e5e357939583824cc604792408f3b4cc43ce53938e421e8a96ad2d501854e4638e8178a71f1c3438f4485829212129c6c6f50f054e2e2a193898daa1dea9c3d17d201a11148ae5385a4de4b4a9c1c70d0ede0e8a9a9c1c501f24d4c94c538189ce13dc2ee537f8a3607fa985d30b04614df63a581ff0022139c11a537b8f621f2a9bcc5130bb94dde07c8174a6eb1ee43e45373942205e49b8c71b0ee54dbe05080c0a6db15e40509240a6d7010c10153698f5a1f1c26653678e8a16429b2c14f02a200a29b1c12102814d860aa8184a6bf168c93d535d840e0c2a9adc7e70b214d6699380c2a6af) (ReplayFast.packedGroup 6 0x1b3aa3bc4770bde11baa3ac52307ca01341e5547385f20872a38c525276951ae29183e50a85041e3838106a7b717ec9ed542b807a07e29e0c035005e3a9a117c22f02b60d326ccc0dd054e0a14a3581f89a47348c26c81f30e4e1cec3a494709a470a046cc874d0e5a07c268fc2d32781340e6838d03054e343a681cd0f2856340c01e850f03f21c9c3a48d1f23ea1ccc06c8d0b05d651d414184df09ba165c2ce820f1a460014a39547581b2002400380dd041e348c26d85a328e74a3423c83f4a8570b64a158d28a8e30a0413f84df001208aaa37c03d0a1e0efaa36c7e3050a1f141b485c4a8d71d24393537383864dcaa34c77f077d519e06e859d084533c66788d0ea8b3368c3ec4d2f8a2e177a678ccf7010a34546838cf1007a143c1538d0303f21cbc38280d328b204242208d2ea8b305c46974d03847608f4a1b8d02a89f0f9c2a14cfd8a1e00f467e421f843e07e2a1fc1cd0d7e4c8aa05c3e700dd50261ae8b82a75318a42ed480b8eea202a9a3c6b90745481627b85d68dc71b8c3c14085810a32b467b4c3386d230ca73dc6cf0e0139661c983950b4a0b4414a4e2f8e6608326bac393072a0b3c9d34cad849e152e1cb839104e10216042850f1a290a8627884e90a9502166ba8cf1010a34541508cac9c53033473d4cad807a0ae40fb872d0fc650cc1ca83911a6a348c21d8d29195a34ec2cc8ead0b8532b61ca83910c4a2052042cd15007a35d41509433195a348c6788d0b010a121c69d4085858a02126f9c6310671121e1c983950b4a0b3414a408583ee166421e80d5076203640f083870e4e1cbc39687a50e0a1f8c21084232422041c2e185c50bca048c320849d029206fc356860f240a20240258769033e1b3c04284869aeb0a846ba8d149bd30d742df4d75872a0e4c9d3829d007a35d43fe8db58e6207da6bac39507264e9c14e941909d2165c2788739286634d46918d3b0872170c2ff854a99fb087c0fb4cb988723812150d43307260e5468a803d05421ce4a0c93a70b2e0a7416587d10e5a1f8c65c4ce98872170a65ccd231a76342c21c86050b850a866788d15007a0a843e8872f0f02485401e87d10e5e1e041d5943307260e546918d3b0876169440e829b19723316009801b243127de21d83be85430e4c1ca829d058a0a542d28d3a843f1cbc3c083be81b327dc6ba8ce90a12331401782a101b2087c14e87d10e5e1e0472c8d1481b30a8406c8d0685430a846ba8cc5005e0364674850913ee38bc6f483e7100e087c3c1829d0e621f42150c083075e35d4662802f00c60364674850903de077c67e89f71ae60e1c15087d10e4e1cbc39491f30dd61e0436a8e591bc238a46598db528b250cc29183cd079636f4367806d0a82150c71a81270af20ff40e380db0d6a067c9d44ddf88f60fd2662c9f701b2377ca2789f68f6b0f946de40d993ee03643da946713ee08ec6628d75047e4d1a3dacd7501b227dc11d8cc50f6a33a428494691cb11ed668a823f1b910366a048d7519d214240ef89f71ae60e1c6f9806303ea1c9c397872923e61bac3c086d51cb232cc7148d151b6a51641d685231b7a517c1e6806d0a86071c09186cf0172036406e87210f6a4f926f9d4091aea33a428489f71be650246ba8ce90a1227dc6b9872f0f02502ca1f89f69be707e41538df2a817502c1dd54698f061cc44fb94091aea33a428481ef19fa0a843e8540993ee50246ba802f007a334aa33d409197133a64fb940928ce33f469a8ce91aea33f44fb823b047e33146ec546799fa35d40f7945299d333f46ba8ce9005e07d467e872f0f02390c72ccd75005e39641dd4d7593ee50246ba9467006200b468a546799a600dc65c54658a4615026daccd3009a38a26bacd751b6a3602a2cccd307ca38a26dacdb513ed35d667e89f71aea364c6dac24f1b6935d64fb8395072e085c007929507260e5c4fb8395043213bc10b80190472141c6b9940928b20eec3c186f51aea0e5c1c8827104ee08ec05b944919ed396667e89f71ae60f9c1f18e58a8c7168c93b546183ee4c941dd4e7b81aa0e4c1ca94330536169473d545f810638baa2ec031077a1b7c036545b80621e0c3bd86ed0daa01bc18d91ae9b6b0e541cb8db4a8b30f841f38cd8840b146c16d82049b6b36d41ca8397042e515e0078200998b0e4c1ca8397046633141185455849a50daa29d4530a12141c6c054539c86143c6c9545185ce0b7ca0cc393072a4f5e071829a9cb7048c9eb881b823604f23a2d2490e8a206a6fac7e30b8537b6a0c8af09b8300f4a2881f69b7b01340374d798bfe27e419a8dfc866713dc2ec42a1853a087c1508d811b7a3782150c29d043e0a846bc8dc11af60ccc150829d043e35e46e08d7b285636326e0c29f1af90a8614e94531b820a9c1508df51bd937de007801b022d37d66fd942b1c4137cea048cce9bdb0ccc7084dc1843e35cc6fb8e5b1b8237d26efd409199537066e0803d1bda07d26e0c23b286e370411e8dde9bdb0f8428b872f0e521e0436a83bd282e17fc2ee85a31bda10cc6f95453853a087c2d982af05763774199c39507220ccaa28c7290daa505aa27c393072a0e5c10b801b053613c410c544d827201ba10fc393072a0e5c14a829309e2006c10f544b87260e5472394311bc1396e1c983951bca50c472d540b87c20f9ca0554498102))) (q (q (ReplayFast.packedGroup 6 0x2c01b8e890a0e10cc1df87790f4a137c26d8693097612fc0d481b10d42020c2ad847b296e10742118007019a198c6ed8df91c3e365c28f8cef007e11d46c786348a3f1dec36a87830e621bb401b850707ce1ba43e885410a3e01bc35a83211cb5198e26f84191c3a33940058433006e3a2428383bf0ef21e9423d8423019a47d404183f10ef61b543bf87c30fc61e0c37a84db0cc636d42de866719a21ba6283944e8cc7020c32fc4bb097e018c01f94a10b7a170c331829d0222058c04984a901424c82005c4bb097e38cca50800a8a4336a495e8e2c8a3f05ac05d86e90125002e72594ad1c7210d42cc8e890a0a32c42588c99001636140ef851f09b637c43ee87f68a3f10d423d85990a0a0ebc6ef87950e7a1f8c36d87230b7a1074211851f0a42148c32f8663024e4cca005c5051c2e378c21a847b0b320ebc65884b10fea1074211800b024e4bcc6ef87950e7a1f8c39185bd0a3e1484291865f0cc64cca979c55b1c3e373270bc4350b3252dc3fac7a50fea37c62de86671c2d326672594ad1c7210d423d8e8901061a4c3508c990c6a37c471683e519ae52fc6d481e100a252c46f18d09006a4bcc6c254b1807e06a40d880e31b1d37c6a568e39010612fc0d481b109824af41ec8da9001e011c00d805503c2335c0168d091bc6363e1658185022134261d794b701ba52c2672cce51c79326625e8c988907120c240924699cb1a8420c86930c66387474484bb0982141c01b94bb077e1e0c3988e8f2972181470594c51b1e33940258d092981363e01f92f31b1e1f4414e82af23e237c2979c2d525e553167448e551b6e52fca61cce5009a0f8428384bb0982530620980b728b9395625f84c11b6e4af472a54bf807e52f60298076a97710fc7474e5f897e13046df92bd1cbd52e6747869b0d2612ec25e843f1932327424a86791941519e07182989cd303242094e1f8a3209349e344199d1252e420c8e1d95563a1220cc4190aa315442198d8b9c7a2aae25d84bf08dd1546a5484bb097e11bc73944198832020ca54855108f638e42838037077e1e0c37a8aab012e325e0b98e1e955708ec1028d8b0486387a4a5c5630ae9154628b8419010652a45558e390a0e00dc1df87790f061dfc8fa86f50f860fd42a8894b012e12b411d8c898cba15d2555c1a9036212f464481851c2e05cc5554c89897a10640d481b10a0e00dc1df877923ea377c4a581851555252e20c8553097612f464a816b192e11f635d92e2883352a47318e691c66141c01b8433077e1de43d285170832519c6f585a505a6177ca5d81731c39106673494a91cc610cc01b8507077e1de41d884bb097e130423e94bd192232244a584190836028ca5f8e4f0a460f1439286cf0abb15f404083ff0f421572a5fc4bb097e13041ec8c7700aa0f9c66f54bd9cd206a40d88495092e52ec0c28ab2a97706a40d88573040a061470e8d8904862982a5cd4a9035206c425e8d6b1abe06046b1847b29722aac2198d54a97335ac0b98d4ea96f11eca3354b58b4a038c1698298a857143ca1546e98dd201b2a59c0510a4e0f2a744c4bb097e11bc74454b18db61b6294ed29d0c1d52be09181cb0d62327e96792d28c5b01543164107820e1e0a64dc4bb097a2acc64d8497193d02962d282988147028c05286cea9574cd433554a5897e12f4a4e5493807a488c1df52bfa57e17129cfc5a50bbd095e0538256840b010c102536b838a34cc96946e98de21ba269fc6bd0af2073469ccd13074534ce96c85929a4f1bc436b4d13a5d21dc2684ce8919ca0f9c71e47e18fc234b267dc7830dda4e7c6de4cf581ca10c265ec2f906611f8669c8cbd0a0e344c3f08cfb19ea00eca5583bd0ef61b54a4985ff007652ac1de87830e0e342469f82c315f5342628b85dd0b4616946998d271a1205c406a82a9021133ee3f08d39294a145ca57803d26d633eaa57ccbd0a0e12ec25f84710bfe524c3ef94a78f020eeaa52d4ad1a4e34e465e8507097612fc69f94a708720ef4a52877aa95b12fc25e94a2a94f1f8401e8cfb28db14649b547e19a72344c65e85070d261a843f0803d007633ec67a946d05b618d494347e19a7232f428394a70fc20ef43bd86d5292636d62ff92868fc30a7469c85070d261a84a558cf5250e17fc31a949305b61f846da8cfaa957111421d8d3f1a4e52a62d19282a94f0a746898cbd0a0e12ec25f946d19f607dc39494a58daa5284a4954a381ca10aaa50c5ff08e1527e3148470a8db0a7416a82d7059233d469f8d09007611142cd80d3077a1de43c1877f0e921c1ca3654238a32508aa4ec3b524794bce28c92f2a937010494a5499858a07da9cfc77b0daa1e0c376877923e6148ca3a804d0a824e7c0364d1d9a3a4af468054978a324d2265ec4bf09820f9c1f08cbd1a3a525602a83d8a927141c25f84c1282e347495e8d010a4a150c1f383d900aa32f2a48c6b10ce5523e36193eca91b1254555548b8cb2057c1a9548986ea0da4509530180be4c02a43c4b3093e16d4264929d0c1552169c485409d9703b493b4eb580a208326efc0831bbd3ace75a82af05623aca75aceb5058a3b2aa41c4df0845482e121920a8843108400383cca9030b0412181f8a4230b0c0b69210a8ff1934245547d84b64f12a3dc4f10439482e15f816d241607e2a3cc083012901fe1d880db00fe) (ReplayFast.packedGroup 6 0x11fa101c3ed2952080c02984e30a42170c71c4521a95200e428484bb097e10ec739949f0a41138e25d84c11cd10fb610180390a12077c02983ad0e4612fc25e86011b52392c162843d1c720ed491e842b2506378c066801b09e2165c71983ed19ae4a14174923105061d34271825b0ab63732300c203007214240798053097e12f422283e1252236fc1da923d08564a0c6fc80cd003613c42cb82ad0c020a0c174821c87db14240ef83ad009a07dc39391f30d9e1c941f694748c03529c3a742038a7a180430182031b0a11146cb420381e612ec25f84bd0c5a191422292911b7e3a3c21582032505191625d84bf097a36a471c842b250638f4101c013003613c42748aa7040518b60db84bf0d4212f43168da91c720ed491e842b25060c2400d947a8c5b11143228e8e8c071804a548e39088239e2290ce070a42338a300c43b0b8710dc7204521a50e04e42ff8ba280a714f423f80530f0a1482029c5211caa0eac029868b103a1dec36a928700a61a2c1f387230bfe46ba290c4bf09821482029c6631c32198c2e18d8700a618022e1c6630fe9014e33180530c5a13c429e85090016170c01c920b29521b9421d8e2c8b8712fc25e80cd01aa10c437240538c5a13cc72f85c30cc6014a2e1c4bf097a16642cd86e5247a1c4a029c53d0cbe526c6c38e5f0a0a1a4c350853d01e600e416280530c0618d43028b0103ee0b8c39694a50fc6170c37240539b5a014c72f949b1b0e31fc3a482c50fee085c282872304b6373c71681df07561c942ad8e4e98ff14143938c970fc300e4a4c462d8c5a36b402987e12452361a3f0cc990e261f84301862d18fe14f432f862d19321c4c28494a50dca00e40fb872f0f0227dc71645c3887a170a64cc62d1b5a014c0db86a104f63264184821c993318b46d69285261232643fa8d869933325c01c82ad0a1209446d6860104b6373c11f808103f21c9c39d87490452137c3fb4c978a7a197a3f0c62d0fc1322e0b689c48e2712fc260871298ff0acc70c4aa7843a0cac2384785888a10ec3c28e5e8fef0ba417c8de701a60a0a3facdad008252f23f0cdad00a651ca3c2d4a90dc91c8e291852515563952389cde7257a3672372c4bf098236cc95e8e528d1712fc2608cdb257a331a32fc00b0c01191634984bb097e1a8431a84708c0712fc2608e01257a3682300c4bf098234722dec7330dc915f617c82948abb00f41dd455387c238f228fc1cf23c9138618e84b1827a4b841cf447f80161f8468c444d8482108e0b98096884312742518c9488374e248d7441980961e121f5c3bf271a025a1e5c74905010f1601f9289022d0ebe1f38806824b1494025820c81b714240fa40d787ce516a027c563046d01260219294801b074435f83a3244a4ada005ce89097e06a40d884b1098210640058d6b1abe32bc0c08d71075e020c2828d55006e10fc1df87790f061dec39991f50dda1bd436a8049001a0fd427085530aae013c6ad92bd0cc6350c661804b07ce02ec36791af00de083c09286010c0a180c345813c809f35c46b58d55035206c40c0800d1ae235ac6aa843f07c212f463a400d809210fc2828037077e1dfc3f1877923e60ebc65784bf096212f423d84811ac60ed491e8d4503ca166c00686010c061c942a983eb0fb21ecc06b844d089e0f8402783ca81af12ec25f84c11916125c5534049897e130429285231a864af46ad400d8b3616f43338d4e8017387420c8e8919ca52b400583ab0a0e00dc00680491cc639bc2198599077e1de406b872503be078c0f28d891ba6387c6f540d7897e130429285231b5e4af47274049806e3a2428383ab295a12fc25884c101060f1465b8e7f01ae10fc1f3881d00921de43c1877b23e61ccc8fa86ed0dea1b541fa83f30176120406d8e53257a36cc292804b28e208349fc85430a82179c2bd81210c06120a06dc523009a0fec06d43c5806e10cc6ef878f077d035ea5692d119c5003670e841919ca002c74494ad001a398c73f8083295a12ec26080d7016e104a06dc3cd0a8601bc30086031b724f9206bc43f006e141c1df87830dea325c049404987ce141c024841a801b137c70e841919ca002c01b8e890a0e12c421983bf0ef21e0c3d286f50a3e32d4737842119be0f9c00684230012001c06b80db078a15f405d816b083702e4a2e416ba7260ffa05dc03702d602ec04943c5897a1304638400d87ce32d401b850708660efc3bd86d50ef21ccc8f984db097e12c4260864508fe0034a3a8e4f257a36bc0259471041a4fe42a1945d0a82179c2bd81210c0602e405d9246801b19141f38cb5006e141c21983bf0ef21e0c27083ab0962197c1e2841b0aba00321e2c4bb097e31fa006c4bf0982106c1e2800d1c9e012c95e8dae8cbf15f432280370a0e10cc1df877f0fc6137c24a85bd0c02180c3ea87d90f8e1c4c0c784cc8843106428f8e6f1c3a339400580371d12141c21983bf0ef21e948f984e109be0eac32f86450cc6393c1f087230842106c1e2855d81461572389c7a107fd1a2e389868a8843137c26d8420878b106c1e286ce8e47198c72794b3297e36ba331c4bf0982525232fc063006e141c21983bf0efe1f0c3f187830dea1de43d284bb097a130420e842300120334093865f191a28940e5813b0e121c3463887ad0f960f84266867d08a1147e70e841919ca)) (q (ReplayFast.packedGroup 6 0x4840e583131bf112c607b836d09614dd6232846102620f6a967c3b5076611828d3c1ed076a16bc28048db91b2236c280518585160c22848c2c32145374e158906093e3072c07c92cf2531271e84883e321151e76050879c8cfb14fc56a46119ba627c44fa80ff138d1836308867d0c193ca679491a707ce46129b4c5b90b6e2d7a933c7cb0f9220143f2860b0d06499a943c467250e11829b1c08904694cce6438c7d0b723042994c0fd148d4bce0e5812125e511fe38a847ea647029c3cec1290f394c86336871d8e3a05da98ac5bb16014c462db85b515f54c2e9c294009c0f0c8c703479d878617a43ce530986ea298a0a1c0f90285349e69380969007200c305481b9036182a983c6b709994bce96784c6a5db0a1c90f47a782660c323c2c1bf0d5a128c9c2949082f71e143d383e502f54b7e094844ea5974b7c9658a76a5bf03dc07c8c1ca59703f45574dd3a596374c52a52cb81ee03e45c45065865a18d273cc1cb038e266272fc6b716ed1e163c28e7920ca429a0bdc17b1cbd370629f8dc08b1b16346dc8610a0cb0ac41629064a57b3b741578efaa56f1ac424f92d2a53b0a1c172479d8f3a1002948c4a306ea1dda944c1cb240536fe35a8dbea50f04b421748598042054442c528582424ca2937c12324dd4a0e1439278a4fb0a1c93c81ab061949d609082f4a4e71244245815924ed49be1e185e508a1200e3f28802a47b1aec2665229824204f27eac6bb098939e63c28fd48f4f1e9c73c52118a7e480a72ac19908012fae5f58e54a1030f9c1f29080a417179c18d860ea4071aec97651e5a71e04f28e0c0eb037546e629383cea35f057c0ab842e8237050408d860aa0bf04cc1854ff188d618ea7f6c8050c0d38be71787269e5b00f47964eb58a4e3ad27e6c1c306ea2032796d2230ab93ace01a9449031b1cac0fa418b82924e449d8417d8c6215320bdc1ef1d663b1c1568efc828705ec0c5817c827f050c0c6813e9def064c0bb4c69858a31a26c2c4a323a649bc6c24ecb8eae0bd2747c0f7202531a6222821e943328641908c689d0b016c10e4e7b93d62cdc18b8b129cf3424c7e682b120bd39ce57b89df01ee290a6edc6b71bb539be02f92309cd3179c9018d629cc7012c6e74e5f9d663b7a72dc5e71b11395679f8f2d1e41394e7988f4707c23c9a727c05d08b60f72720c06b1e8937ae5b88deb166d1fde80e87f7207938f621784689c67179c09092469c5b1adc70fc1cb0999386618e8ac8901f0c8456147358e6a08323c5c7370f16203a70bc1d11bd51e3676f83e321250fa61e183e908a21eb43c64dc18d6a3702703c1c91bd5380618d8ac49bf303dc9fa4df1878611423bbd2b7244a1dda6f5c6bf26861dda6f3d27300d92f365c48bcf0b6e2f326f1c0ed0861376e94e84cc9ba703f45304dcf806201b46e6c6df100d37062f38dbf8b1a183c6dcc8050fd52e966dc836f06ae2e926dccb9706c62eca6dbcac915b20d745634db59cf604225ebc5bb0b722f5a2dec03107ce012c09285bd00d936ce0e9817e9b5f2cec1b38b189b5b52141dd46e3875e1b8c0924da996760df45204da38212002404b4da181a6080a6cecad9146e0dd45644d09803208d20f2c1e51a1136662ce8d989b2f52a47654d8f838e4c8a3a6c0850e9912b621984ac8983124c260444d810211324fbc03b13ed362e01a920a9b131ab4a4347458af61d126c3c5071b81361635786729ad71ac49d54d63838e4d8a6afc6592615356e35e93109a9f0d9c96f4d45894a4e62555c5291555087e287821e80a7141c0294d4380664842696c037077d34761c78da29a33073c93e44c9896613222aec50f0ab9340e1b892fc9a0300bc06d4cef807a4f021a0c369068133960e1930699c7075c9b0481d875620723fcc1e30ff11dde35f8776875f141c1d74cdf8a1e110410f4cdb807e045a66bc03d03ed33462fd93a4998f14a429586a89987169416685dc996f128c93a42f58bce0bd265ac22d291532c68dc91cb08f64702657c155091d326627984eb0a89325e29f88ba98ff01741ec4ba38356068c0c04427803604b42134aab8abe14442804aa78a620f6a43bc0590375216e42d8fef054e3f4242dc2bf0552418242cc11703011fde21f844520711fd6292820c8f4f1e9c15782ad204d1e9e7f682c5221d1e163c2911f058a3fc23c2c2af055a40f23a7c2cb03051d366818d148e4716a414c4713839204f2372c1e9076614e491946a190b2216c28044ad88f652dc25687c10f4d1a2e25090328cc73b6477b82a71e2d197e20b849b205d19162bc80a10ee61dc437e87a10fda4c54061462d8b021402301c6af0b21180605085790801170e0ee86cb09a5087e01e821e8aa71b04319454183aa48b2260c81f26ea131a23fc1c502ed080e2cd828281471adc0e5936927c9014e1f092ca801714f423f800b0b8612fc25e80530b4610c400994bc80a7362c1018aab00a6154c283803b077a1dec36a80a30e461502051caab1ce6170c6c5820300a6154c283803b077a1de41d68e8501aa018c07984bb035206c426080c91a5a06040b78877154a2ab44c080a30d764c822e1cd8b04062aaca6180528a4316942ec43ed8a360b5c0ff400b8a7a0fb40058d0087db080c0298da907c214f41f68507077a1dec36a8db7250e17fca0b44e388f6520c6ef43ed8076) (q (ReplayFast.packedGroup 6 0x49d29c2c5fb27094c762bf931c884f17cc21355318c9a4c0a82fc5fb20bd39be29c8e6e99f70f9467d4483896a120aa1ac311286905ae25c816aa8c33e547c583e11f114e462c48270a0af100c553504b8a6214027bfc1cb27213dde8ae903f20f13d9e83e8fa3047e436a3e0c4a70efb1f043be49cf8192273a7afcf731eee415c1208f5f08723d9a7bbc243047a3ddc21c8f7ea07f143c01e94609eab3d54120903e9ee73dcc825552fa39210ec81e4f73847a090c7b942018a320802a96c53304314b6e35d92db0b21547e5958b490646277a972d2e529f1273e2b989ceaa174f6c23855098a2a1522a50d2a516894bd628483e5009a07da627cac913a60c8c56b49cf939e14a4a8f8beb0abe1a6434883b30a62100c553801d0ada528428049cf8822273ca8e869f0a52547ca8485772a15273e208869f0a52547ca8489cf0d321a4497a49cfaa3e14a42af89cf04da313c5f594d38a62100c2c54c4f8aee2d145a3950713bd2a0e5418c4e939f0c3c2bb89cf2a5654b4a69952f24222b5c5288371167154be59b8a4f06e22b524e7c577139d54b659a8a4d06e22b4aa95cb2b15960dc45215529a5ca4beaa68cea307ce3e226f5cb77166e0c8c4f549cf9bd653444e78b34a9a3385ca685527882211daa92c1c503962712a8fc6990d221044a2186789bd7547c6f54ea99d520f8475751b587ce0f8c8da52e5a5ca53da6d5c0871b552ebe5328baea097412c1208f5c9ed3090c11e8f68a1af3e7c83c823f21ad548e11e8e9ea0af415c8258439209d548621f84331e75547ea8f847d1499547e23e930f1669292e2498a4aaa3b07641d4551b887e087a764c2411d91429e28590a6a64b50ac992855caa330b9c17c82e4aa2f14cc1319230aa2b545475d8ebf08723b1aa8ad515088a10ec79d55159e4e10f478f55138b361712a88c5990b8914a6294950f8a221522a86c11305c9542e5a48b2b168e2d1435c81d125c554262e885528dcf012c0fbc02f0dce07da4bcc5af12f1367e040823f1b3d313ea858a90985f54245458ba706ca30ba50bcc4f142d344e35e8d1325f9542e61a836517595426a84837106b62e62a84ca5d06b229f2a83c6bb03964b8aa82c1c9064653e250bd4d3142d083e35c820f07452e86076842a94cb2e8453283591509540e1118256aa0314fc2c954ff8d3e14c49ba94ca924b213c49254fda05e10e480d54fb8a123acaa7cc6bd07453cb62878f2ca617174416f484fa6160c8c42754f78d7a1642a7acfd525b34b642c754f3839204ea9a1d34324413ec61f18fb08d1703e43455377837e4dda97ac67905b2061a5cfc1d1099b1afc266922525e92a0e5cf8a8306b2298aa78c5d10c6953be2e88636a9db4b9497d4ba186e20d6c5d04b9f86e20d6c5cf4eb3847e3aca0add2a102b649e2627d4d3139f07240e189ce8e3b1c741ae837515051c76625835b157519be32181470e3a19ba492c92510c52a1e627835d06ea2a1a627cabf06b6313aa75c5170a414e8e2da849f274553a62db820f27a1539e22b8134841f202c306405180a2083a3dec4a50f79451e356914687d301ac29f85e502460fa2a72c36106c62a5aa71cff521f60ab483454e183a21332a6fc56f0a0153763f28668936703f42dd844892f303bc21749759e1a0f8c89c497392e625e44d9832112e925e618e831f12f125ce58089a7064625caa5dc28729760d428dcc051237137e635d8df8a9b70d8c53e546587c25192985c84f0632212a492c925062e24128e0c4a3261508be143822e8d4b1a9c35280e72381536635c839ea9af2a4461a836918cd310e1ad8c428b1b14fc35a858ca9ab169414b54d383a253460e281cb1399533e8bd915d07ce3c5aa66c497094231d250cca191809532e29883d683b7076c26954c589ca5312a64cc6b15260da461b4c2b8246048461554c786ae0db41b78a88942f285c0df8a90a98b139c2c5544989e651228d1d1a323a20f848d954c38a7e3d0ca60d1b107c6468292fc5a524bd52fe02c83da9cab17941e18e5508a152f61439279297706ac18454b987ce3aaaa53c31b294d309e0908c26a74b03e425286b1274935ae32183671ad53bde1918ef6a96f0c8ca415487a90e1c22933c5b70d6e499aa58c497029230a277bc37101f2126c77b54a9824617941909388a94f1ab40df80f9103716d440d54a581f22beaa50c5cd0cf123de25093a4909f213c18d88f6a93f0bd43ac87550f9e1c4440084c9027a110c3055499919a232c2804c9f8d62327a3cfc3c30f3e1332263c5290a9111fe25080f9038e01ac26393930f92064c23f479f8f3e4c72a48c01d07b5521e0a486e0a90b13c427b858a9def06fc77b839ea90703e40e48375094a203477bc76f0ee61c3438d8ef6903704842f3881aa8f70c745804a5994b229541ad8b8094b30db41ab8a58a8e70c24183812f2461056e0ad82349d971ac407b84a327491c7e765871ea6431294990545b824227c2a27c5e5280d512627c858a993f072c07e849f193d4fe60e58d88a7eb157c2ba53c182a64ec61438350a75707a40f68306a74b06fc96987cb0f921c3438a8ef79dee04f2933d26725a518b62c2862ca7331ab42da860aa727128407c84c727234b3409d538582664e149ed44b18d7a0c74258538d86f6296a258c1c909614e2607e85b910354e162d7830c9bf3) (ReplayFast.packedGroup 6 0x14343f785990e5e1cb438287e30eba350c6a882cb283237f427881f3041617fc30292a71c85082e6f4832483e7152c11d8cad1b02034419f8de1010a0e541c98dbb1c6a00d43f7872f0e0a350c6a88597053a0b2c6fe80d90e5a1f8c393873b0b3214341d8945f03c216fc0f98725041608a20f9c3970722089456f40d18b2e32b46c08393072a03446f08dbb010a38d401a81f30596121c13f8d511c8e1cbc3828d4283e70e541c980d11bc236ec71a83b1195a3604042803528be165c14e854b047603640f08cb3070e37f40f887270e5e1cb439d86f30ece089c115825504a615640f9820905de0bb436e807f019a0a6c2d28e47070605a40cf87d9073619941c04383870602441bf8665039a491a0f9c393072a2c12068c597053a152c11d8cad1b02036406885551bfa0bac0f984d71a4515560688cad1b0209fc01a8d1484ff165c14e854b047632b46c08395072207e43f794532882391a068c597053a152c11d8cad1b020364393874901a215546fe40d185d60344001827e8aab1c9c2aa87490e76165c14e854b047632b4603822b19e2002416c95110509155639387490b2e0a7406c84df0aaa156414082f307220e4c58c8cb3070e2c9435e854e8b2f32b46c083930b2e509c70982a715e5509e2cb854b1c260cfc6e4c24b1b9135e621e9427281d165e2a5823b195a36041c9839507223784a258dbb010a4e9c14a8e35006a35442cb843d058a35e4a0745bf86ba0c642df55c1872628faadfc2a902da29b2adec393072a0b2c14955118b36391a975c62525d525de0e481cd12ed4c8e2bf9322a3d3010c8f44e2f887234b496095108e6b14442ba44d5810238bc26b84d50e6a08a2717c1f51c5e1c9c26d873b04514d162848d01268a51aa717ce2f03e956ee0ea8182a44b557491294f8ab7305540eb8182ab6f126440f55b580d604ea242c49b09091ee62f784608f5f1ee43d755b3865e48b2a43d4870279161e1cb85870d5156c629683d682b305740ac55af9c4a38542208d4ca9b30b441a853358cda4cd4a6c55ad865a1502ad5d59f092156a61949252902f205c3ba8a10ab4f144c2eb415982b200a2ad2c31b1cd1568e01f91ec891f06b424755a18a5a11a2acfc6510caa1402acec015004a044a8f5c01123d5566e29585f30a0156661358e6e8f1312e425a8788ab2f02dc0395595887e3a0aac9c16f0f2a56463e184a8ab1f093c67c558d806e55fc3c783baab170b3c8f843f7897212d4043855b07ed56262f78632ab0f006c089479384a209ca3c4c78923e61e4c3bc83f100020eeaabfc4b9096a55faac2c59b055e0a02ac1c4b5096e166420e5581803649daa1ec4b9096e50f2abfc08307e155f60b784a8883f12d425b80d5083d55ee1f891f50f7d0a0e2ce8282aaf309349e2537b8866087a38fc02d00d9035e292804b0ef2035c39993b4879748f49bd845081a30bac0f88d230e4e137c1e540cf81a2033c069871eaaef17242e7862ca1cb0e542f886a89d5f017c75750df8bde18d2840d0df21ca0f9477449c7aaee42044e35245930e01ac4eb4eaf8a720f6a3fccedd1e6a3abc778850d006a1fe492281f8aaef3b7476883e11da555d62fb8466a66716a414a4c7ba6664c5460685b718f5503e286940ea62b16d498a45a78b56169c3545573886a4212ab8c439213155be2d0859f0d5105e60e0837d011e05e2334c641093219a2ab6c37314214e86086810f015903c61a880f10cb2194c21452c7a7421312705c0a7258d38267058e0903753a2635f8e88aad71af474455698bda17ac28052278d7a1eec37f9226aacf0e8c0cc876f0e1a4ecaab2c1cd062e4e0c6b154df8ad2537aab1c6c9065e150297bc1cd25ed36e66dc9500a587073405086bd0af24b0a97bd2f70185558609185e50d720e8c3b7870d0f62201438993e5087a182a9d9c1c72765557e97094f8aabb1aec9f3555b8d6a4f9c3e587cd100a1fb430395598d12164aaabc3232441555622f805d07b9554e2f78466a57f142c3e2859b257d55460878186aa7754ec59f554387ae532ca9fc5350d514da66638544a5534da4aa8514397e2550a4bac97522854726219843f23911fdea9f92a90fed55465808b5d0b762deaaa7c53f15fd55360f48266a67f4cfc186554b888240daaa4c41104ed016602c83d8aa8f15eca805545839a2842a04c72b28594ff629f857b28124ff2aa1cc5706ae3102aa0c1cd0d7a191450851bda37a474423d91c8aa031ad4a804e558af21ad429f85930fd61fc43d88e54a40b456c8ba83e71e2939563d08e54a3bb145c902857497eb13c42a24b9da3ba2fd45c4835717392fd61b5835917e947765d591dd18011df63be84aeaa7f54bc8d2549189ea5242466c5792a51232e46588cd005154f627284ef0ae950266dc85928f3b15e43ce4b81970250245c7553b96ba14fc5ad418b83820df4047818aa68715842ba530d8d723a260e893428017002c74452098d7a4c341ce410b8a1e10ec06a9208820b042c0018104aa73307460089ad1a7e304aa9bc51109de158430d85469b37077c0258d9b03e14dae35d936aaa6b0d7451f504b8766412aa99ca8d18620da462c54d794822cec1b48b18957b0d7455e471d8e3a535a635c6bb0d6231aa5b4cb6916ea12745264a4b8942292a3dbc4930f6d497e168925ea30b17d48c252758636))))) (q (q (q (ReplayFast.packedGroup 6 0x230a7cecf9d12ca1aec4b44f9d8d6a1adc4b14f9b839e11f20dbc1b70bc209a4a2f81d5003e13cc1d983b50a8222ac92986c919323e6c10e93db09fa13ac2eb83b3251611c45f59511126e12644964f9b8d1e3e6c8eb830a9f3713f427585d72576009c7cd82df24d20a6a7cdc4fd09d6175c95d8027052e3e0c44445e183aa0ea20dbc269074e3e6c013801f09e6005c2f0821d065206da2f0c187004613e427e8f9d0bc24f0c11b8027002e045c16c86790d3247541334e33838e38ca7cec1d509fa009c01184f9002e0ca408b8ba3030606b40a9823705324cfa461c89911863e6e27584f904d215d2461d5170ae6553443688c3076a22cc444888106ee023c7d08f9d08f63e6a461c1c1114e220445f80a10af2023c92093b90d6a22dc46195ad865e494aa91cea52a463a72acbc57908f94e5e0508579272d21e643c84a50946253243cc879093e21eaa40c879290221ca9f4c7cd0df64fa2ab0d17522fe10cc8b052cf8bde11ac967555988f63ce2aa6c3b528fd545e2c483b301661022a88c3b5237d46a61da9023232a10f480d502387660ed4a8883e1235210ec8115511a38a10ec81c5153a2a60f9c78451bfa37e466c21c91cca9930ed48df919b087640caa63d3db08dd5206421801f002e2094039806b1d7e51b4791843b1d8551b621b84331d753afe1da8ebf1e6e110478f545f82aa4e72a2ec3b323423c8ca2ac3e52315512e1d985770af2102449c54298766027c05094288e9f1b140ea874ea86b0ecc1da8121024650ba8ecc0b323b11d3e3a7854084170a1c1054e2f8a1638baa17c8fd27b6251aa14c93923b22382830c2c120c106de08b8186825f0cb42f8839506120c1c0db812f2a2e1aa2627c5ab08511d6e0e591470eb649d255ecc4f1579509e1ba8422a81f108ca63942ea7470d749d1540586564bb25b4cb69058235e25b4cb691fae0aac7e34b6985520b0c8334a4b94962da29f2c5d30c71135e26b83f2a7b30a1c19d53838946071493f537b95be4c74596534f863a0c4c58353118abe1584354530782420c6c9ec52fd86422bd2738c50f1ce14b6628b85a30bbd3fbe81b8fd1055e3fba96ac2bb056645f2964c5710ad61402954cb39249f2c9c1ae8b7aa48f2dc45ad89eb0d16293a626c6c10c752af65698ac9146e4a4456c4a85a9922af4542837518992af61ad8abc8667139c19940ef81de483a911d087212e10ec7e850a78b4610ba745c69f0d2218ea740c5c90b9e1402738c03d24460ef272cd0a10c0a428a2aac6c90aa9391e5bb832115fd284e50e83631425390e1bd8c3a9c6b17bc2fd83369c53146c16d85de9c4317bc2324e1380760eea6d6c5070a4a36b2704cfa9207e3d826fec1cf260d37be96481049bd32b2c4c1806b13a51e9e2fd87a688370f9c20d83ae9bab033422584309b1b169c2174d8b855e0b041628fea9af335e415682bf220d35e680982a71fe535d614e92a89acb4604222915e9a83070ca7c8d298ee21fb435e93de99bf0c6c6e04b91862e4b922ccc4e709ee177a0dac1b501a1108ea1494c729ca29ea0dcc083084506d60da8def17223594694859928aa37540d381af1c4205fc0b6833f2b8106d666f8599036a06e434a81a7035e0e5435183911cb20b2470486371029337e5c88d651a5216640d381af1c4205fc66f816d1bde3964a198e8b256a0b0c5394cdf8b323884a2a8dd5067e2e446b28d290726069c0d78e2102fe56fa5c8c59928da34a42cc94551baa38841208d751bde0cfc06c81b5072606e40d381af072a0b5470482eb049e2e422ccce211a523a046c685991bde0a9c6a0869d035e090c9bd8cdf1ce23594248941a9a8336347458d291c42143c01e8dc90e5e1e047408be7887e34b22ccc393072a37a47458599053a0b149d38d648b3350cc7388de91d16166421c8085007a143c0da83930372069c0d78395072e0e446a093a7052a0a4c6b284f7019a00845f38c01047250d46ea8e09047e35e26a0d4331ce237a474585990872021401e86950d46362ca0c82cb09e218dc7108243281e4a9c6a04d8ba86639c46f48e8b087202142878d6501aa362a6f4d4331ce2021428783930b6652d46b28e290876362e6c58e208017002cab744bf897e4d3a6f0c5a9053537262869480831f10cc062c50f1a5902fe05f818f0189183e35a876f0ee220143f695590c1d366e1c681210e4136060d583509aa30284a024d43839a34ce05092d50c010d0e1ad92fd028e0d0a691c6c91a2b07649164d098d9256ca67bc04b0a0e0f9ca2e4cd389ca13c42ef4cb38432085c2778d08980f1b242a0474da5b24982395c6c92b591c962b982728ccb16cc33c45bf8652417a2cbc32f0ab3174431c4555865a151e2f8863a890f15ec35d8d332ab90ec635d924f2ab90e6e9888b02870f25e49ed4383882e4f92192c13f03924e0a141c0dd05050bbe0e4956085db1d3467b427f92f2506c16f42558a0e429a048c03503f21cac048425389ea13b42a3422989de139c2a2422783d65532112ccd11cde417a105c5f1061107ce9b2817e81a3384c2a58dc90b2e0a742a5823b195a360406c8393072a034419f8de11b76021471a945f006a0ec40f98e47296a16946a8829b02da0354009801b03e2366c3978cd30de6565c04841f3995a034419f8de1010a360401a8395072636ec71a8597053a) (ReplayFast.packedGroup 6 0x2642eb8027002e0ed42da811322ed0266aa6809908221edc419c01f002e11cc9fe47b787161edc32388331932053425a816b07660ed49ed884b11ba235c474c16b106a253c47e88e58d6a238e29f95a491bb24cc41888f90d6a15e40508e3291af007c00b807307f20e2c6dc80a1038e01ac43a890302420c6c9c78d6290eb0ecc1da853f29863c942198f38909712d40b588611096214c35a85790a7e47e2419c0990822235c205816b10ea20cca47847310aa249c4a0844b0d6a14fcad288fa91af1edc0b5801f0766235c49c849b12823264493853f2986468494b902291af102c04c48c38d2e1996332860a90c70724a7c482d82d60ecc1da88628f6f05ac4af86b5129202641d983b50822102c41c8c99125a24f429f88c3078625549ed88ff2b4a21723aacf691ea9026645f8f9d013225743aa893d2a2e103447283b110711d563db92370af21d540db88e50ae6029c97c88d68f6f15e49ad40998716191c04c84b51f3a577c0b589570faa1f9caef87b69057105c96f47b7aa0224ba04ccf9d02d60264415840d105a15e42bd893911be1edc24981b711f60c64006482d905a22aa431c5e50bce50ba416cf9d0c8e12d41c5816b0f6e124c26287c70faa179c457482b8c8e12d41c5816b106a1edc41685e710561f543e3918c905715e42bd88332a2e20aa04cc14d0c8e12d41c5816b039e55743e380990bca13044314099813205aa431c7d50af215ec8888938813355743e384b50132218c2f387d50af215ec49d951711c5218eaae87cd0fda21f42c84099aaba1f4c3e381cf07660ed404c887d0faa178c234811d0e42027c050886290fb15e42bd886391f6545c46e4099aaba1f1c0e785e70faa15dc2bc857b013206dc18c9224813355743e981cf0766237c20480991b3621222bfc5790afe23a241fc3b3076a17942f395ec87d33eac7dc84391f8905ae1f487cd0fda25a4ae8816b29ee06da3aac1d108f905ae47583e912d205ac928896487d305ac4b2895107d225842498f9d09890fa61f4945f10f90fa60b589652a9a25b41da931912423e740e28369238105ae4a884fd09d624d464c816b0bae25b41f4896128be21f42528027002e0ecc8d1811323510fa60b5896d09fa13ac2eb8c99126a254400f83b3076a126443191a32352104494b8e41107d05ae20589432a9a326449a89692ba2007c00b83b3076a10440b58073120a4f6c1f4416b90c624d400f80170766104441f807300d605ac384cf231e5e0f847a1416b882220fc0e380a102420e34aa68961096a254424d887d277e24840a6816b0dc211ec384932d1d7d1836305860d0bce3cd217ac83b299212d4af387550dc2556417a814d04f64f0c48e55e38bc222629b5c57b26d5556643d95e710760524a6486e0a59b4b3426453fd80e6575a8d5c6b527f920960df81c710493cd647c853f12053cae1da87d5280e1904af14f2982461c4a425c4fd09d613e427983b3076a17942f386a127b6212a4adc57b24211e7e2bf879e92af0ecc1da85e50bce255a05ec6f70179256642a812312750fa61d983b51e5225641e183e912b63cd4035883d1e5620fa79ac3b3076a218c4308f2b8a7e530c23d91aa92b70ecc1da8f2f08f63caa1f4c83912be21741f4896092b313f427584f909e60ecc1da86a112b620dc4ac895500d614fcaac94c29e5313f427584f909e63ca41e186a112b620dc4ac806b0a7e3cd2794c3b31e5157de1918fcca993028404f94c8ab670ed4ad948fb87660ed447d93db127520b61d983b5105957d61378898abe70f941f3918691bb0ecc1da88dd27b6238a457c3b3076a22bc9ed888cabe30d341a781a10d1a48b2a2cc57f28b157beaab8898abdb25549ed88fea9bb53743e455eb8c9e19e22cec375254903762ce80dc815702ac20455e98d664bdaaf3c389071e06dc47355e5813250a2af1c95d26322472af0c6bd0b25577e2bc857b299324fca8b88e6a6e7028441a5111aa2e2382816c57b12812496187892482ef070c0a48176a0531904359866c8457020c11f855b04551d863b0834099d3023c9b94cd783621aa24a9c3b512a6532421b84412325254e1da9019205240b4819847b0866254a3fec50f19ad1d46285859b05061d443fe8ce88e7f17c41834285836e238206ec0dd067e0a1439f9110a927054c1a6542b856650aa492d22d1249377e28794928ddf1bbc8fa8dde92a70ed44a4954d273a517c245895303421a342698878abbb464c21b9018a84f0b0415f9036a81f509ca0755db8d6252c2945d28b0192575a945d28b2bad135601a84d4abb322bc1e188a6abaf13ac27983b3113e15245f54d81850e0c1c18286971b01575624a94aeaba7143c0fa55d18af615e44a1951711d537366e6806eab9f1a5c3468636a9df1b04a7755cd88f650ea028c52700a1572e1da92b5a56a467c81b843b238557264638885141222faae3c5792421571604f81cf0181362e237947708d106de0db826d113135e66c58d78ab870c0410e55c1839e4b6aadfc4b910a956ce42e9319109954461da890b263224b29dcc3b3076a0484091895792024f6c4ab482d905a4f6c41b5241834248b28c6ce2d104506de0db88289b7320f4418853f106615e41d983b511860f0c41b93db105a20c429f86b5104636e490548c387660ed48d8918d086646aa0dbc899036e)) (q (ReplayFast.packedGroup 6 0x1a6433c42f587ce439a0bcc14d028e24b4a2f887282d7478c3dd40998be20c2a011c16b108e008c19182f480470e0c43688ab01320c649e1827b0c9e0ed498c88470046072c0b584c502f24f0433288ff0ee6124c3e784c882f305e427e802709d6005c1d983b50bba045c14b950b2b95199604c815306324f0c011884702d61d3caf744c583961adc2f38121293d02661c188470046072c0b586b702f20c6404c83b3076a244443786652a9a246424984c90f961c3440284c5027a03cc4a9847108962e8c3b184690bce1a3c46144c5908e0c640b5830f0646578a1c1c16b00461adc42383190132131448892992a9a1f2c48c87b10cca27c418d83830ec5199642380990242048c3b144c58632193c1da931902d6008c35b884702f20ecc33283230f6e27c408e928b08e211a434784c48f6f05ac42383230046252424b800c8ccb0c6432783b5263205ac01186b7108e06dc44c86c505ea13141428949286a2384a58809f014e212a262c16b00461adc423817906320ecc1da92990f9620144f89353023a018caeb847108d2178c33242f5836e211c04c816b061e0c6c190888d25721312011c84702f20c6404c816b129a2474af393b92a9a25743ea883b038e532417a88990d8a008c3db830f06360c84916890111e20684941402385ea06dc04c8179123a0c6401184f910f615cc40042f582f21f5441d94c9108e071c18c954d12ba026448e864f277205ac4ab95e7129a1ae4191938911e21edc43d93c112020bd49de47b7896a1eda3eac179063255344ae84b5108e4ee4af38099123a25340b584fd09d613e4279840d24da24fc43d81bf01f205243ea832323ca029c47386b91dee09ac46d47d582f20c64aa6895d01322474936887b0292211c4a680f9037e103449f84b52772579c0db889911ce1b140ec80a7245a0c3c8f243fb806237320bcc3190132009c00f84eb002e05e442b884d2b660fec20881131086326424d807310a6408ca2e4179882205e23dbc0f9290d05e618c809902d6009c00f84eb0046005c0bc8831121615cc41f81c707f624cc4658579014219a435a933082f31edc00f801700e605e41d983b527b60c64aa6816b004e13ac64c88e90faa0fec089866901f21f644af883d1023126c0358ec28fb30ecc29f94c3086640723eac09902d6247c3ea882e82f302640b5801f002e104464c807302f24efc488890b123e20bc42687d580d621d20bcc7b7003e005c208807319320ecc1da93db013205ac01381130cd205e442b95b310c2214c24d94c28cd3009c00b8113290105e604c817907660ed475f80f92042405c81783e3093654421fdc64f0d864f0c0eb81530cf2347c0c1431986320fec4b3816b07660ed43db93db10ca10444b5890710821ad4471893687f722ac04c8669094a22441fd8823109e02640b583b3076a257c3db857927b656cc47f8cdf2a2119a61fd88ab02d616d443c43fb82d6213c25c86ad0c8213f427585d7115616d424c8e930cd2204441691bb07f61f542f391cd0fb2217a411c8ab02d616d43568319109e12e427e84eb0bae02641d983b5123a579c4ab931912ba126433491b310223cac1fd882291230ed498c945f10dd21e627e84eb0bae02641d995111932468a42fc16b076a326479a91bc905b0ecc8d947d987660ed49ed84728aff127c00643198632130c41644c5912236044444319813222440b588ab118e127c26287cb100a1f3c35b884f09720ed498c885f071a179c9cc8319036e15fc3ec86411165217e1da931911fe217c0b586b7118e22ac24f84c50f921f94334485f82d622ac2da88c6909f213c23b928a909f20fc45584fd09d6175c04c816b076a102c4a08c99128a243c29f85b5263246f449e483f8816249a142c389071e0a12419c5e711a1208e1da9191236e10e48dd44c58d6e1312400c23526ad1d8e1d983b5122a4f6c47a460da2be10e48b9439f8d2e19e204cc83307660ed43db93db0822026442b817991d224a204cc099106605e420883b3076a1edc9ed84fd09f20cf4a2f865b03ae12ec0b587630d5a190c1c585b5073e06dc44c83910d96102c64c8db910f2512435485e3124a183440488010e221f540cd84b52b7e4ecc496439f8c860e641ae884f073e07340e48822873f16d4356839f266a1dbc24c8805107e4e62419c83302f305e44364833a8be217c419894c90bf22ac0b587630d5a190c27e84eb0132175c19e8027004613e42da849f10be20b40db829b0472447487c833f258d234618d93f890f315fc81688de90bf190c0e893a290671d8c0b5882d0c860e2c4ae8901096a258c4ab86ad2bbe1f5c40293990636217a416c3b3076a4f6c238928a8f6f104441947638132231a0bcc099118e058c1c5816b07660ed432186ad02f221e424e84a5082225244168835129e4e74245840b035606b434b89392852512c23484b90fb2251c3d092e7125105e63db88570f6e20b40b586ad0c86051c1c581bf286a05e43b188e111a224e446b840d013e20d246bcc2908162532468c4b928b11d8ea1a81bf02d6545c0db89392bee12e43b9819f04d64dca0bcc7b7105a0da40b586ad0c86051c1c588d102f22384a8b81b7127257dc67484b90ed620d43ea80a92896253a0bcd435037e051c99d87630e3634740bc884b9272103441a47b786d205ac0b184fd09d6) (ReplayFast.packedGroup 6 0x4fea266c07504a221a445a84cd03a609da142c07504a209c2113c8c503da07ac1a68153003a089c44a837510d1089e00e81ed03d60d340a9834f0c7e0a1444a88b110d2070c24e9336803b13b427d801d04de15d2038c1d526c1007600e88b500ea209c45d88c5039e15ec038888f044e21a40ea92db099b12549b088b0844f190c1b48cb680e301d40f681eb292649448e98868803b231400e8015099a01c411344cd89da13d42a4422791761abc1138075117615ec2058591113a228c3f8801f09631e8498e42dd8f2601d2113d253061e089c16e88872b52222c46088bb0d5e209c422889d192e39a216ec1ed03d60d8c1bd888f292621a2113c17b110e07b401281e7002a1a8203ac075116a220c16e826d04d621fc44a822703a21334447417baac605ea16ec8830e26228c41388bb0af23e6a0bdc1ed03ce0cbcace82dc80eb1044441807502f609a441381d724d21c4c0f681e7113a22ec4518895108a223caa08167063a0d741878323110e231498588c082f701d44418279113a209c0eb871324a60c3c4518845038e01ac90686f90e1a358c09f80f303061ebc4454167839a1af40b34075904e220c03a8269113a1c4c43f88690382023c45d88a30af2028406086f70dfa1e6c3f885c325ce5404456846b118101d6441817b09da13d42a48015003a01d4389949117d622720bdc17b09611f560e694f8896307b40f487d50f4e11ca0bdc015003a01d43ea959d09da13d42a48713292207b40f381e90e7e17c41958629061a0474258817b110d12c643889311246214425888ee8fef1fe47a347d59176209c44a889d108a213444547af83da07a40f581ab035a4cfa113c1ed03d60d341a781ad0d32089a3d6c6b527291d5e0d982668d431a8408b8b688ea30734466471381661624113470f8f5e207a385d18120f60abc88246a189fe13b42ef466b8d5e19aa33dc6af28010a160af82848ce707b40f592a08b07160c13346718ce619ec3384669865215021a8c6970d1e49041a8466587861e6c3d684010d1237c20b5c16b27d513f62f381210e1a1d5c402813d24ea182c07993e289f3114c98044f384b609c2275c6150c421aa2262c5250a12150a1dac69f0d2218ca1d9c49b094a1284652435586d23022142c1ed03d619641aa41b7836e0dbc1b68ab2836f307c1ba8a72804f11dc66840238d7a34e200fc01f1e1e0f948b0401f87c60f8478d4017803e104400b401f804e22da00bc8bf002e1af4262801f2a2e008c4188927014220f497b4023803e545c45f80170d7a009c2628023107624fc0e681678c8a53e2011c01f2a2e20a401192cf117e005c35e84c5039a53e43b786450e1a25649d98854803f199400bc01f113209bc00b8880804f005c4408849107e007e0db8899004e2224011832f0ea2211a00bc167004e008c41f8899002e0cbc4444017908e059c0e588bf247a1f343f6883f036e226400b87d5105d005e11d92bb004e131401185ff003e13ac279801707660a142a480771e023c0c7668d871e150a161428899108e059c45f86bb004e1314011832f065a4a144764285907e059a0bcc1c92abe1c4a0b3c89f116e22fc11d8023259e059c2058411114e576441482731a8606da0b3c847082220ba039c50b0779009e42388bf004e072c35d80730242048c43e92e280e7072c45f923d0f961c344164027916e008c967829d098a009c00f80172516045c208807302f2059c14284f9106a50d403593b32bca071c9ac416789d6059c11d83b5091655349a14179a516008c20892cf02f2517c27e465f8d764fda0b3c167003e005c03b41679086005c013829d022e061c0b344fd802e009c14e8117098a008c1da892b10a624a449680fd082e3ff480b902f0c5210fc81844f981fa13e427e806b106e105c41c44fda8da3b0a27cc3b3076a3afc81083e3202d0a1601184fd09d613e427983b3076a215c350885d082e200475f86310c5257cc3fb4167802e008c013829d022e4b3c27e84eb09f213cc1da84110cd205e40b388570d4203fc32f885d2a9a177c6a2886482cf008c96784c5104a03dc3858285128e50d441a84b7027a01acaf2870f1d86059c8f2470b81ee008c967870b2a9a21044aa8811106d21061d983b50cbe20e4205806b127a0f0c75e470b853a13f427583b50bbe54546a2884082f3008c3348017004e0a7408b92cf098a0ed449588531252048c41280f70cbe04f449695110e1655340bc83610e2a1ef449b4843908622da426c6bd2ac9210e421889e909320fcafa48439086104ca8b883d105222fc35d84c52aba073c3e686fb109a030c04f8848909b073c03592572655212e1f2912e908720fc44c826f110121060358840907f1314744483d908e20be44f806b105120b6262813d01fa22aa415cf0307c23c2a411c3e307ce4502400c4c507660ed489d913107c63c123ecc5e910551eee20484128e9f1b2491644c5908e1d3c20884c48e9f22fc3dd88b7039648f43e687ed098a0c3c3a781b711321f56a8e95c88f771eecaeb83b3076a531a266c35909991eee06484c48f6f1b04a784763834648b23a7c31711191316262830f0e9e22643a8c829113e221445f81c700d6027c06186fb0f9a557492988b68e9f1314332c39904ed1316a8b81b7062e229c4578829113e0f0c0358d43117d0e0e15287508633))) (q (q (ReplayFast.packedGroup 6 0x4462479c2ad057243f2478c157005123be78b83e322c923b61ac8b9e91d74c1c1f2920a91d3522c4bc485f9af2217c7e5448f8caa123c20448e781fa0c7435f836d11ed0d4614383508d071b0c26946618d5a1a0c330860891c720c4056c0ad04cd016e02d80570375238628291e691bf417c21648dd8082295a46dc021022d236646c88db206210fc80b48db886610d480f48d9a9fa40ea46bc08b037523562f8906491a7075496248d18a22204c9a148cf8a2e16642ba41a997ea175a02ec1a900b921360d4884c89d706a427548cb83524cca464c1a92621231e0d48d8c918b06a48ff48c3835237822c3c1a90b0d22fe0d48ba08e4706a439148bb83524da22d3c1a90b4d22de0d4956e916b06a4aa148b3835254da458c1a921c922be0d48cc68b5306a42d448ad83524f3a076c1a901d922ae0d492808c3706a430d482f835220ba454c1a9240d229e0d49200905306a441448a3835247ea354c1a90d5106ee0d481ba913f06a42d38de2913b20f431b4899835201741ed40038012000c04a4895835207a433a86770ace4a04280489188260f5c447c6c708d65622048c16d04860242446c4f109d21522445c57304f1222628389f6910f008411b41a983523872271d1f50f4a138a083d2150ef21d24069859b1b42142c90a81070efe0c6c6fa488593be0c7459548838a5e1522440c03b1bdd1a6e28682af2a251a4e39887fc897b0ac495f44bb8a7e294224bc50700760efa083d2150076041a210c00f2b0d06a621081a9097612f45238b59092e2d5a2a8c0d7075d10862a884210d361a4ca56888308862202441cd710882392a34dc4350866392a349ce7f087e38e2210c1a90d361a4c2108679193510860d484bb097a1084a468aac884312ec25e8420910335c421f8d54836318c419d41a9835206c40c2487f9372127c4e0487d82464fda43dc42f0b46192433c40bd838e02f243cc32129d11d563aa90ab1eda08fc8204877a912272c1ae89cc8ec717a496f435186520d44a5d83090d1a1d8a43ac4bd139e1b0432686a910e7159c2b6883c90e3004491d45d38ba6172c280486f81c60b4c08b46ef8ab61bbc0dc486d854a4a8ca064853a9160a6a096c853025a118a434c5ef0c6d1e2e09081230f15017602e8876831712740c5415f82be19649d84865811e4c4a430c7af0fa61dd4aab485fa0fe0ac482d485d81e6061a42bc495168521562f0827490a7118466885f3052d13d627a852f0a5a018401448518d3e1a4431a40bd8142048c03586650179213e0e3806b25ae54023c5c78b00a12136298953e8e1f1c3c3ec4017802e3a02424c0172591211e00b94de908b005cad54843802e567a420c0172b35056600b815883e7005c0f9483f802e4d9241ec0172ad120ee00b93a09073005c98f4837802e55da316c0170c5920d600b8aaa9063005c8c44813802e204a417c0172485062600b8188905b005c9194829802e47f2413c01723bd209600b91e08053005c0144501802e140240fc1ed03d20cac39f43b9806e0ee2408c1af19ad0bce0e282f28cf70d9c33d48018af657823fcc399281d04be364812e8017036400541d183a248923dec03d2ba5082e195820a8f5f1afca7047138c9a1242373c0351b9119be2858be684ab143c12a466983a225da323c24b28f913ee35f8c6a89db038cade40ad802e094403a80ac89030da433742f38d624702178c1bf27250b7601a8d9e850b06fc3de427d86f63b2a113c579251108261be8d8483ef168c6cb417b837e451a088c35729c9007600e8284804b1c4c00ec7af016e089c178807503da079c0f481eb11760074012822321564304824820904fa221c0bd82531182436c284853f03ee032477340258f5e09bc43f401d8f5e09bc1138075003a088c43f401d82220074362888b0cd20bc40128015110e045c16e42f185e222ec17981ed03d6007495088c902221ebc9fd815511aa191c20888d90d7612cc8eb80750af60e3c27f802509da13ec27a840d119e5244a4c80a70b22153c3f885e30f424b9c71e88d285e70bcc1af807504461ebc05b81e703d207ac3aa840d29223dcc24082430a1e3dd4064952307c61b9a240c111003a4fec0aa81630cba13fc0f6802503ce07ac822904d20a612b4217904e85e701d445d857b0f5e04440f681eb003a4a841c781e703d210449fd87551236055420684b30d76245c48689090b22029c3f887e70f4248dc9a692e704ae244c11e82410f4e3d5c7b188f309020bcc2a746f99c5a0c6c27e87ca85bb07b40f381eb21821be4824411190d21fe4413811104de01d416e88951ab622ea16ec11104de00740f681eb2542223c1ad88948223044420882dc8ff302dc3d7c2f105b904461788110899b15eca9444cb838a132a088c87f022201d4111822682231c4c088807510fe22d445d826f0af61aec26688268e270a14178c57300390446088822783da07ac00e92a1111d044611d807504a209c44348365044e00740ec83a9061e044417888b4822307ac0f3904903da4304012801511160ca444381110df30ab47f142f183d60d940f690c103d242ac17888bb0d7621144f888a8899b4d9c926422784760b7200ec227003a01d43898895118a223c37c86431176356c462801d112a104445a84cd03a24cda389c07504a2007413b46f9918a0d7444746a182aa) (ReplayFast.packedGroup 6 0x10de21b8bf5233140b61918a40a04b13bc00c9230a0472cd45b9832313d122164428af6a043318c1bd8a8e8b5f16bc8d79144a03b0c1418581ed12cd20e69d5883898c30c846304a2f863e0c745175017a26a44fc1f18f08985b0c5c616501581d606ea7fecf35168a1ddc595428f851e0d3a7ddca4316960dd45954fb99f763ee2635cc6b13dd3fbe749885a9f77535c1ba835b16513ee652995351481216e5ba89e916b22cd4a418a4c855b216c8069079055a440a721d17b20f23c5c97a9164901b1acca55880c86ab0d545f741118222390a7d0cfa11e31241e2d389069f6720942324be7a51e2f9c95588d89f6329c45fe837518213ebe79e919b07ce472a7d3c82508a601827d0d17f20f64d148b34f9d81da231a7cdc6b129ba4b4a1a0c27b06813d862d2947297432e843544a55971e29545c14b81974a2e025d9cf61271a2eca179c36905e53db67b68bac9f232ee47448ba69eff20f46aa86750d513dee2d182e49a73055469c4f7987824c7252ac37514a93dd632686a89edb4c245ea4f69821a043c0144d39835e20440a98d389ec72efc1ba8a5c9ec30dbc1b68a689eaf111421e915a873b1ae41ce45b98b722b3a7aac38708dd3ce656489d3062e2b12455c0d911551c3e58d8b0916862d043878b3e9e6b2d2c5a284a3148523fe0d788fe9e5f08fc7734f2b9ec609048294f25848608f47bd4f23a01a45e488191711f3e45b483c82ad0e0310dc3804f03a7c2291a77bd12720de090c7c84ef19f3241dc11f90d2904f06ac04688269dd73734537837314f1317e11d943718bd3b2e1b28a6e9d53185c7544ec3869203ac14d4a6d86b20dc45364ebf9f0e41a411f90c49d7b43647d0823f20f533c628b85d685db0bb46784ebba1ae3aec7bc823d1ec13aee120824320a1371e8938f910482432a6bec5171cd1317e6be8d0f047e371a62ecc7d18ee128c54d4c5b93be2d2c5848af7168a2cfc0908c9e9463316c62f89e318c6575462e4a29945228ac24a8a309d5323242e94e9393d22cd418b8b109d03228c0894e7f8942127c52942ef96f627bc59d8b5f16ce0c8c1774e69916e175a2fbc5f70a75392e1c981ba9c830c2c18682c90675378618593d906192a5e27284f10bad2a266f08a8914f60d9c54b4e3d96562e7c5a24c3d96563a245a248ed987a31444768c769c732bdc5958311161138ce7dd909b047e43ba70ecb9f1675245602e8915037537d649490df116937c61eb83d909ca515a6f7c9d713ba0c7c4f64de3960627bc1908b7a86970d2c4084a8986b20dcc54449d190ee27426f0c37106fa0d9461d4dd380c220fa6e6c36b06ee0de454b4dc98b5a0b7a6dcc967061136a62b0865a9b4725ec6d0c06b1485367e4ce806b1691365e00d84050169363635b929f27cd361e04582369b0b14446a24d79915e48aa6b8cb230c862dd2085c139021518de34f86910c6d03be077921e9ac714b4aba4d5b93be2d14521868b167d355641e86329a8b23242ba4d399192196a199c517066615d268fc56d0ace259a68ec8b7276d344e4c4831312e104d600c813499d3072c93348d58d92235266fc05d07b9335e02d8216998f49cc2144ca592ce1aa2650c32b0ba618d261bcc371d520f9c7d84c9d89e249da64dc6c11161326625194ae992f25c418b898898d70c5c58b4c659156087261bcfa71f5a0f94753412da2a204b25fac44111b12f9e46c8445251d2e8e2b086530a012e8625f85f70a012afe356818a91eb3fbc47a8dd321452ae627b8236956311dc86f846e955b0f9c1f29187231e10d48c549bd8926127c632487f90fe124c24a89bc95573ecc7d783e31d6128365068eaa94af169c4fbc0ed24ed27364e68441088644e24e6d135088a45524e5c43f200126e664e8ca109462ac24bbcabf093e2ae24b6c4450886466a4b5c84d07b525a64b4901d1d8a0f8c812496992d20f9c1f08ebc92d33aec1f2901492cf17e42fa850092cb08dc27b829a92c73dfc70f49618c2e188c354495fa0d641cc1f0906c90db166c436495d9db242844acc3e7210d255e2b18500826b008409a4955a10e3f44220909e88bb117435449538c3a18bc3544951a54e229c2b0892e92433e8c4908f98929f3a8c7c483e31f1525364e793f492932a4c1b28c36928f449c8bd860522f925161f38eec85eb42044a282f51dd525161f083e31de1250ea668a9a924b20f431a401f803e24948ab49419f8252e47d4493fa9a23e5249ec6790d2e14ec416493b8bfa232249cc5f10c6924de01281ad034a05fc41d9496926b14644a549338a6e570a498c43f230524be48d8574925b04e48064303840e03642d483031257232428049298d2e1a3431a49179252245c545492986e60dc455149279b520dc41b98a52924b45a41f38f10924744b41628ff492430f9c752491f88ee4e1a48ed163086a456a48dc83d105d246633b88b6922f0df462b491588b60f62489d07d07ce3b3a488c2bd20fd243e052829502562402486c5791a25242e41284689213006c21849079086122a482c6990b6220c2382c0330e0a1bcc6d14903a88a07c2480c099061614ac2a248ff8d3a12423f0c50d0fc1063601a818d006a51e247ec2c522f923ee2d4829691f30b04153911489131224408470181aa05bc01984e30e02042247bd14525fe52720acc159011923d67f782c5055a)) (q (ReplayFast.packedGroup 6 0x100c23043cb93be2d140e586b729522cfa17bd20f1436118423185371d0904a60368e5905424de2036c48f079604a42ff8e5926fe3c1c837914f13be2d145a381cb00da0bdc3648c3c85ef42dc57b88d924ca3a2c31d88b10bde2c245a08c2b05ee31943ac801b0e225354479813c80db00bc262804b0a4a1f6c3ef87330dd608341d8806c891f478c72c43cb9cb204a48f183a19e0e453c1f39132841309b411241299cb206d4094888515962bdc4ef831316121554289853d15ee16cc263888d0a922d1c454852f0c7e1cfc8f3890f0c9e2d2a094c2091cb24dfc0948ac315fa275c4c3806b1db201ac57f86bb1b1e090c78b41298412009472c937f07423a2c9328e19098227a44b889eb039e499474585b32aba1f2c3e487cd0f621f943f6859313de31342e78c9b0bc617bc41e89e313b2279498b876302520f2c3ec89e1082a0f0424789e68b270de433586028983499474585b31cf20c7418991e123fa130436485550c76344c2f7806b161e0ae476c44c196760de48f743a1841239649bf83a11bd2164a1d0ce5904120e844f4897113c6073c3098513036a131c446854913d622a42ef852f0a5a5574327864d121e1f1c4ed89e7250e1cfc3af835f0982487450745939db20acc78b43a1a6fe144c0da84c7111a152445485df0a5e193c48786630e7e01ac689420984122b0c57e89d715fe072c35d923d0f9a1f4c3f687750b263a2c93283a11606326c6f68afb0bc21a2c51d43a195fe28241d08adb04da2bd22c9caff0a7a164c2bc840d15f1082672c85b323c63a2c9328e1923f627a410489ef193627644f1831113ba17844e2807b094203fc819420993d60de41048b9f138a301c4ee51fba4ca3a2c2d9831d062647848fe91fb06f2348c59d51fd8626326c9a78b0d0bc21a2c51e51e1a3c22cd28fdc313063a072c8f7855504da2c4c8e58adca3df2cdc59d923d0f9211f43f2866b8d0a19aa8f3c3790cd6492c2c751e3836a184c30f8513098e461435451e18aaa2c428efcad7159619f42a6914ea39715ec23e51c38642367a8c3d187169146f63648278a04314b42a44b1793be0c4c5844b0f862601ac58b8b11161e1ac409189629c33386436488b11586274c1898ac49ddb2bf45cf8af49cb3396477683b703fd3bb672c90211dda18f472cd021260a39648348ac29cb341a4580854d22d245ec72c835384863f02075c0eb06a541a696a9079056e428a491c92320d1408631c90d92b9e439c39a4eed8a9a45a48a7429994ca0a6270cce19158531b67558f1704823bb261cca53149a27144198a3c89e713cc93e4bf997f20d746114a95952a30e41b48c6c91e308bc478834c836f06dc8108c0098af46f462b837b151541961338276a0a7413c91193252bb9318e131830c988b13dc8294c33988a41946198c62a3832d2c595835d163546f61b7836d154546ce8d983dca3772d2c1ba8a42a28731dc0068c50986b30d41b18c6697e32fc48a18c10a36f16d44064c45988a4192621d53306ea310a535c57b0af229aa82ecb6905820a9c8854b69a11a0aac82e485f96d2217a7d5cd3902fd0a0e880828322b53d3680d8fab02e23d3254aca871529406e0b9816d203500e601c81f8a36749644264c938cee19d46524c8f9926125464751a98d461a5431951a3965e3a245ac519d96022bc418d89d6a02b0e1c2384baf853252143914a6581ce40524a4ca6512922eba5f3c8a3022d236635186950c7510de5f388d9088610da8ccc6c70d86176a2a3c6c70a8d463619d83310d8e17c43194df9961a2d645ad8df9148d462e4ec831113b9462635186950c6944ee579913b15f9461e57b832113bd461628b88c90cea15d22d7c5af27b545ce2448f9c9c9703ac0738e4b052945a6580954f15ed459e1898b148dff483437f93de901f2b5c40789d2a2cb1b0431a4f758d8a3dd28a3c5df2283521445b513f8c9e1b14354513b96060bcc51d4e199c32274a888c1d3258937be6f79111225f0c8ca3d5111a5fa2ce2345c07b0d1531964588c64a20b0df41b88c08807300f401c4bb397662cda87ec6c1124943be41e94ee9ec73d8c5d350e78d8219e2652c39519493efe7df816d206531ae6358b3a820f111408350e596c62d445b8879f15d5436627784e70a91435e598926f1659432e8ce9035088a473a01cc03500723d32860c6970d1a18ca382c16d0e09426e21991c283cb02040f2508186ba2c8a839c9db06ba27ba836cb2f16be0dd45234f7f8d823dfa832ca8115660d7454750638af6541a754c6231d51414e2748574a0a347bca0b4dcd949a3734528504fa3364c9484f504d959e2b644e98ad7158a529c51b44bb8976293a6e6ca3d27a627125d9c53f1671296692c88aa912b461442442b18ada2252048c2bf0121041e158810690cb0dc443246ef84821bba40dc6ad103513860e484e089ab08fc26a41f3804a07ca2c0c58114b129b66e68bb28b030dac53644bd888a12f2147c653051d123e2c0848e926b093449a415d82ba1232824c6c52bd53b0e2d68ec29723009428048ab840e22aa40dc31b103513862bd8b9082af072427040cf871a033a078c15701e122ce2af88b2a08b487c10991a6a0830afc1609004a063466c8cf8443203140be16082ab20c536e657e831d13d10f0e59883c316592fd66dc81e906090ef636787790779) (q (ReplayFast.packedGroup 6 0x1aec9aa4df9830e37e2761c21919ae3b0c4554f63a9164eb279ccaff15fa261c1d88ada8ca7524c1a7834d00f6194c8d784369de323a421b88f980f649a49d342a7854e23e4160843322153b6615382c1221e447c9a28efc96d32da4760c43f0866427275acb5f06d22c7a37fc6af0dfd025ea168097010643520dcd0b3216206e47b54eab9f963cb48034e87a05e4294153911c9cb33964742ce8505564182742d119054e428a72cd17d22060abc83c4e538d2e1a7c3518ba09c97392c14b4e478f0a286c8ec4e3d886a464a474c8e91b75386642685009c1325e47bd842e9c032dcc4cc89e916222dd46fec1c7103537b65808a0106462ffa6f1c36506fa31026e6caf314760d6c57a4dc995e62bd45818afd1b8f0d745cf48879ca646d48c783e523490d1e2b28347110e230a1cdcd7507362c02476c43711d9319e2528a4c95233eec7fe48079eda201c633837d1521201e1b98371157519664038aca815f36ec32c897880bb01740dd8899015e00a246bcb2b1f763cd4a5040898112235a6d9c0e30e45344e2f78ff08d1711643454427884e22641ed801902c1245e2d2873e9097532c2de846b102920ae48b8f629047212c411882a962f3c1c58b913299bf11bc4b5846899672c4457e831313d1325e1b993ca991701ac0e7925d1c3d31fe4cf898d06ba262a5ccca5d06d22e62636cc971319315e03589dc985737244e84b65a0be11ba5a0c99912f6267c179898a962f0f8c89e4b0f98ae3ec24e5c9cd1fee272c802484ba26e212c7804ac7973e41cc191924e904f06cc4134a9594a20c6c51e4a878086562a51fcb2f001a2d624b7c1cf038a25ba50ec37d06ce28fa4a2d0f5128a4382507d07313b9283639f812893a30b7c9eb82e691df23bc8ae4315862a46724c8c05f107125665958af7063e2d22094c1291bd924de8998f2d20dd21de43b89d1143a0d6c50a48f3950e2a5246cc043040121964c78b2b167a1d445a34807931e023c52147df93262d745ad88e516191b8ea538b4880db01b420886e28b7b3abc2de475994ca0a5a371c06d24a609e231ed0690c790c465868b2f06222bea2f1c0a110c9160ea958e3c8893084413840d78a5a337a036c06d01ae178c2c186390b66174456989d3159e2b640e5849f256e1f2c3d58759159209e40068f3915962fac22481391e7911262248415241e4c043714759959e274c2aa9563158a28dc09082f11a4637a22c1c0d70eb2160a3eccad31d122b223acc5e301ae01b456989d315aa2b5c25986bb159614fc70f914f1e7e1f1c7008de906a254741368ac715b22b04112857b289e2b422c1cad313a62b5c4308ac882f745cc0dd40d781ae01b42f1863927ca17444a58759040a05ec2c1475980da178c06b86390ba24f944a58eba8bc701b428880250bc51bae4b3830a81af01b406b82310a9a1bac0bdc941299e31b40bd824107ce4382375c06d01ae08c475d82010086160e4ef8dc711b231b20bdcfc122f6090487a40d78a9a201c06b817b17d6160c40a86e3881a16f682f83d718fe14d41854583aa3a09b4a9e840d07b6003c00c820106a74f1475d417b81ae01b42a6880706a63aec100851900862534262951d03b248b4347875902f60c2c0d58db286a7547c2b1826d0fb208ca06bc27304a209e4036854d100e0a741a98201002200ac02185830bc2035c4a094cf0fbe12ec047901b217a16f474d40d781ae1f7c3718ec118da3c5c0b6804f06a23732371c8f300960494371873720321baca2648f3a17a3f7409c89c48fbf3cfc8bd90350272322a06bceab1f823ea406b8f6e8b070804021851904e6252c2ba8c6d0b0602cc49b87df11b32834496813904823f921a9c35311b22504a67824312b23b621a9c35322f523667bb83531c12090c76c90870dc6410a442c99b12e226644c8880f9cf2565a1a9c3532141201e783914f216e44cc025850707ce1b8c1288273016e373a06bc50701ae201a3efc9ed13d225c44e289e11bfa023c9f4417b968e277c5a28b49169605ec52147858b121e123edceb51d0e1cda3ecc3510eb31d644ef47858166099a3b1c971133a0c8c4c6475996120c6c5a4423184b61c44138835104664094118471184b632ca345c6a9109a17f2183c967060d19aea3991f68cc73dcc77846038a26184c30f85d11a89178e2a690d921de1cd22e3d2ff12f117060d682668b27090482344d9a3d608da262c27904e2031c13344c18b8e13642e0418b8d5e062a247c5e104f10f2e33394f482f7072c35b84a302f60df43c2927f0f9a181434292e8862b0f2c4f6831513b10f2e19091668743099c139420986e62e7a094d34f231503be17b9300814b2c5c57b406d80da029440791de814b01b472c83cb025216cc0528b0115fa275c8b48aff0d6e072c70f92110f961a247f640a59bde16cc1d080a513da27a44f583150a7e556c4ec820912e102966f783910b660c84723916716e617ec82f8cd101de487c0e5821b014a48f43e487cd0fca1fb42c9913f1bc50e866f783a113da27a44f589e50a7e556c8d5897104da27521d0cdef0642391c5b98b6503961aec091923d0f921f343f287ed0b26378c36285e114a203dc4b18d15238504a61e5812907410f2e03691871cb201b457b8b49076e0f2c5a0848f0bb61b14595836b224d123e0da85dd09e2167c2d188b726ea) (ReplayFast.packedGroup 6 0x1cbc3c083af12391ca60af840b07b23eec4438aad087e0eca374d57321190ece8cb843523490a0e1728421053a0ce40be82e907660a0c1a7834d0d2e06ac18688f108e50a0e0af8fb92ac23dac68087270e5e1d243c083af050510960bc824f05ca10842b9815925a2092c11d948b084a0ce46f985ff08d626f493d815f1f7255847b58d01268a1ca436a88e10a3a1ba420583d922ad238610e83dd2176007c470916a937b13c41ee841108163ee44d8c01f10c910960ac832b084a24c623987a711e34f6c463c40b1d5d10961958473004a1e9c2128849042655220fcc93122c105e612782e5084215cc0ac92d102f207e419c8df308d6528c7a282c709da3eec556888588160f620fcc179049e0b94210829d0ae60564012824b04760ba41d982c702fa13b47dc833d11e200ac306850903f214dc39387492b0a442421c91128c1b4294ab890888a6f44746cc91c687670e54072928d085613c43d3923104c6133c4634179849e0b94210857302b24b44125823b291605e419c8df30bfe11ac1d984f124f63ee416343b387ba3ee47d041798ae605e41d982c689db47448d0843923890ece125948b1f710b1e306918082f3092c0ac802502f2194442492552a9105e6195815908e600943d384251092133c455415faa423c7c21a8f2682b3092c29b815f13fa05640bc82c71db222140c380f301c613b45ac89b1061e0cc4514920f076526c69098cae89db061c27680e3049628c419d488582f222144fe42c782f205640af824f1cb22bea0e8c1d1087e38f20e8d09b233d05e60af89fd147e056429b824b061e0cc419d839502f23b6495a807b01c628c41638493093e26c4a458153137a329c9fd81d1138126c624f849328ce16b465789b1137a0d5c62442c78662092c1634a318d82439c9ab86990e4505e651f824b049e15cc0bc94931462124c24f8e85136330246128c210d4207444d84a3197f230d41b78357189505e6127807b10be29d20acc9fd02f205641658187110b15cc177415982f227f40af85370496093c17280f30ae60bbc086810f02b20cac44249f1892a31d2442c30f16b213ec6134159a3aa475c0798025061e0ce46018b5913c60ecc0aa93fb275e09dc186821102b10ece5188c8f24424b8479442ef9e062d620bcc9fd02be05e41659031087e552a0bcc9fd02be14dc125824f05ca15cc1d9810d021e0bbc1958537061e092c0af89fd01e60ecc0bc849f110a4b4450d89f117d62d2a4f8c511110505e6079853702f122164f8888482f30c3c0bc42ef849614dc0af89fd0766475401283391806308c24f82ee984714dc19c824b02be27f416383b2980733443d3805f005220fc04643b3947e39fc1d94a3fa2fa10fc8ae4a0b8d1e3d8a4fec9fd0a6e0c3c51f49fd8496057c8df880d22f214dc127830f0ae6308c76c870b19ae2fe24fdc9fb14160d744fe4bf997f2300a611cc23030e092c0af91bf101a45e429b830f059632f466bd0f3001a445c19f8b18997b15cc125815f237e20348bc853719332dd48408b3498734ac443d4c238496057c8df880d22f214dc53cc5731f712036a458979101929d653a84a1093e15cc53c4a7594ea12942b98c22901b0d3c1a685ab235d1d4e6b2900e82bf15cc0af427d801a2ada0afccd70a6e092c127830f0ad6057c0c38c39058e3a240c382c709f6277459d81cb093e09f4a49870b16322bd4321832b1f3616d459c427d93ba061c079830f05960cec317827d16564d544c642c7861e27a45ba8b71166a0724431876f0ea60b1ca498b231ae20d748db880d16e616ec1958afc858f03cc187827b05962bf42dd836f058d30e60c380f323aa092c18783312aa204340bc89f104ee22141318a1b1d1210244ee8b3715772cb40e5959693e31a8474489dd160e26f4979488584ee1e140568577110a3a240e7847d166d05e658889e916e22cd4090817890b7055424642f3859632f213ec39504d61a840e98c391ea9057e2b5857119ae14dc012824b049e0c3c42d84fb1cfe00344ee8b3b14822adc17980f904fa27c464c896716322bd408e8b31051e0a1c0af929d061a2124946853927b52ade4ee8a4128b62c1a1d9c71d29160ecc55d8499156d05660ac802891c70094147834d10621702146c28f051a238a66bc537061e468a613c9e327ee3a246134c39830e49a4a698db28a6f4b44125824f1aaa0ca41978f6f1d0e3d0417280f31d0e0a74137824f047615cc2a68e010a6e3ebc82745378926127c2508b6f16f601c461c42198432335c10b952d0a6e3b0c2788d39001e006ca864f6f9aaa3db619784769ec71a5c34f8ba09e830b2c47484369d0f09bc1348e869e7301ec21b4ed99db225e26fcc18724d2519a6aac56b0ae215cc13483a704de0e94968824b049e08ec6fc8d551e7215346ba8f412146467c8e78ef187ce3cb2743ce8713c535561968f391aaa3bc472c4d55804a355429e8e591ec623e45ab818716b2491c4c98b5f092a1d326fcc57304d209bc1d292d10496093c11d8df908ed3b66a4591449d0f2d645728b5b1cf2472a6fcc30f065a18c479c85ff072237e4778885f00f6058c0c2815523aa053c08b802b0e162da445f845318b6007c76c89c68e173a1c3854b699eda0a9c5b44f6daac23d6c04b86f30e5e036c7b5cec120ed37e64f18df901e62cfc5ac899316b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1836030851708ee133c306858b872209a42b98a971cd215ac205858a8c1b009403084770a6f0ce428b8cc308e61e9c46385368b5b0f442fb457d8af615e457145378a2e1e9c9ed85a32872211c2b485331925143644382c1138d13561348330893b144481044078022236a1f4c8ab0b150e760468824870b012c26a427d89f609f210dca1b043632921a4c8af254d0bce5808a031802218460d4289947e45e2141c82d0cf1086683b9101055e458a0f8c5ad279906e60dd8349053105665578a8f13021d4455241138c9a313a05ace9b02d23d341f39039015b05b47e1409784aa143428491a480c3092c0ac80610b8602d48c68159015a01849f6868f27e2170c0eb818523ae061c01282cb021e20fc19c8113061901860be80ad030e05640eb818501c206bc9348ce302c64b44125824f047601841d38097065a558c23588f9022e528c007802b0ae646cc1448b3f15ee2da4385409782b2018413483a704de02b40c381d7030a03840d7926923ae338c96880250496093c11d8573012e0cdc08b800f037215c42b5840b12ce2ebc18641b994b248c204bc399030e06140a881af01e647540b18025053a0ca4165810f043220fc2398fa7012e278c3ef8b3e812f0a0c0bc8cef037207c4490872f0de6025a0bcc1790c1906e667781f10e4e1cbc39687330de61d9c1c2837f03720bcc0af81b1093251c44cb8b6d13ce23945b542f387d24ffc87541b983720cfc857866721590a0e5a58b0913be2d246fe898e82f33b043744061815a061c0ac81d7030a0384934816325a2092c127823b0ae6018416582f30676045c1ce800f0766104414140618ae602b40c3815903ae061493491d702c64b44012824b049e08ec0bc861d08d60184198830d26021044205828385122fc4432406182b211ac3638573015a075c0c281af24d247548eb8ce3030e4b44012824b021e20fc141839d00c222d492c83d685070cac05681590d8e15cc0eb8185035e49a40b192d10496093c11d8a1b043209ac20582830513007c61b89c7110e0bd467794090dcd0a0e8e0886482f30cec19c810f107e11cc3d381138422552206ecb0913be2d1c59584e115c102b60ac824b01ba02b405ac5110b86153436384d303b6069413b84c70a9214bc13340ad82b203742e1918d01ba02d40ac92d10496093c08982cb008a02b401286c70c6617ac2f68848815b170c19c817905f20a24361867903b61a640564113849e0b940ac80dd0b86092c21081130d8e43048d483b509a6076c63281a520c9044e125815901ba0e042e180b525a20ce40898c3305050e061a7834d0d1a06842694283a99e2cfa089c5c3004a092c2b786c30cf2076c416925504ed03760be8113016a0564968824b049e08ec1c083a504de0e9c134828300f614dc203948b0afa03745af8a4716ae12740b4457d96be291c1bd8afa880f0e44203832d0afa278a203c29311960a545328407290915f62be8a4715f635d4747457d9d6a29cc5408363156514de1c880250ade412433c86970d32192441687230afa0a6429d80211b2d0ece23583d8873b103c3c28276815b02b413b438182b215cc08980b520da4b44125841104ee2cfc00f92390f0a2cbc5ad828b969a55044c9417984f60c3c19c8287165e2d7c8368a4716ba2c7c3b0839c822702d40ac824f022609a40bc8283861e0ca4ad689e3148e06fc2b98b5f16b62c345ae8ae50d5a13f43f59248822702d4127811302f301ec42f8afa822705f412782e5084215cc05a815925a2092c11d811329160a2c235906d02f2037614180dc8517092c089834f069a06ac34b880d051e009419c8de108e611a429c8848850731f454d849d18e9044e12782e5084215cc05a815925a230cc089846b167e05e6442801e822702d40ac92d10672044c49841699e32457c1f3917e822711cc59f8453003d037683d8e7122bd02d61258179016a0a2c1948f40816b05640bc85c302fa09a413783a525a2092c127823b0ae602d403d865310be03743a98a3b094a2c0a06eca3b16060da457940b58b860e641c8830f053a0ca4ad682e501e602d419e948b101a0d340a280e1022600ac06e81b1050612ec252849b16dd03767a282c70c1a13b41f487d10a121cb429b876707020dfc2da816916da27b458a899d096a0e3409080b923c902d605a80dd050606c425d84a527ba2de20d8d1c9076503767a282c709da0a0c1f3910921c6465406e9190816b10848f591ed01ca00ac239845708a602d41418887186e007c333817314a502d614189c703e21c9c39791f50f02007c17a81b1081602d40dd816108f250ec8c883af1e650a0e5848b4b14861b8c4ef41b1a2363d0c8d090f723620cfc1f18b1a82f34b44125824f047615cc0bc81b105063b64394c1d1237d0a0e7a08287050506c60d8828b9db23ce20d8c2cb1e820a24143828b086e49dc229817d1f72007c52189df01f23aaa0bcc57302b24b44125824f02f206c419d86c709a6076c03d81a104ee217c9c388211b9906c603d8045086e217c40681b1086e009419d861d066237343a98425003e13e4413830c884b30442528a7085070a0c7dc8a3e85073ee48bc41798ae6092c0bc842503a20a0c51f4425a37e45e4141c80d1f7105e612782e5084215cc0ac92d1049608ec0bc8425050611ac31894a302be1ca4ab08f6b1a02) (ReplayFast.packedGroup 6 0x2d2c1be84a50b6a19c43a1824696df0a9c42f8b6e805307a402f802894c72f542528a6296df4a84483490584a201d42298eaf08b224141334b6999723842594c26d20924ce252fcba914be0d6c5cd4b15804a20b48734acd959a2a7255fcabf003d2b8e0b48921240a2b8c78e8e2f1e1d2b8e9028ae307ce38bc8c14ae3a2c610d40f245af8b5e487a566cb9f151529965e8853f17a525960458a65068a259255fc2f5048230da55cc08b068a2ae414c4ab391b611a23acca650eb129b6980801e91f7195c47d42a794da0a9a551c1c523952956491894a854f0a9c52a4a7d9566378c551836714f92ace5cc8bbe8eb31d64a428884955f271c17a823f186d296e5cb836114b52a967738cf721a525164a28eb312b92a5e98082670f0a532a54ac6970d1a46121bcc379120d2a3e4e38c370486007a540c61b0a99195698c82370caa122a53dd2bd1e8d183e29f860e91f70a3c280467d95ae19f456542c59e8e3b141628edc916b22d473c89e88f4f0d641b98b288eaf13bc10993ef046e1d5a096ccd102591c2e1c887a68433417410c42a7a20a3baa0d8c5ff12361474385817902be06c4153841b0431221644288fa94f3152c6a2493b91923862345c68b132523ae1c8832912751a2e3458a4691cb3dcc83b468b96ba2d7c55f8b568ac3158434588c891871eb456743e991920fa23b3c76718ce2dd200bc017107a161a184c5f1061104be347812e89db06c427642b79186239415b82b321491c068bc91711f3e45b4380900c903f207c475476d8d5e4db2190c32119d116b63b688e082ff00940bf4295852a2e922c2c5850b5929d63638d1294d70e447ba4a598d6655b24abc1eb12ad243e2d2890e89fb0c6c27e4a4ba31237d2475c5f11941211e35b88ea860707b418141a98a2606a2339c673108d28fe28b8844946300944234a29a08a417a50ac2412199279e4f38fa494274d2c0c28151009d280e99c90491295274682f89d093fb434c11f8f9893e34bfc326939b009d183630684e924f5279e86e823f20fd270e47091f11f0527065d193cc937b128c5e4493d8d8a24f2407c9d315a6203c56648fd91fa3cac75e49bb952a27121cec1ab03660e724dcc31927e92606498817302e23d224bbcf97225a0904868496f9d923b3a481c0351205259e12f82728317062c60c47a9907e06121bcc3770b020d7c53d436b80221ea214ac36b06be0de461d40eb852e03ac14a41838306053c0aa843092633fd4894816f1f0d209e87f91388613209c18445939d7e090c2c949238ac6056c99c47ad969a291c4c98b5b16ba02842bc87ac923b47641394913868e1aa23d3c39704e903b64bc8429085e1e9c13080ec9223158c99c93630eb2056a483c58117de3b2c5c148ff8d864ac247ecf251d7923e68ea91d71ba60612479c4f10bea51ca478d0751e5a44e2472d07b05764602470c8e1117722ec47289111f95239615b82b51fad2386491904120ea0b0c7e448db8d1e394a463c9d515da0c8c56f48c3a29644a245dc2b905660aec809415f82be3d123b0c761284e42447e848b59cf225ba046c151011921fe27888ff120d1d8680688fd20f1171e2e3914480af286c8ec80568c1b528c0aa860c8a7721fc3b04255888614ea04bc09704aa4234282908a82f7115c22a817a8237179c090811a910b0e4c149482987c6423a286c50d003d209652582ee9023244c83b40e181c2061a3fcc6750cee35e23efc6750cee22ea0bfc83b02fd1f4634292da8ecf39fc17741f383aa07ca3b0c9bb138612644df46f9937225dc25084a519511ba60e586f88dc71ad42c8460b8d6e182a212c07b10be109460640e1822e03840c2462793e231f2311cb7516762dec43089ee8c2f45042ee460da4f6528c27888448b1706dc088880d086d14ee21f90068a6f404c220916282ff06b40d2817e85fb385c62841b985f60bf40dc8811037512c6a0184b129b62a8a258c37b06c23102211c5790af654cc535837517bd0d5e25887f083cb00b485c90d3220245648ad804b03c90d56509835706de2852088c35508461fe408840579cde085ca96805708110d563fc83550845024661b809112d113564f789e7092a27a21f4c3e90d510e7e31685ac86331a4418c43819eca33f47d6427d94ca230a097c6910a750186347839e8017018428b92d1049614dc13e85731a5e169466985990c52185c31183810016134c2e195490346069c26a8c63116d002e2cc86290c46189c012830f0826002c3c2827707220cb445b94d317d6316a005c5a50b42081c10d800b23b254b4097827687030094135840d036a20a213ec0610a6e18a431186270a2e4b44012824b059a0b642e585d1065e0cac13e826b1062061c72384130702134c0d2826714362fac7dc886484fb14dc195832f00c2174416c86290c4e4b44187858b299e55240c3906d1fde39fc13e458b84ee18a4311818703b6356a29bc0610ca618342a680610a2e330c968824b05b2061c3718537299e170c1c08a788a6f1b8c0308517099e162c01280610a6e1b8e03082d90c1a153428b92d1061e11dc0da86e304de0e9c209857317d6100c73446e38a9a06d4a6781870a2e16cc12585730bae1b3473492630aee23cc2c68a848c1b018430686538ae6176a306c06105b2183414e8517049e08ec2b9943920a62cfa319cc930671)) (q (ReplayFast.packedGroup 6 0xcec19890c1076a326c15394cf051231748a146278dee204437b856d08221f5c0e985190a2e1444274830f24da06140aa814f019210bc3948627299e2e646db4811819201b23ebc6f7019201b43eac15b030d1bde37b82788c4f450c3138c768def13a427382730b86104c8ec86f72602061c038928d05ed1bde0ea85c327aa1e142094665821e011232fc8f5171106e60dc8e4a8b73061c4848a368acb454498c93ac853322b414c450d82924b7227ec8dd00d913be30787d4880f1f340cc92ee8653071c03586b90646559c97b41e58142483433286f682b7005420382d504da0b64197832902b603cc18783a713be2d1c5708a4316122d241c7857b037e04842f386b509fa10445a284b303ca1f5c79a863f0cf1101e16a832f065209bca9381d9030a054413685c306be0d4c552435f86be1aec72f435f96e21ad45b941e583964b3409e4015872200540ec81e482b710440ad41e5822e031c451415b818e056c197801503b20e445f3415b88ee056a0d8c9d315aa2b1446f8ad282b709bc064815b08220054079830f13a62b5456986bb10fa197c5688121158a0ca49a8920e82b709b40fe815b065e101c1a9415b8a9a2e6200ac0150022010c136826f06a609bc13680f3061e274c56a8ac1159615ec2088ad30396197c908812115ae0cb45624015918609bc01f826d0086003c079830f02fa00544e98ad515822b2c561857b02b60cb43148ac50242197c569840f076614320adcacb15ae2b542dc858c802b05f4461826f074e00fc02180150026004400780f3061e549c196862908221034237809704da085c1c880b711d62a3c229896b07b62a9c2b284e509de22142ba815b0cba07940d8881106be2c7a475c9df168e2c245a288df8242197a461c26f04da010c008832f021e549c1a9867d159e104453448b3916624ba44cc8b30e69214e5068dee90833dcc4fe47ada9da20023b3c29d1385094e2f7890a8453094c1148511254e2104ad04751847601b2374d1db22990bbe3b382ee8d4b01e403645fd886651ba2b0c03503e906a631281a888bb237c474423184b608c49be42cb849a4c14123824d260a0804008804f059214644a592790356193c16b826d04b601848738e410671091e123800b0e15091e00582471166153439a832f1115091e03c8561048e0b2c0058517288611722b0c2470ac21744165800b05ae09e419486e88ac30b2c123800b0a2e117613c82730826252c1948e468597091c55c84cf0c52002c28b82cb0b9a19d40128273106211cc2b38ba08597091c55c800b0c524772132c5c304f1091e5cd800b05962e6c26784d104ca002c123827904e608c41308329065e098c50d818708e605ec21b85fd167d0e0654f897f15321d4454542659736002c1658b9b09a2002c123829d04f209cc194832f04a2061c22e825f13720c6413284e90a320b941c086a510a63d04345445d9736091c0058279030e0cbc13982510652133c012840b08ba15b4030893d0ac237c42298437118515860c3829d05ca244c7a087ad07011176123800b1736133c13c8329065e102c01281872a7a311422e8519126a14046a2856111d6115421b85fd0edb2a6c6378c7d136a31e49cb8bb68bfb2afc4b48c37003e05b4530445d988a54f426882730816061c128829d05ca226422e8381151e1db222ec4cf09a2158c12e896512260d1c0dd845d0bf9226644c94bf12ca099a5cdc00b048e09e41978ae3830e242425d90cb148d091e571824700160b5413c8329065e1ba65a18b99168a277c5a48b090d6e1ba25ccd4cf1282090c4ae4b439bd219f479f4ae3848e2ae62e1896f801609e2482c6c30ada0a0a377c1d727a9091e123800b05973db413c424780160b5416582470dde102c32e827904e60944ad684cf0cf2192403088ff053a00942b6882d01620e0447e8ab90a7250541ec890503ca20ec4b74ab991fa56b45578473251a11a48eb896f96862cfc24d8a4283cb248447e8ae31ebe0792377c24700160b54165829d188a102c139827904a256b41c088fd12421bbc55f8eaf282a07947af89e7086a4812490d52312de090c79746ef91fa1db467184d996962cfc24c8b42870337a433e87f683cb07941f38cfd006238cc84a83811ece1bbc82a41e59ee607944904247899e1344005856327aa091c33c864f09b1091e00584d10ac64f5416a953d08162ae413c83292b5a091a3b6cb4b168e263c59e865913be290c0df876c848f08848268a8f0cb2091a55cc42107b52ab60af8aad09d9251604b8944954b2b1456b89d30dd22b4a52fc45b08e9211623b8f3e902321144908eb31021296e2bd858c8acb159411a49f792920d94acb8a82921324247a78fbe921340347cf816f22f1241e3448dda8aa700944398552908b42ac55290da8e270bec55c81ba88bb133c22e436594be0d9453f835915190d961b2837118611606389953d10890de62c0837914b6241a14cc2990619115e22b89f687bf24241ef45439bce150a2efc639189a177a52eca5d17762e9c6a08bb4928b25144a04b9780963bfa1c1c2eb07052c161758b0485fb007c17e44bb8976290a17ec2fd18ed0b8e21682e294d328dc56a8ad3158212849b54387870e487a531cb59167e2d345ae8a4716b60714ae34743a62a2f5c5c7467194c6128424f8a68848f2d245218acb167e) (ReplayFast.packedGroup 6 0x191c388827101160bfc32a44bf897e1adc35c8c52897f320c35f8c54891f26a40478a7085bb0f8c3ed4231849208c2113c82d114d08367a9903705ba4b44763901f041a02dc2068411044e141c1d786df097d089e5a389df167a089c5a242dda5a23b1c80f83e707c640f424e9026841b0b741278d6f041a40f40be8373091e1962106d03b203e0b749688ec70062093c1d78783041a1bd47ef82311fd2113480944bfa03e373c377804b0da6409a16ecfd7097e02dc7a987930016092c8028fe911760b723c9c7931fad12fe03c8ec71ea62374802800b097d23767a9902b010640ec7eb90131176090c3ebc17312051e4e81d8f532026061c12187d68da73abc7ef420d8ef21ccc292804b0f26083225fc2472846404c7eb82431bd1116602686d328490d561aa89fa8607487c181905e80bf145c02f853907ba11641ed8d7303d2188446485010b4212fc2c48e6e80b34c043c28059152d209e46e882722a9237646e9149087244d246ed0ff086a44c2256d129224a448487d84ad224523568168a5091671a3c34b869f0ab9228e10f823b0a9521f6713843f1c4521567dc8cce87d700dc1f5484181a605c43efc4410f3b00ec084925b077d186628b87de86e71444a9e86190a8904b6096842c86cf2e145c389a116fe2e343ce8b8a852b0a541b38c09171e0d645fd43678cba2e041b3837317dd186631586191b09106606c8d7b199a514c20c47bd972e42d238fc71f13b91d862b18089046d1c4e3b08bac855b056c1568ac2837316a40dc42cd9296295416687128f673a2c7bf47a98f524ca451d47a981ee52923d3c33311751df63d38db68e3f2cdc55d8b348e17145444145958bda17e419b450d824606fc24d850d01f21652230ca0b08c11a2e2068eae82170ae408546518a2e4d0c9fa89610665189e29680e5282a114c21584e90ca256c420188a68b573e1488585ab2186189c39791070d16419c01e86f3089a44722d5c6270e5e1e042d5911f25a20ebc77e45ab8ac6092c34590670e6a51bc88e89f10866110488a8ff3251a16ac87382a08c4f3e14313868b20ce1ef488546ef809a0f8c38f444f8a2222cc953407f8f66067c03f844e8c4f1a2c31390668d17093c982824f0d162364170468ba20e3e14345823b04820804861865f8022197a345d423220e0b547f98f8502da002c334c187146d197e16595788c4f090c88346098c120dec1ba8af48c1328ec1b78a408abb1aa42759381031113d64f184f5145e318227acb010646300223dc57b24050e8e33483a287ab0cec941833887431ae4304414f835a053c27a42f7952e4762114c5d108e500ae015818683fb0bac6f240b1804a23e2015c5732a62523c2688185029e02c446c802a81631b0ca0d8c388057523ca9884d1030a15b42b381af00560e84208802508161b0c0fe82470a8202c45db8bcb178e268c5e089f5175608a403592c307c2350a0fed48f2a6213440c2814f00560e8420881fd19b62edc5e389a313ea01ac76a8edb08f63b5a0fed48f2a6215b42b384d1030a06bc1d080250d8602c62ae817880571044385862708220094a4784d10d8600ac02181fd0ace150433c89050dde1ea4058827484534224841847b210900aea9883a10c4e159ca478025277e134436184c30cba058c8ea818523ae0c6403089050dde0bdc472865f08d605ec234822902f20f5404b84af0f521f0c01594688cbf523c26884110d860c648ea889f02f209cc2b386ef23aa15b454b826725a2220c4e38b3e8c4f54c4012948f09a21b0c2b3856d030a06bc2aec62710a9139e01a94470ac10e86208870b0822009420593bf291e1344361868b09ce06ac0d681510ace15b4027885500c215740bd84691d5e0e822aed5310d86523c20880250ace15b442a86790c9233d44828151277e013c0d6840b04e6099c54b92d111a2084c2ae8de902be2f2c5e28bb713462f043ce8b928abb05449df804f03de54c4261865d02c60bdc55788410cbe157421f877c90ab19d45d084eb08e51a2ea98948f09a2189c0c2465f8d1608fc87690e91de643c41f1865e8d173ed47de8aab0cbf10cc23d8c748c4f1a6434f8411004a102c361948f03560c642af941b0a2e189c2348473002e18a442a4627954e412c2e68df689cf523c268818485ef054402788fc851318a4661418b851206c4451887d0b86104c8ec80b30ada0e5c12386270a32145c28884e909ce13940c5955505ee46bc32a42f781660e5c17b8e471b0e19561d281ba85ef235403d8ae28317476405987290316057432a878505ee2a5a0c5c0b30316197c46a80790d162d0a32fc3a51c95062e03d865f10be307c60e89ad031629ca461ccfd2335228e0d886a490fb06c413c43b58af215ec5ee428984e606c6064806d0a221464313828901920ed42b6841110fa0cac18788a312822e6451b8411299e05b40d848a3861e2a42442d2770e5121f6208856d076a032431385190a220c3c5488b9915790ed620685110a320324036828904da0cbc0ec83910c4e145c27394c508220ed49b182331abe0e9c7ce887c876b01b405b8945076921f63948a628faf05cc51b4761946e2f0c6a08bd08e27244437bc71312450a261448810876b170c0ad8d5a85130a2431385190a2e14440648015121216e43b08b9914e10a2606486270a2e1444408830f231a))) (q (q (ReplayFast.packedGroup 6 0x8d4111824d001628dc031830f081a10440ad84c50e262b241798eaf001a05c400f424d80161464123894d03ce08d4031840d02b613141798eaf157d088e16b82d5044608d428c832f06560ab416481e7252a093c007801304e2391c19782710a964b44195830f048e031c166894d04ce286c10e89692a7a10440c386c110ea297443d88ec846b093411a422385aa061c16a82c9055a526c28c824f252a003c11a83b505ae088c1234281a54254f447d4223841a0a74166815b067230bc1748feb1d72401c80884110b360ebc28384bb097e285c5a2891f0ef2088c3a484a309020a021f6c5070b36199c21f8222876b25a4123815b20ae1a2c26242ad8a9a0cbc00582350a521c2c26242238b8a4b0440e41d986fa4e920e5c57d08f9056e11181cb1a4609bc0ad82ad04da0e440ec81cb0d921034063832d0eb20ed457b930510bd0ed60ad82ad04da0e440ec81cb0d921034063832d0eb2032413783b51586275c57f8af10afa4c141f68a8f0a7a4a242088afc87db2b6c57c80a70972275c1e08187263a28ec3d181bf0e8e366c12b8145028e08841a68af2876b217c08a874b03fe003c27283db003e221c1618968855b09bc1f681cb0c5209b41c881d90d921034063832d0eb20ab40458eba855b09bc15642238b06072e208826d076a2bac1da8b77076a2dc42ca8e2d0f8e1e6c3e588050e1a072c35b83b5044610341368b5121ca4c741e08847004e2c4a2cac9eb076b088c319853f0d6a1034136857d2a021fac3f887b1100a1e842ca8b4f13d22ba4937920b263a2d841da8b108b2b09b4206857d2a021f9c91b826f2422072ca9289d313aa27842ca950313b518ce13689ed16e6418c57643b58782009a111c26f04da18cc1da840d04da2d145a484b3167a2b844ef838f014e072c71687c7246e1e6c7058257263a0884111878b16361b840a2926a876b1034136826f0cae32145ed8c831442321c5de83b51a9e072c61f92db09464d2c5504657969609b45a28b470cae1fc43e78fd51c5a127c50f465794122b82319cbb913e62eec5be867d08f7072c23d461b977227cc5dd906316f91656064826f0b2a0e9c36485f788ee01b22cac54102b6234a2c1c32f1a45154e283946485ef02cc17b45038ae627c2119c49f046513f61f684fc89e751dc66f444f958e3a22213c30f10950f562788426868f144c487428d83da0a32076c39501d90d0e0ea8a12843707a410d42fb8a2e324a179c5110a9614bc468929b2526113c462806c859b022c32b92a10ae909663e392370fa60e3c3908259023a4d72165c5bd19a108ce0e5933c845311dc35241b18d6a1abc6434091812250dc045856303d615b4361823304ba06c433a82290dbe140417982cb03ba494c16685950b0d0bce3618629002e494c13a41b1811609e404884d10816158c12e81b10ada50dc0f58a032092097c12d8d87122a24f2119c2f3012211ac0d8856d0596280c12f825b04650bce2b1856d03d6236c3619437011619d44b386a8859706c4048808b04ea097c12d847304671b0c2b694370ac607ac5d085350bee193c22d84d10ec106c604886c302fa1344045922d04f105a632794d90cf102462e1827901171044064824b068606c4125894b0c660184165808b27f6092c4a5863300c20b2c4f883430466154c0b48b2901160f54048840d004208d414e8a1723d638244fb870085970d0c319824b129608cc2a9816901224f14027826d09e60ce211ac65f040108ce12594370c6605a44a58091129a158c2a6832b0c361b0432783470466361c02782cb27f60044010950c82d3092c1a1806c81230244136824b02d20d0c198806c82d305a412594370ac6097411a951d03b209b437b4235849607ac0b48d1f0ada140c0d581a3030a07ac319824b02d215b468f85030ac609740d189f1137204cc0d59437068608d4036930506760bec360892f24f2227c3ab872906d62e7479142358ac60974a1b82352672248c37b88f700220dac32787290e96238487382f28a0709c4a1b856303d6097c12d86eb061a0cec3608c9b0c9e013c01087228687104423b8169012209b412f824b072e1c4411081eb0d8210444398a170d5218fc327840d13ee1c7c5cf8a4d16e20d0c59141698192104438882ef081a092c2b1873501221c4413684110e3e160c0b48927146e0dd456c43df88a60f7a048c7670ac6092c11a80190fb654f44a5840d07b6104403e85030e6a24d438880c904e202dc0ad88dd003e02444e348dd968a2d1c5708aa314851d9e2b1824b046a1f6c49a87110c661d9c8f582e68ecf158c12582350fb6104400889350e2218cc3b38adb1476275c57f8afd0af606fc23e46098c122cec581836d14a51f6e12587da917726044988f9302da40023edc63326724124138479391b620f423a471183a6158c12593d48c67032431946df849650dc48c85a504be248a319c5170ac607ac125894b0dbe1c443c9825f04da18ca3c9c24b0e22145c4a586df19862952388c7110496145c4a586df0cee19d4a1b856303d62e84239806c8e23145c125894b0cee345412f82708dbf17440f585170d82158c33a801714aa08d401094d50dbe0cb413846dfaa3a09c2369c6c1002e43f2338cf6520aa09047b345358ada20b45d0446388ca118c29a83da8cab28dc33889bd179d191e2a5825d04b6) (ReplayFast.packedGroup 6 0x154e00186188a97000c3134089800602222a2c0030ca10a6600182988a87000c44c4461800611820dcc00303710fa600183e888af000c22b452f800624ea279c003150113ae0018d7c82f7000c0bd434980060d2213ec00304f912fe0018db2897b000c279405d80060172240c0030c05035e00180d68833000c54a43fd80062eba1eac0031f390ef60018ba0876b000c7bf439780063aa21cac0031a390e4e00189608723000c4a943858006246a02dc00300b50ac600182b086d7000c43a433f80062132193c00309d50bf600188c885e7000c46242ed800622fa175c003116d0b9600188ae85c3000c2d442dd800620ba162c00311510a2600188a68503000c35441bb800606ea10dc00314ad05f6372821a82c316cc07981ae824f525c0b0922c8227110409340bd800652142d340918006077434186cb245a024405e840b08220094015856d0ae6091c54a82890bba185c2ae829b0b46498c131947f02260f54a6541138d9607749168473270a0cda048c6cb03ba48b42088247284619e43248025120a23fc2b9868302fa02f4015807b066e4b44085809104a203b410984372a762bec1628de905021d543388fe7070a3d4205ec00303ba102c341802b08221b2c2358d090ae601ec916832d0c3a18a4a11856d13721aa48248113119610dc42f89e3181a26b45c48c17182629cc04780bc855f071c997429f97662caa14dc25f14a906fe0df922884730dac11b422ba42214fc483420381ee01fa0fec003228d07de06982a30fbd07d6001845303ed07a628b81e90b4a53ac28086750cee22aa0dac24b129506be172816105c1069e031806c824f10fc10641258006254203fc1251e9601fc75c949b1f96069c80880b7011653ec7f1412580fe01e475c407f9e96069c808900707ce141c1d5802d035e352c6a6900b01060eec3bc87830ef647cc39991f50dda1b540858251024a3f6c12d8fe303c636ac1fc8eaf201201342a986ef284a1ed4a3583fd0d9e1794093807e835f069c808823b049e3f2c9688eb91a021cbc3c083af200d069e96881a7049e144444181af200d069e9688eb90a22401c0858251034e220c0368fdb0a9a12743129009041a142c16e41af9d723f6c7e581af07c64024806852d254e1894318820d11c233f421f900e835f000c7e5850f1d72012c81f8f2d07f60a7411d81a71fea238449686250c321e9a03fc1c70d6a1de48f9942528ea33ec9ef807f0fe1069e0018eb9200e002c24e889902fa40243fc938707c62cfa085c27102b609ca07fc2b3053e0ad47e340db949e023c56a40d982c24c12068c1c72abe4eca042c9e3138a03fc4eb407d8a1208fc2b040778a0e4e2a001c003195a514c5d8807700fa2e542a580b70476021406d8d34810b018c06c80d1072a0e441f380851d5a106206dc0b71bb23acc6c9407d8016152a03bcbb1195a000c06880770a96002c11d8bb11af6383c6e28dfb1a1600f406d87270e5e1cec3c0807d286638140c78e0c80fb35ec6ee833f0456380a03bc077016e2e5203bc003061e0e4c3538695034e0e54351839100fa36c48c494310b4a174414d801300361ce47d5807710a901f603e8395072231b203ec0c900f9021602580310a0e14941f3854280fb33246678ccb067e03641c983951609000e6568003021635ec1ca8391025201f4085888d035e514203ec003021636c46bd400381b20e4c1ca839103de000c1768d3b1a1e021468382af0216342c16f82eb17ca2f8c1ac835d16fe15cc5f64003872a0e4400194410006144c03e80d101b250746678ccd048650ac15987270e66228c0d782a10a8a14b466c805105d6332ca19941919c210ec65f41af8c4a06d2001d41d021601f429e80d103de0e541c985ad0ffa1cbc37987270e92333c1218ccd19d603641cb8391043e10e4670943305be332c1758bd904062f945f49227000501f603e810b82fa06d204ac0d3020101f604a807d036a0344312850f007a07d43938733254e0a842968f2d07c637fc0fe9433283239440858d56812b07bc1218c5e80fb03440f78395072616b43fe872f0f02143c69680d1072a01f40da8f2d07c60e4404a89f90d3a0e4c0d381af0722439c0c2811110f907f606c851d0a5a07f49da409596d238446ff8c69282637dc6a4407d83de514406882df28660a845b484f7072a0e4c2d687fd0e5e1bcc1cb807d0472025404080831ba102560688f2d0bfe1ff4396875d0e5e1bcc01e8095268201ac193887d02e60dd474a8e2f1ce901f60f782e700fa4d040b191ea85d3168ca0a42d788a656c216ac52f0cd50b36229946285930a94a1042ad91b63eca140c7a913c509361d5804d07c60ef211ac3e71b5902b6056817102de3e8a056c0ad22fd088ea998aa906ba29fa0f3cf5722ed0156818896d08824732020c04100aa48620b0c24f02c2146411182c905ae0b54123808b059a526c0ad81871d3608d40f38f1d1e1e3a9477a87ff1e3108d67748e9f1de63b8c3ff8eee83cf28dc54482410cba3a9c75084bd1d6105860b082d5030d058616a800b03ce0b2411a85190502091c4a6824d0402004c008800f05ae056c208840d0016018c6178acd1212032c063854b098a05f44998eaf001630bc1878acd1212058421b82fc82c30ab40b081bb05fe539a156c58108ee18bc244424d80161464123894d03ce)) (q (ReplayFast.packedGroup 6 0x494026816d02e635a209dc187024b0004111813b0322168c93d8365004a04940ce8e290966145c96c8cf10c5a4bfc14e85ef033612243648196833700040c8819d25b20b6414e813b25fe0d9401285a30a2e18b4111927b024a38a42598a3f09220f443468409034a066a092c5a302aa145c51f91d507a204921b2c223079d067600081910b4649ec09d8223097212cca98864d0a2e19dc2b985670a06009446d8501077a14bc172862d2b462f0c55f8c72832303cc111813b03224c6400084b328fe122c246885b0d2e1a3434c85a1034206ac27583c71a5e1194314829d033748b40cbc71d07c9064625b84b319224c6425984b7188e00042d98687032e0644340947f10b6328c1e48ab4827712d42598223146612e464680f30322066c0ce8c81081a04ec4df42238822102c07984b9096a06440cd819d04462894638813b136d088e205800109724bfc671807b053a0b6416d925307ca0d941ee857304450f960b8804d1c3635fcabf86930f310f761b2857318850ece8cc86170bb60ecc9f6807a879f12e42598b4e87930da499043c79c5215cc10241719c7e0134000851725a233540168e312afe1e643ca86f50f8605c40da8dcb089a38520d4d3f5064e47720b8c4b50966197428284aa824b18b4204404d9a2e0134695405381920f12026c05319e6000428b812502e219d433b8d31004a10cc692935f0b46505422a8d1b0b360b944558d3719fe141c1f0804d0f1234820b8c1250002145c0298cf3035234dc69884331a4a168ca1c94150bfe1b5468d41258002145c0b8812500a633cc000935f08a6346c25981a9287234dc3148a7507c231da092c17100a633cc000935f08a6346c25a84b30cba1aa469895a3094e32ec09287be82e312e425a84b71a4a05c43bc91f50f4a107426f83ef1a4105c6000805319e651bc67c958f0409014e0008d2b00a634dc062c1a90c4a154a029cd31018a346c68b844100a5031669880c50882345a062c1711976345c1f380c482e334ac69884b70966345c22084970ef21e9420f8d2508a652542058c9080a70f843688052824b47cc1e440c5897212cc63b840b18dd013625c84b72371011e04184b9096a55ec388400180021bbc06286a70886345c0b88d531c7e55fc3cc87950f221cc436d87c30f0e00940238e37086a560a023c125000a38ac25c84b7008e50f41e38e450a3a1522023c0051c5638fc1ee80470099049628c86e51b050136072842f000a38ac28088430abe4c0c09295a31c8a0f9466a4047897212dc28e83cf008e01349388cd487bb12d425984f709d20f7466a95a302c6322425543dd89d212e425b83e5009a39141e785271106369a002c0e5282a114c1fb84f109ee13a427f83d70856100c43f8385099e11b2000c6ef0886031428580010dc2563421c843f0a9639dc0028e57282a114c27884ff07ba1834210400587c64b4467340018dde110c0b886a7018a33cc000843f1a61000669884b9096a12dc25980010ef21dfc8f991f50f4a1f0c1f883ef2b06129c00284db1a4a19741e783f71a35000628584b9096a0efc00083f11a221e5433387c30bf91bbe22180c51c76142caca86e11a5514160b98e14888705c435380c51a4238c46ae8e67096a12cc337843f0ef21dfc8f987a50f86560c2548e6102c6110c72683c92b463372221c6ef087e19bc3bc87a52b06398432e8e6507ef3114a0a4171818a12d4259817107ee38c4222870087ef031435383f70a0a05c437b844307ee14140b886f70e151c4625a84b32af905c625a84b31a2e111490a8d310efe1f0c25481711a210fde38987111a2e348469b8511242a34c43bc877f23ea1f0c1fb85fd1a0a19744a547118e2612d425987111c621c0690a8e670e021dfa389c4450887110c71f47118e16142c370470b896a12ccabf95931c7d1c060b795908def111437046ef896a12cc337843f0f811b963738e148dc355fc3c78d2c80e7142c039922f0ef613743ee46d587c24144a1e46a7849e1a9a368c6d128791a9e062824b0476002c36a86a71a2e34446868d310566546a353c0350dca1b847338dd70d4e3892372cdcb1c623854353c6a70fdd1b86337843f0ef2087c8fa82c12afe386a36accf91b0635dc6bf8d910a16020421f817307d51ade23586c710d11aa625a84b3005654c464a45fd896a12cc253454b887e11146b440c5a5a233b469e8e491cda55fc3c891f50f0e1de41e483af1cba3a6429680c52a123652062d2d119da39247368d3d2afe47d43bc83af1d321e443c383c91cba3a5c06285fd022639f42a58e8c8d4f485c1fb43c9897212dc02683e3079104ee03582af264e04ea351c5d100c21eda34ec78d21191a56209852d23b1050603581c70f961f3438686fb028219ae0cc82ae8cbf0ddc03f46578bda543a313c35904d62b921acc627159e104432f8b5f0cae0dc41ac8a47163e022c9ab465796b6278c5ac81c90cae4bea32fcb5913c6072452c86578ee61f3c3d746518af24c3a319cc2d1455189e0ad8b2e8c3309ac0364603812209e2247c48f0c05185e015807a8c0726a45fe8c0f1aa2302a2d6c0910822222a2d4c9a918162ff469f8c0e85172d6c597828b167d169eaa08af88a6b2ce47448b728007000c29a459b800624aa2cac0031165160e0018e808abb000c3d9437380060dca113c003044d) (q (ReplayFast.packedGroup 6 0x47d43f183f52b9a11e47c780e512f210bc7c08c450cba1a6a051d2d11f123e5c90a87830e62028c3f08f5881473a8c7c48f931f1a3dc47cb92150ef247d4ae68f8f010e156c1f983f907ea11e48f9803b087e142c0f1851901463114a9e93f526860f7c144894f1f163e54291824d1baa507a051cea31f123e4c7c68f711f2e48543bc91f52b9a3e3c043855b07ea11e4079865d069224fc7c792150efe1f0c3f187830e0e1de48f980f31f2610fc28588bb1f0e1f1425782c31f0217142608881293a13740518453283e3e2a1a4c519022a220c22e81ae847b3e2411d84191f263e3411e8f5929360814020844111763e1c0c384fd0856197433b83af022a12041a443af9d46156c0438f891f2a24fc1d787790efe47d43e183f5095e11e44a1442b840a01047c9851708323114a9e93f505120c9c7ca925f0bb2141c7c0829d108108f611e8f86828305049f3441f8d66205c814441d93aa4c744f0441b8d5a200c33644058e862f321fdcf670ce208f41218f7c87ef135403583f1968a215c5a5416f81e605bc33442a380fe538c15c82a320b502f607285a3017901ce302807287df05a43c243e9875206941f2d2530a5212743dd43e182b6104a158c2eb05610d9619b833902b6091a1a5c67506c9097617e825d0112013c12f834b03750f760d181b323ae160a1e7d25308ed0ede8908241218d069e308807b0081018e03192d11e0d018e1e781a700c60edc49b41a7849e069a1e7c0630ea10ede7839133076e0f8c1f3913d2042453a1e4d1d908250f1e23593f0877b4b2c03d807e873f1abc12a42938d721acc6554125880a04920f8c29303e20a5a023c29d008e238219fc4190cee0bac09d430d924e367211fc8e9035d08d63be8daf1b6d044e4f089df13aa279499189d880833fdc089830d0a32093c75b8041200604542a6902109023fe445d818713960f8c54d404182263fec1868eb71e923fdc01b90011a8e01041d787830dea02ec11f8fd88177020c1d787830dea02ec3bc91f50e66141c01b8525009608d473194710fea106c1fd86b5017204842f3857b067e120c2ab83f4847f08c47f0844d1fe9044e1cf8ff9077a14b48008f491fee08fc7e48ddf02264bac7ff43bd9e923fdc11f8fc920064b447788eb6873f3d2411f839f1fee3f241f18f2c847f08fc7e4404187ce0f8475b80411ff10e7e9688eb686cb19dc14043458f0234b2186cf491ff6526c7e4830d047f08fc0b48fe0861b3d247fb850f1176139a01ec29d0bb635d403d820c806300dc018803d1d39096e4f7832316750066187830d0ada159c00c803f061e17842b9808b004a43f429488830989006618785e10ae6096c6f785e1004a55440708019107e4fec13c40e181c2018200cc00f0032112441c425b861e178440a41e58246071c03581e48297052c0cf4189845a09e20b4c08b049609e40b481890ac615d428b8735044f494c23b81eb8d922ac20c4c24b011609e4929816904e6097c12d856303d61b140c484130ada1e4c14084190c9220b4492839f02e106262888695044d05a6125808b04f2158c0c585750d8a01b41d481a110e208dc93c808b04f2193c33c85e1245a068c92983450c9e022c2b181eb0a2e169415889570b0204ec37589790e722acc1398587002e06242388169121216e44dd8ef6823303e407e8a70817b010c28d82db1c5202f408c435380322642172c7b90b464a1a042c7a901090a6e28982e50a91005633b86750a2e03841408573030e00542d294b500ea4d2c9368274802b00ac01f80e1030e475c1a9801505350d4e01285170cea19dc2d1847724f614bcaba859a802b00fc33a867701c20a042b981870a2e00ac0e9894d002a0cec96885f6802b0054916429b8ae60a6c139433588060f5a14dc6750cee038414085170ae60a6c9e191d523ae00fc015865d02c601d413185cd267e0cd40ea833724590cd619a89f908ee12b43748b9c861b178444540e1a3aa00942cf867502761a7c204802b082647540c3859f0d3e009428b8675007e00ac0e9808b0ae6061410281510ace04ec15888db04ce154c23a835301922fac30d40bd8bba00fe01286750d8200fc4398280807f009433a85c90b9e17443608075106e1c9434f807507d2009429788350056074c2b9818727f6475c0708df906ca525c6fb8155061a00fc05e8beb02b638e41a98f9080eb094403a883086cb004442c42598662084c26240018002096219fc0010a9d095600091f8844700046cd40cf8002033a0fac001280d067e000819e833b17342ea862c8337193c25f40bd897a02f49464197854e065c12a8536832f0a9c3a94191a0620154089903282e311d4352412588c60f62026cbf129262c3a023c1b910bd0006092804d02e2000425a84b3008e399c6ae8e6502de110425487c30efe125c0628e6a808f0134000957f0f2a1f0c0c88047018a05c402686e10a0e049474887111ad9011e02384d1009a55fc8fa8779024a05c4000819b1ad210cc6b0819d1ada141c1d7958d19820f840cb8d58833b0314000419b82e20004220843b1cee066c0628e908337011c26881710002141c1d78e1319ce0f8472b819788a6525420281f4832304940b8804d1d06359c22087108277145c33b8567067e1402023c13b0966011c0c88a4c808f04940268e1b00fe56bc0238e248323) (ReplayFast.packedGroup 6 0x10ae2088b71083a293c2158b7900323a22215d2691b8e2c9220ec41116e20e644f588e7255e4ab457f8ad5164a15cc9768b791cf64a42207c14706910fd61cc89eb061e0c7473d8aff0be253bc5bc83f5093e2d6a1fac3f50732018c952831d1cf60d7457f81cb16490fd61f6881087e7027c57543ed88220c3c7448b7087c310445b842dd8bd613fc27484f122ca14a416e43df8bd616c21abc51703f90b8ea3182e2823b1b2486f409984de1044135809915d62cdc4f583c116e21afc70f87c70f364c742068b50813309ac1e083df01322b7c208906316690266135849d078209bc737841107be02640e48ae90af6133497290231b720d5c2f887b71b02326204cc1c90f5e21848e58e8908fa1f2c00683170d121ec456e809920be04742288ae687bf27544ee857b29ee1fc43d0840d08390d5ea7b83570af653dc3f987750fe21f3c35e8e1f09c2218c749840f16150e16360863510a217b401283848507009414143d987ae0f642789580877314b495343ad8c722c021d1c55f2095046e18d811a86e30dec1de41bf863606fa1acd5a904f10a2641e863a847f273c26282892a3208fc0ca4353865227a219ad0d713b903c693b842d01e10c1640a833900c50ace26c870e856305041334293803e271c1598822802f1b0400b403f807e4e02144c67705610156079805482d7158c323414f8356053a074c0e902d509b635e829284bf14c419a400f801e0d4a0e1c1b30385000e2b38002846f0eb422c422f8d1a134a0a7c151029d08a61878852843700944e0417b82f6086a0e1c1a308ad06666f78815050e0c120cac43706b105c63c0866e82d7117c64e9554818327bc4cf8b5503ca2d9a006c00d16e603040488b7b0822102c4f68b77133a2d4c0e38d9f0dfd030659c800d16e605ac0158a5103862ddc35e80c1001a2dcc0b5802b14a22ce41b8817082d700345b9816b032a4efc9544195967227b40e48b770d7a03065088b4916722ddc35e800d16e61044205899d0c8a2d4a006cb7701822dec0068a5103260c0c56b4193801a130c06086f916f629440c9859d1671064e0c98aed001a130c06086f904de26741448b7683270304006826902d5030606081718ae62b5a0a9d4bd0bf217d433940c1801a29440b88b77001a29440e28193133a023c93087c90f9a1c5437d80c113da06540a9419396ee003452881930fa6132a0c9c7751a06056c59c4153a6ee2d7202dc6bf25321f4c3ba84c30745003602d8b39001a2b5c0a9820916f5054e0c9805b96ee016c5bd85e10faa016c5bd80e10d8a07540068ad704e654c45b6818502a2054c0c381270282066447e414184be08dc325828080b708a4576826d133a130c02d874d02822d22114c00d15ae353c9a58b26801b15cc5bd8b77001a09bc134899d15da15ec0388b6d092a5702006c57316f62ce40068b0106de4a9402dc49f16b9003602d8277133a2ce42b98b7b16ba127c68c800d25520bc440a405b967215cc26188c103a614d41878def102a113c88881531b0208bc02d8f688333124c5ae41938986006429a41758f961f243868715027a064c0ba417189422d720b5cb7b167229445bb816b19ca1dc43f6858e82d72dec59c8a5106ea05ac5b986f9254905ae59c8b7b02d610444ce416b96ee2d241ba816b2a820f7a068c06b2bd20664068416b8a7e05ac0a0c35f16e64f9c3e686fb077202dc0a082af061e027c5768269045105ae1f0835f0a7e2dcc9f387d30eea0ee40e3806b016e2ecc74492fb02d60c3c8978019102a231c954828702a64bb4410817087c30d7c29f8b7327ce1f4c3ba87cd0df61f2c38683b9038e01ac25d83e117664beca1f82af02da0664a7943e1877214fc1af8b7309764f9c3e686fb07da0abc04f83e087db2b5c0478d8e87c309a457643df88162d4a1dcc9eb13da14fc4ef43b793d6266c0358b46875f491457b434999ca0dd49b8828486070df40e284a325b61a149c142f182a60a1c41042d585720acc03f4289a4a24982126ca19225e281c18f8a34847b0bac69742058d8e24e2018c5bd26020f4418140178b9e005a016c03119de3b440168f5c807f01ec01f859883ff139427885ed0bbd078e92983e083c318543108a78839717c41438d81297609ac16a926481d710440758e7a822b0bc41f1844681d73a4c50b81ca81cb4eec11685c0817753bc2958a30814717c441c409388ea018a043c6252b4d012e0b48033810e164c11d81ff040a010420c80870a32526c072823d11760edc220804b218a078c04080a30f7a00cc06a80d3224a43ec2d182d101d6417c47b4033875600cc36b86d90d9e1bc438187790126040c03583b881470814020888326fe44ac14e82d10a0e028c87d404b84760814020844101ca0904864804b0176220c9bf90cf053a0b4428390bf0147034c3ce404b810609046e1823b040a010422083ab00660784025824d217e0b4408a80a3219d093606982a91b6907fe04383b703fe0124020423d942a44a20ffc9770a16021ca4d80e50a3203cc4e692151176061c3c187070dea00dc11d81ff053a1e7408280091b42024a072cee504823bfa05dd0a9048242d2051c3e70175021e0318f71047a08ec7c98f971f123dc47c680a30082021c7ac949b0a3247a49a48ea3278e3e5414e8f8707da3e02043c55b010e10fca3787790efe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c08284450076025400885ab02020334003843b00ca1bb401d91171df2444c166910d07c601ba008c03b0e0e04040668007020a10ec03287310dda03cc00892d1009e015402d85a50a360b442ee818701c1016e3fe8edb213201bc166882880ab169421d80f3010e016c02a87fd1f9d015616687fd138e033a027c01100761c1c0808009020a10ec39886f5009e01543fe909680ab13f411d93411f6d013e00885a503da00ec3838101019a041439880f3214e013c28d82d100b6177409694d524260e8c64d404f8ffa2552008d2d10e621c1c0828011009e00ec21d84450dda1a4c76f909d085a114c849869d1b79013e22287fd21450046383810500aa00ec3838101000e041404a86ed25a2004421d84451e7600ec06d806f0a2a0f8c81091ac802300ec38381010012041403286f5088a3f141278445268203cc100801112f21d4c97f8241009e43e2070c5d11391033e01d806f1dba3b5c2839463059a112c0678ed281b710ec222803b01e616ac06d952f28163cea06dc03b085a112c229888700de3d1c7988507019f148c1e691f30ef2384a032c4410209016e28d82d1273d00065ad89eb0002016c57f8065162604841898c9f16e2033c06d8b37007a00044f58b5b00ca2c4c090805b15fe0c4c64f8b7107c216ec32e85c327524b44070403d800227ac5ad80651626048402d8aff0626327c5b8803d149e0f844cd81c701fa206c603800c81b700044f58b5b00ca2c4c090805b15fe03f4359815680cb0f845ad89eb0002016c57f8065166e4f443b7870d063a03f41db813e80cb019406d832d24a5036e1f0805b13d62d6c57f80fd000216ec32e85db041a0f1406d80e1876e3c7206dc0650002016c57f80cf86f60d8c52793bf164901960008b5b00b62bfc4f583e11336071c5b88233093e1ac43e587d30f561dd44d993d1082a2cdc032837b149e1cac00694a916c611dc907406593d6000402d8aff16b608cc3e9877527a22cdc24f8321077a1cac006405b800227ac5ad806515aa033c02d800d0b6a036c5b88c971ad62cdc1a88b2481b7033c03283e106b1016e067806507c2016c1ac8b7080b7033c0328ad5000227ac5ad83e1133608cc64b87c9166e1c54ab18351149e287402d40cf80ca2b5400089eb16b60f844cd80cf001a036c1878e7b24a6558c5b88a4f04660df491a805a81b7033c006806507c209e40328ad5000227ac5ad95632b5a293c0ec8b70819f2c4c00083e1133627ac0e38b5b0d5a16d41db811a80cb00044f58b5b01b6293c03280f71626049c00685b50bce20cc067831b16e22dac0708641083503de032800116b6048c5b8849f01ee2cdc3bb81271bd503de1a880f71649049e5ad800102462dc403280db149e558c9e58b368247019406d8a4f01c20f8496883b71e3103860008b5b0932338c5b5406581b6293c00083e100ca2cdc1ae8b2501c20bc413b40e18002019459b8b5b1cf603842bf8b7081c300040328b3706ba2c9406d93bf149d019606d8a4f00020f844cd89eb038e2d6cab1800d00ca2c941c580e101ee2c4c090831b0bce4e64404826907e6067a07bc0010c8627ac5ad80db149e558c00685b507c2266c0e395a916e2127c7cd40e181b6293c0a6807116d5033e00083e1133627ac0e38b5b10360c6c72d80f32b722dc2032c9eb16b6036c5279563001a00042da86ad073208ec14e83e11336071c45e88b9067a09a41a8837f15d62c4c3b2838f013e206c090831b0bce396c067811b01e603ec9cc8b7100ca56e440486d702962daa06dc00107c2266c4f581c716b6036c1ba8369166e2c9401e826906a22dc45758b130466027c3e687d304461bec0b280f681b72d6c4f583e11336036c01e8b7108fe2d1a06dc9eb16b600041f08b3701b62c941a4814916d632d413b40db800227ac5ad840f166d016e252808f028500060008b3716f2038452789eb00b62bfc1b683bc80b7000459b8b7901c2293c4f58b5b07c2036c5b892ad255e016c5928ad5061e054c73d40db96f2036c2e880e1149e2d6c1f088ff16d6126c09186b716c6105c16e83b700f210a479b412380020f844b740db80022cdc4f58b5b16f2038452780f907c200346f586b9076e0c92000c9eb16b62de40708a4f01f20f844cd81c7007a2dc42508141034205d40f5800d06be132409387cb0f921c3438a81bf16264a0c592838b028e4ddc06d826915d6027c614812316c617ec11285bf243e0004737857714d640520f5c0e1149e00f41f08185865e17441f481eb0b2d05d65bc81410342038452789eb15fe0ef41bb836115aa2c94125926a82832de40708a4f16b600f45b884a10d8a27ac07c922d061e049c006832d25e62c4a093c30f16f203845278b5b007a2dc425089eb01f20f844cd81c7099205d42b980da81c300ac1f08b5b16e20dc40ea86c52a622dac249857301c22b541398187030a49a40938151028223f21b8c02b16e200647448b3681ef0f844cd82692b8a2baa01ecb5b012227ac5bc80f7001a00f4a5395a9162503de048816306e22de456a837d2b5a03da1b8c16307da56b457f89eb01220dc45bc43ed801a0fb457f95a9162627ac5ad94a70ae62de21f6c29d13d6024401e40f7877a27aa01ecaff01ee058c01e43e187c2056c59b43e187c23a241cc8deb07ea130c5ad846f07da107421581d3149d) (ReplayFast.packedGroup 6 0x431c890807d0e5e1bcc01a407d8dce01f489c8095226d00d601a844d2269040620c8517035103f6012819d067e247207bd35f085a0b7a076c54d01471b24016922d034a348c1f2403d807a2b6c4c3848715f902562a680f701b6187c076802d245a068c929809501460314289853d0a920a6c6b1863f000232cc5888ae916c217441c6857b0bd20e7c5ba40f78c3e03b4016922d034a06f404a85130a7a131c2a4852d0002480c204857c81e32754243897081db025413b80c90c26187c06285130a7a03b420884c70a920a6c446852d081a0d2c6d486a101e223bc46b40ed8c3e144c2a4852d0c26131c90d809504ee0324051802d018a14f41728411081a03b4959806281db2c5c7498001022615f494440a3805a184c0628095044a187c28992d111060a6c86c888d0e7e0c2c09580ed05a2174414382d305c6196c022815d014503c643b8a8508464a2438e40ed805a144c44185490e7e187c14d83470c9e334a04ac613005a0314289809501da0b1496888830a921864185852d034608bc1e440ed80ea098c48b4095805a0314968806d04d2144c44184c701da02541168267035a036c01680c500da208439c822d0a2604a4022828c812b00b406292d100da09a428985490a5a1864441861f012a0d1c2e880db01e24aca04ac02d018a4b4403682690a26186444180950a261524296861f018a4acc11485d101e323bc7dc93ed079103b6062824f09f9036e016809481b30e844059346816f071c9b74095818a018a047cdef0125021606c8993000202141d88ae4810b09a456780db148e264c000808f010a019428f4085810a036c05b818505dd021606d8a47012a15cc13980db04d201ec56780850cbe2bea04ac0db13c601ec5af809515f503a6181800081b700b460340d996b202de04880b716bd033e0169252816f102c5a6800113c6264c0e386af01424f7c3f886fd00ca030a057c1cf1c3e101c4b140518c4e2cbc29e8051143e28b45118801014e1fc43e787a10f5e4b9c51580af144d014659f8001165e0724313853d100215ec3f887e70046480c3d09237061e0c5c5a680a707fe100497382571c160f0402887370e7a50ec20884790c660e1c64840af8d8e11ac0ed40a988a60f62044c0db0cf1011e047936e805b02242b98047011200b43014089804a0224005953d01520e5c2a240a9801600b413c800b0a8654f4044802d008e102c448832d065e077436380af0c3a223c622807901b209cc06780b724f6070c07891510306097453e84250ea602a2067c887151e271c00f82c106cd02de05b807126960aca05bc07b086e1db2057c047005a0992044c00b23ba00b40058279008e002c2e184730d960774622953d005a0364123840b066e38d4099827304ba022475783db297e0a646fb80ae811309cc12881dd0a9a01e49ed80b701da3b644068c7b00e2022425889e6816f221c5478404815f0e6c042820c815301944908bb6808f011c06c80a9005a0094005827904e605ac1d383a504a209841318247082606e43dd82f700ae14e42fd82ff065a000c05b81bb00f2311469c808912420fec1d784bb04320ddc1f386591eb5022603c8de90cfa29ec3fb4047801600b413c83a5074e09cc123841323b202cc3c285890ac6011c04480af04b902260168279074e09cc0128e4f14be116ca9e832d026a033a023c02d04f209cc20987850686158c2c480b323b20e941d3824701b202a4012818b12960cfc28183b5019e0a0c8248021011213c42c2823901d22214023953b1962306206cc00b01b102de1a58394815f187471a84748153002c016849d123a104a016c00b0116056c07b84c50d1602dc0ad92d101b2022c07b84c5015203f414e802d0a9a0ce41388213015e10441878a17020211dc721410192922a0c617822b14cd02be17c802501160d3c5d1841108ee062a016c0fd053a02a4045815b01ee131406c92d1016e0cac50d8101005a13cc87383911c862fac415402d81ee0404045815b098a03f41958a1b0152036496888d10bfe09c412880250c4e02bc278851d2a7a0dac13882510c4e0a74045823f251a00b455684ed1b4a05e2057c21d084206bc0578436820310641c940fd8116056c07b84c506620c0407e834b119d03f60ad827104a203f407080fd02b6036404580f7098a0cc417c80a916de01fc42f827104b2543c12892d1032a13e400f89ff0232189a07ec0a900f5036e1bc864f054d02a6045815b01ee1314138825101b24b440e9840d27f63abc934818702aa02a4622854301fa0cc419d8545052a0c0400f8d3901b618bc313928d03a103f60548543188a056c13892d127f605540c3808b01ee13142068eaf0822094418782d90c4e4a345568c3c8153056c13880a9030e022c04680f7098a009400a856d01fa3da410a8211162a0d9207ec2710676096458a40f782b60c3c9c880f7000210440458699279a15dc07e823524121c7a07ec015063103de0ad93910aee0c3c0008411142e4b9438f40e18322189a06dc8fd1595033e2b6833f02fa018482482b0812b0dec1014087810e0fa444540878ace0094043857304e6005c1138638802f19d400b4087804a09e413b85690ade43f433a86d280df06243c24065967e264c03589e280b739bc50d93011452483a02ac62d0f75013e364828880231b2444e4007a5a2)) (q (ReplayFast.packedGroup 6 0x21948e093bf237500ce000802d04ee494c0198ae1131e2d145a5857b2b823cd424f849500e22d5a019c02d24a600cc024803b15d2019c4f4403b839e00ea024c02d24a6000433f86890d0a15ec5748aef00921d3c006811b1b1a0f2c003404983aa28e44ea8cb70092363a019c001130a15ec0194067813e00042bd802d109e0abc00686fd0d461fc45048b74809305b4057403b88fa0002019c00113321aec2c887f10f9e387c4b8402f805a002c0b4802d04f2494c13980010f0a203c49083fb0eaa00cc2a88662800f001c016912a800f45ec017807f22c200ec187800b22fe45bc7d180ad030e1104024806708260fe49688f1b003e04e40708707000e040c15e80cd01aa460c166917481c3020c3c1879909ae34b2053c1cd014d019e005830f005e01fc056818722c245fc220840b24a60562024ca9f12fe163c3f887cf2aba2a742059253070100be968804920fa458428783ab1e3600bc0ef8fa301c21584397878122f603ac00f916f0106063469680670dba03348bf9561059a07e2075cf2d22c103a616f894707590386016816907f5037646a89c4817302e40c08145033d032e38494c107ce5152064c02d00d9031e15180ff00820afc15490588177028c09440ab805a05a204cc00b04ed022e0f3807e80a31f447cd40279ce601fa00ec09308ea4c045f58958801700b4013815b0132002c00e8051119e24a404580c70196311420684110c7211bc0968e4b069e048a04cc40d00a2032c063802d004e056c005841104d615ac2b88025107a0264096846f0c7207fc7b085de803b15cc00e85670ae615b420680270d82014406580c7005a056c045800b082203242ae892508de19d42e4813b025a049c0a04051818e022c29485111106099c02885730215014604a85290196031c013815b0116002c20880ab00f6285c2c580bb0c5605ec21b840d00a102ee04a853d01c206440958000815714a406580c7004e104405d82f32606127405583d505da1a3c8eb8466815714a424e80ab004e104406380cb01760bcc04a815b0e52014205dc095005a1a5c34695cf08de05ec8eb849d08d10266016800b019204a406e80991045009e016800b082211dc031815b1bdd002e20880c90016273c01385d102b600b4a21802500da0c142b482fa804f00b401340618c0a0032013c061004e002ca8e80c90a9a02ec03188152a3e2fac20685bc81771044030802708ed018600580c900da0184a9340278016018416e80bb004d029ea76858e804f002c0308558801704d400086bb01d2002c20880c9004e056c50b80a7148204540a18149147210345218a4517d61e7c744959914920c3c82f80ea822b002c0538135000203a429e826b138a11ec51c40a7814e056c59d800b022a3ee40a54115804e002c0a1815b014e2cec09a80e91d120c3c0e58c6a814f04d4251859d026a056c4ee8b2b23a61f1c3cd87cb0f561f4c251800b0822285c074840d165a0534583838d024209ac56f937b014e576c1118b33028e2c6498c8b2f082a03e408a414d804e056c20680e9165604d48e987c70f361d7c0a683c304d64dea0a6c32b280a487c1a08b18804f04d400080e9001610440c9814d029e056c4ee8a411c5a1f2c3d8815102aa0c3c595840d0b7a009c19a41558326055434489dd053e4a220aac411142e3624597415193ba38b43e5880509462054583875b0bce4bcc13d81610c15053e1378b3a829b10441cc862301d204d40c9800b029a0dd443089c4829b03a409a81930016381c98d89c4829704d4005841105de4a9209ac15b08222cd42088b75026a00040058411142e0324526837502963f343b987a102922ba43d6853d081a050c5a28b4f1ef22faa0a5c4111d260c3c0058a4d06ea04d400080c9081a2d142de8b4f121a14f40a18bea829309ac0744135826a002c00080e90822408c50b81490046046c5a241498822285c81194f90af605241358be082931044811860f168903a600080e90016056c2068411100e285c09a95290af22d3a09ac411166903a60ad81490296002c0748209026a2a4a0a5c00b02b60c3470e414995b2002c51b91d30fa61dd4672815b159104d62088a17081a04d40a483032b2e31620a4d597175104d6acb8a8c801700b40054123846a048a005c0c70292006400581d302964b1409a88ac8297056c11a840d02450526045800b0066056c20887d88017061c00580c902924fec0a7950e8017092c06481490822002c0a5847708de4fec0aa81510092009413f809904a5052e01280c90292056c005814d0c7221bc184815b0192018c0a592b2829b0324031951f029702645f5414983f619920a1c15b081a048c0ad806108220c347dc826b0286501423741438822103400080eb05de050c7f7956b09f62ada0a1cb5920da4a94597413f8d22157ca968533103d018609f85d100c200b44944061939e1b042e88061050104fe0a186c1139e1744208863105e6193c06380cb0ae62d9409f41438286273c40982f282871b042e88411005a2ac20a0c82300663e4209fcc2b04fa47a40d74135821e0f72096c5bd026616bc0dd412b8f5a2cba093c15b0251048e20880010e3e2e7c4f48b4f0392233208dc53f001904662a385f1012a4fca057c06b015d044e1ee8e20820b263462b8b2a80fb27bc1b789d6806b3e24127906b0496) (ReplayFast.packedGroup 6 0x9a4094802d00c5007600e824b00161594071802d01ce4b4400d80210026454404780a500da2fac82b812504ce02640f992530ae215ac2b9882502ba013c05a89bb0125029607392d10036002c8a8802d014a2c5c1dc8e212821029600580bb0a99023e016800b014a018a00ec02d198a01b2005c00b005a023c2a381190d06159c096801d034607a41854119801600b4047854729d6007206bc09f030a048a00ec5c3005a023c2a3840b059623dc394801c811f00b408c854c803b13d4031400b825e00b40a885710016220c480905f0356068c0d980d70a9a18dc0b8400b8ae215ac09792d1005a18e4047800b030a469c907801c8017081c2b8856b25a200b4134805b0015023e016863920be024c000800d011e18f48c3853f04d200f2097d2d1005a145c04a85a5030606d429092651d1622c42aa80c90246061482f812f00b202620c2c2130131060e01681818ae601b20a8c02d02a102ce01681a501660ea407f417f9c8e03b209dcae516b2472c0004033806600ba022c5c90cea04ec0bc4017805a15b400b8384804b00940229071056a41ea022c2bf057244a2012cfd305aa0102004c0250011002e005804480cf002c03340fd801603f2082c00b020900f6005803c81e3002c078417d80160eba027c025009d0216005808480230094008406f801601ba02ac00b004a015200bc025002d021e005808682f7002c6d140c1801603020bcc00b123905d600583c882e3002c3dd416f801616a20b6c00b051505ae005848e8277009409d4165801646f2032c00b00c905860128f6880070094001415d804a0ab20adc0250b290566005836682af00942304155804a094a0a8c00b0d49053e012839c829b0094183414b801622d20a4c00b0a7505160058b408287002ca9c405d804a01720a0c00b18fd04fe005888a826f002c3b1413580162192096c0251a3d04ae0128924824f00942e94123804a2122090c00b1bd1045e012883e822b009441e4109804a20ea083c00b12e5040e012862c81ff002c13a40ed8016104a075c00b1359039600589a681c3002c4c140df8016265206ac00b1309034e0058986819b002c4c440cb801625ea05ec00b131902e600589a08163002c4d240ad8016262a040c00b132501fe00589aa80f3002c4d7407780162662039c00b12e10186005897c8087002c4cf403f8016265a00fc9c5277e283a004c517276e18b41a540059e1e00b4004801f1dfe01e47678f19007e3c740028441086601fc05e8f14800b3bfc00f8009007e3c7403c8ecf247e3a9405680070a0e34b43c186f500c2001403c8ecf006e3a6ca1680b0807f3c6403c8ecf015a001c2838ea50c0a10fc337877f0fc60b2477a8a8700fe3a6c15e8a728013001403c8ecf015a001c2838ea5053a00fc16782d100fe3c742228e9b0f3a00241f5403f80c201e476781fb003e3bd401f80431e2a47b403b404380f23b3c21c843b1e3a0b6c03f403f80f23b3c14e8eff1d4a00dc01f8f1d05b601fc06980430f061c1c74d8108808702b400385071a5a3a9201fcea5015a001c283860528420d143fd401f9dfe01e476780ad000e141c752885d00fe01cc5438ef5003e0a7416d8f1d0c0a508478c81710ff5007e03c8ecf10ba01fc5438ef500e6010c03085731dfe4d4408b8f1501be007c78e851b0bb600fc5fa8c070621007e152801e80e701cc05c8f1c80e701e4767885d010101860028ea500c201fc0b78f1880c301e446c8ece803f02b400386051d4a00dc283843910da0e0c039844b14da3b82002c0791d9e08ec78980051e2a007c46c807e803f3a940568007111210ec06a877909c63c62002c0791d9e01847738f1304763bfc05680070a0e00143bc91f5287611e446c807f003e3c6474d81f71dea0b44982401f80fe3c7408389791de900167528037015a001c28383bb077e007ca67800500ef3c64220807e80c302b400380791d9e08c4770852504423a9401b8507048a1d043f4800100c23c4400f83bb00ee1de437191f30af252ca030ceff015a01e476780070a3208ec4a58563004a032c78e90fd00c1032e20c86df027501e60f780790156248203cc0ad000e01e439787811e5a377c00f94cf1e323a94337818f08823c7403f82e91e2902b6787854d015a3b3c04a8f1d1d4a3c5c3188eff05761ff439787810cde3c6205cc43f1e3102c61248ee6815b093c076809f801609e2040d23f00fd01e62848d010ac23a9203ac31f00190126005898e804f01ec013403b81e604dc05c4033801600cc03c820704ee39bc01d8045805a000401285710ae615ac5f5804f15c2263c0d88744807700b49298e6f00761d3c09f81a50f7500ee01683ce8067098c13082690496002c968802d004a15c42b58033007614e450d805b1c9e225201dc40b0f7500ce75789b10ae6000411d829d00662cac59e898f238246ec0e6857905e24acc972403385ea30dc4e380cb01021f5a017c02d00160004017824b0ae215cc01982690f0a104c01d8049013e3ee465a828f11c60a3403a804504ce039416981b312520664946882700cd027e003801f023629d402c4067a0da0a2a024c00b005a00bc2b985710ad600cc134824b0f0a104c01d8001004a338c0bf81d7030e475caa8827f04ce1bac058857704be53fc2138a75006a454c006858d1b8210fc586403b9656))) (q (q (ReplayFast.packedGroup 6 0x12746c54033804e00b400192d10ae215ac127824b002611dc0198035012a220c15089d0806b009c018c00325a200c2019c80d0436055c29c852d005d009e08580ab0006004c013826304c203b40b8808d07a605840c34027805a009c3488541013d009e0018267035a0424add809e804b04fc01683a9034a1b142b68013004a0a0c18c817107a203b2012c0030ae603f401940038026004400b80250d8a000c2b9817880070f442018002804b04fc00b4013806a005c0138013006a093c08084fc8027009c1278035188a526c01c8025005a01b446c9295002610c421b808508e1009e01a8027188a4b444468030804f00942148039006a00b49688027012a145c2eb846f009e15ac036402788de011c2a6872925a20a7401a802513c6009c1f8814912ba01ac67e8f20808f00e43948084807300e404c4045950a1c749448876807b00c404f403981da02ac17b4035806a15cc01c846d02a100e62b980b30ada159c0168045070a2c5418c852d02e100d62b98033805a078c04f4025804a00b4968846f00d900c61278032804f230c84f40258ae6005c14e824b29164b44127823b01da0bdc04c807108de00041778145209e3cf48cd806b07ce008607889e8803700b412782df002f008400d80cf002d006e008801b0042102c01686cd0496026401385710b1247640188e4680430044012802d004200d401c801b007a061c07992d10ad615c408a86350d92009c00591d912524c0c29c812309f20f7c02b82910d56093c6e482b709b213540a483f7015e057c5ac403d804200b401a892900360094008856b0ae2045431a86c9004e00e48ec85390246002c27c83df00ae0a44127807b022223847764039804200b400d856b0ae2045401a86350d92026201ac01b014600442b88883004f02641258784804b102c0084021802200842c48025019e0262012c02d0022008428b85890206006c127824b24c6026460382ef227601ec01240218016188411e401b8016006c28b81e10665006e016801102160fbc016801b00160dcc008810b23b24c0400ec11d013d006e008840b002f11dc0054011a8460044005802d002e0074622801b01da494c2688df9006a01ec470401d81da508c008802d0d86007401088e10632066c33c4021802e0084008401d802e004400e80218b4a145c2b38b910832002c28b86c3005a494c0ad858701fd007601586c3005a494c47f83190cf202244bc82e10c9e519c04580208037106428b800b27ea0c9ca754017a8460044016801701da061c06785710ae64e7c470801b0b8e10da00dc1b70041005e008800b01c600b407684d1099e15c42b5816900f600b46fc91d724d207c417083fd04c64072008d42300210056016808680230044076802d0036005c00a804b170a2b5405c8b8702ce2e0a00ac0ed0022007400d80170ca6002c06284cf005a185453a80150ae64b6466983d725a205f44118f051e123c042198c0c802b145c0168a79009600540d3401b8016133c268802d2459005e005801d01da133c00d80170ae634bc1ab82eb04c608a200bc00b0c2a0bf4062851714f2005c07f401b802200b401e801a803b002c07684cf09a200b400e80270ae215ac916812b007211cc01ed21f13f100e600e802d004e15c400580ed099e15ac09584d1245a15cc11d8011007a00e40548827000203ac6098167180100e60088027047615cc01680ed00161344267922d003a15c42b5812b007a025c411895f28c2014c01c804113961cbc3828020807b00b463d88f0804f03b4067801d001603b42678011005a009c6228047040a29d44948a4b02b2331c01e83111c7210dc0298aac808f002c0168b0108e6487c4fc803d170a2b5405c84ef170500f6016804a806b0a9c010807b032d009e00580ed099e00b42b3856d005604ac0448b01006a009c29f816b170900d656a8a77180a01e460a86b90bc5007600580ed099e004429e801d06e6024401580890002009e013806101ca194403f40278b1e1fc437e80a714de2ffc5c181c1008d0086606800101d6304caa08c00803b0044005802d01da1344267922d003a15ac288802d11060534094401d8a7a002c0168143104e05bc4e582d700a6405c4ba843f0069006e580951f049a041c6f68579014239544278a04802300b47c18011005a031a008c00b018a03b4267802d00a637dc1d992530526004400a807a8023145c4678d2f03fa168440c8bf10269002e005854d003a002c288801b005a127486c801102ea026200ec00b003600b400e865727e500762a6800b8016007400d802d0c72008406791690079008600e80988017508c00d802d00163e0a00ed2d1005a01b400e801b005a002c134824b1f0603a401085730099008631c8beb00b2487c4fc8062803b093c064401b805a4b440c08021005a006c28b800b0d920ccc2ec826911e60072010c02d0016006c28b81b52be24b4404a85410042009c5f584030479009e25880268043006c06780ec8037027c2b985db012a02640108517036a006c0bf4021805a3a2c363823c8037002c016921f0a2e006c2b5814d17ea4c040d181b30bb600b401080951d1605c2010c6c709a5006e005802d0666311406b873e8017508c005801b052e13c4a6a802d0042543c31c4021801600b400ec31500c5006e00e801b0016085c01692d100da) (ReplayFast.packedGroup 6 0x6400a80012a0a1dc43f687730f421bf43b7870d0ed60ca419181c90d7a0e24005889b16964efc58d840b005e2cf42bc92f10c02483400b81f5010601a401d85e5046e047c09e401d801a006400a83291486003400c801506520074a5b8b3e803b003400c80150652002c5a5401b850e082c0d5834c8033000c067800100e6277c00a80192a82007200cc0150b5a27bc1ba801e80271dcc37e876f0e1a073401980d1001f04e407a80fb018602fc0118036800f33943b987690e360dd42528641083e05dc21e8484800b012400c85ad0a9a006c0028001023600340038015001e01cc09b80430392083c2da8064801f006400d80050a9a000408d800d000e005435a85ad065207344f78013001e037467286450039004e69f801c800f000400981210b5a09a492980072b520c3c01080cd01aa179c2bd8dbe8043000435a806b13de27544ec838f2a8e15ec2f387eb04aa20143304005801a4b4400c85ad00120c3c9298005002a003c12d837501b9007620589e080134b44016800880374b4400c85ad0a9a00ac00d800d0062007400282c105860aac76e8ec5150e3bea00ec5db1e8d006e00e802b003216b4000811b001a008400a802700e627bc0e685b70035009e03588790085008600680010026048400e802b003216b4134802700d603540108042804f003400085ad13de2754010c5b714b5007600c830f24a637ba00cc54d001a00c49688845003a0064006803100260484000826902960084035807712b6035200ec019001a00c404f80292046009c00e4029802a21849868b9f061e37bc40a80dd06ea0d6c311815313b5006e00d80d8803300640068031005209a400e8001004201ac03b847b01a900a6968854d00260484422401d8a9a4b444224019801a1534018800f25a2009c422400f813e061c00a807500560c3c086810f102a006423b847303ae338c2fd905f02660e1c0078539022e017200cc54d002a4b44a8f8029026e205400c826d01e60c3c5f585bd013200742059023015e283a01ac0f900650076116806f101a03ba00bc5790f2d005600a800b1675005632e8017002a17fc2a692d10079005605e89dd038e00340008035002a0f1c2058b2b020a2cb41e18d32802b2cbc59a803502c6000400a8b3b0d5e007458c80bd13ba071c4498897093e08cc3e487cd0fca1bec33d8b2b020a02bc6458d8f004603ec07a80378136349a01ac0bd13ba007458c8015167629047dc8147165e03e414287170e321c3437d8b2b0067071c33595b4803b007401a80331669005600a800c806b00d49df8a40806b2ccc59789dd0b5a2cec3208499001a0414968850d166211ac79e40338986000a014c029000d00c629f8000805f277c59e80b7009100ae001802b019e2bd2015c39901a6000c2d6800115ee00ac205802f140255049df8354805f000c0178b0100560f1c205803115ee034c019835d006a07949df8bf6806b000c9df8bf28067000c069800115ee102c2d3402b95ee0004069802b0b4e000c1cc85ad0c1100c600185ad160500be00185ad1606000435e80d3005e55143b78771100a1fb457b853f2a021a2457d85ff262a181a017caf701a60ca400185ad00f900ae20580028053046c0004027801a0414744835300ed00960608b4a80470274061401d813e32d404c40138026004611d809e80133c040048f0d1e1210fc008829d003a3b34025821e803b3c240048f0d00163a8c33787830dea00dc49a801c8023005c005c5ad000500260058f0900120094011851700061104219804100c63c1407b846b2871002e7518009004a3b34001802b1e1200140b982430ae628da004c0230a2e002c0ad801700223c2400484330b463c12012c02305b601042208f0880473c2405580db1e16141c7518d2d0f061bd401b801d800a1134772401b8d12008a008c5c90b9e174400d861500220d2a00dc5d1001500460818010801300240084013819e000e00e8511204200a400e8511005a00941b98003012a004c441905f036a14f401380310146006c50b8d8b035606cc0768171091a1e1402a8577104a04ec1478045058d0076014802f04760094080802d00260074018c477005100be0188029004a00b4017810102ca2ac2017c027146e00bc0e281c1016100be01280270caa2b540178bb717722ef45df85b500a100be01480250202009c32a802f179229945e98bd50b6a4742017cad5023653d2014c013005204cc0a8824b0ad615c40178095003612740ab402f82a2093c9688013005204cc09881b3000600bc10e85390a6605c2014c013005255d423385f302460542014d2d1005a00a4036802d0ad615c402d402980520ee49688033000500a60168029093a18e200dc02511d2006a014c0130bde4b44001802d012a172c31d86c9005200ce064824f005d00a675780d700ad009e0018013005a009c125824f0ad64b443328033006a00bc0a780290c72554c29c81268053009c12792d1000600d4017856b006600a4093853300be47540b84029804e093c9688003006a00bc01995630ae215ac1258025005a006c49493cd0052469c0c28dba8053009c1258003049e4b443328035005e00b4173810d005200cc0098155279203b2014c02927923aba01ac013004e092c0018571049e4b443328033005a025417380250036220c22e8113029e)) (q (ReplayFast.packedGroup 3 0x6c0048a5318d635042058b548013001400a8019001a002c3048fb9061a0264116801b06ea28f418b817b001100360038019002a0724008800b00024bec006801d10d6219c5218013148d007600c800b002a000c003800103924bec20587730dfa1dbc38680150002019c01a80179a522cf2006c00103924bec3b986fd0ede1c345298b4b006a2d7a003c00b008600140018019002a072400080070102003497d87730ed24efc05683c701be56dc671803e801b002c0018007277e0502003c0990032005400580430196072400880e101020d240038147002d00160068004802f00fc65a80ac801b007400181d7001a) (q (ReplayFast.packedGroup 2 0x58c005800525f6102c0b680170002072497d87730dfa1dbc38695410066034445288a1001d001600a800b06ba000c0048005277e2c6a002c01500160d740018009000e001400c840b078e4efc59081e51639002e0048003000a002c20583c7004900260028003002a002c0008099001a18247dc830d045a) (ReplayFast.packedGroup 0 0x3019e00640008011002a072400180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31002 : (runProg 6 (evenMask 217) (s31002,get4 s31002 0) p31002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h84 h88 h94 h100 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7114 u110 110),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z4971 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5535 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3073,Z6460,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4192 u20 20) u84 84),(R Z7248 u98 98),(R u1 Z200 1)⟩,⟨Z1257,(R Z5131 u106 106),Z1257,Z1257⟩,⟨Z2303,(R Z5779 u100 100),Z2303,Z2303⟩,⟨(R u63 Z3235 63),(R (R Z6674 u44 44) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z480,Z4456,(R (R Z7578 u94 94) u98 98),Z480⟩,⟨Z1376,(R (R Z5233 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u113 Z2540 113),(R Z6040 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z6819 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4761 u106 106),(R (R Z7729 u94 94) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1522,Z5328,Z1522,Z1522⟩,⟨(R u127 Z2846 127),(R Z6194 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R Z6959 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7139,(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5019 u76 76) u100 100),Z1023,Z1023⟩,⟨Z2107,Z5580,Z2107,Z2107⟩,⟨Z3109,(R (R Z6514 u44 44) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4221 u20 20) u84 84),(R Z7284 u44 44),(R u15 Z309 15)⟩,⟨Z1290,(R Z5155 u100 100),Z1290,Z1290⟩,⟨Z2361,(R Z5852 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z6718 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4508,(R (R Z7633 u94 94) u98 98),(R u15 Z518 15)⟩,⟨Z1410,(R (R Z5252 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2596 49),(R (R Z6071 u70 70) u101 101),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R (R Z6843 u44 44) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4785,(R (R Z7763 u98 98) u110 110),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5360 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2943 113),Z6248,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,(R (R (R Z6988 u70 70) u94 94) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R Z7177 u94 94),(R u65 Z64 65)⟩,⟨Z1084,(R (R Z5062 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2154,(R Z5671 u100 100),Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R Z6556 u98 98) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4246 u20 20) u84 84),(R Z7412 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5193 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5959,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6743 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4640 u120 120),Z7657,(R Z590 u44 44)⟩,⟨Z1470,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1470,Z1470⟩,⟨(R Z2670 u20 20),Z6106,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3528,(R Z6877 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z760 15),Z4897,(R Z7834 u44 44),(R u15 Z760 15)⟩,⟨Z1765,(R Z5390 u106 106),Z1765,Z1765⟩,⟨Z2988,Z6298,Z2988,Z2988⟩,⟨Z3745,(R (R Z7028 u44 44) u70 70),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4112 u76 76) u120 120),(R Z7222 u44 44),Z139⟩,⟨(R u88 Z1161 88),(R Z5081 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2236,(R Z5736 u106 106),Z2236,Z2236⟩,⟨Z3184,(R Z6607 u101 101),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u106 106),(R (R Z7448 u44 44) u98 98),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),(R (R (R Z5212 u20 20) u84 84) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2520 49),Z6006,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,(R Z6768 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z669,Z4704,(R (R Z7694 u94 94) u98 98),Z669⟩,⟨Z1506,(R (R Z5299 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6147,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3591,(R (R Z6912 u44 44) u70 70),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,Z5504,Z1821,Z1821⟩,⟨(R Z3017 u106 106),(R Z6410 u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3800,Z7070,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7119 u94 94),(R u1 Z12 1)⟩,⟨Z934,(R Z4977 u76 76),Z934,Z934⟩,⟨(R Z2029 u101 101),Z5541,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3093,(R Z6474 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4200 u20 20) u84 84),(R (R Z7253 u98 98) u110 110),(R u65 Z232 65)⟩,⟨Z1264,Z5137,Z1264,Z1264⟩,⟨Z2340,(R Z5819 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3241 63),(R Z6680 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z484,(R Z4474 u100 100),(R (R Z7593 u98 98) u110 110),Z484⟩,⟨Z1390,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1390,Z1390⟩,⟨(R u49 Z2545 49),(R Z6052 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R Z6825 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z4771 u20 20) u84 84),(R (R Z7736 u44 44) u98 98),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5333 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),(R Z6204 u101 101),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,(R (R Z6972 u70 70) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3984 u20 20) u84 84),(R (R Z7147 u44 44) u101 101),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5037 u76 76) u106 106),Z1046,Z1046⟩,⟨(R Z2130 u106 106),Z5606,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3113,(R Z6534 u98 98),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4226 u20 20) u84 84) u106 106),Z7295,(R u79 Z334 79)⟩,⟨Z1294,Z5171,Z1294,Z1294⟩,⟨(R Z2370 u38 38),Z5871,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3263 127),(R Z6722 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4564 u100 100) u106 106),(R (R Z7639 u94 94) u110 110),(R u15 Z531 15)⟩,⟨Z1421,(R (R Z5257 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u113 Z2621 113),(R (R Z6082 u44 44) u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z6848 u101 101),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4816 u100 100),(R Z7783 u110 110),(R u79 Z746 79)⟩,⟨(R Z1655 u94 94),Z5365,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2953 113),(R Z6256 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,(R (R (R Z6996 u44 44) u70 70) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4064 u76 76),(R Z7191 u94 94),(R u1 Z89 1)⟩,⟨(R u88 Z1103 88),(R (R Z5067 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2159 u44 44),Z5701,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6567 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4266,(R Z7426 u101 101),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1316,(R (R Z5197 u20 20) u84 84),Z1316,Z1316⟩,⟨(R Z2477 u44 44),Z5970,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3297 127),Z6749,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4656 u106 106),(R Z7674 u110 110),(R u15 Z622 15)⟩,⟨Z1492,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1492,Z1492⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6122,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3553,(R Z6889 u70 70),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z764 15),(R Z4907 u76 76),Z7841,(R u15 Z764 15)⟩,⟨Z1787,(R Z5399 u106 106),Z1787,Z1787⟩,⟨Z2992,(R Z6310 u98 98),Z2992,Z2992⟩,⟨Z3759,Z7041,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4122 u20 20) u84 84),(R Z7227 u94 94),Z152⟩,⟨(R u88 Z1210 88),Z5087,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2241,(R Z5750 u120 120),Z2241,Z2241⟩,⟨(R Z3198 u54 54),(R (R Z6616 u101 101) u110 110),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4360 u120 120),Z7460,(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5218 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R Z6783 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z685,(R Z4724 u120 120),(R Z7702 u94 94),Z685⟩,⟨Z1510,(R (R Z5303 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u118 Z2788 118),(R Z6155 u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3613,(R Z6917 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5518 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z3037 63),(R Z6418 u101 101),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3827,Z7081,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7125 u94 94),(R u65 Z20 65)⟩,⟨Z960,(R Z4989 u76 76),Z960,Z960⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5550 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z3097 u44 44),Z6490,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z268,(R (R Z4208 u20 20) u84 84),Z7262,Z268⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z5839 u106 106),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u127 Z3250 127),(R Z6691 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4488 u106 106),(R (R Z7608 u101 101) u110 110),(R Z506 u76 76)⟩,⟨Z1395,(R (R Z5243 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6059 u70 70) u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3437,(R Z6830 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4776 u20 20) u84 84),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5340,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6219 u110 110),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3663,(R (R Z6977 u44 44) u70 70),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4012 u100 100),Z7162,(R u1 Z39 1)⟩,⟨Z1070,(R (R Z5041 u76 76) u106 106),Z1070,Z1070⟩,⟨Z2135,Z5655,Z2135,Z2135⟩,⟨Z3117,(R (R Z6539 u98 98) u101 101),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4234 u20 20) u84 84),(R Z7324 u101 101),(R u79 Z343 79)⟩,⟨Z1298,(R Z5176 u106 106),Z1298,Z1298⟩,⟨Z2401,(R Z5914 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z6730 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4578 u100 100) u120 120),(R Z7646 u98 98),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5262 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2632 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z6855,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),Z4825,(R Z7791 u110 110),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5371,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2961,Z6270,Z2961,Z2961⟩,⟨Z3719,(R Z7006 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4082 u76 76) u100 100),(R Z7197 u44 44),(R u1 Z104 1)⟩,⟨Z1129,(R (R Z5071 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R (R Z5710 u100 100) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z6578,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4288 u106 106),Z7433,(R u1 Z411 1)⟩,⟨Z1323,(R (R Z5202 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u104 Z2498 104),(R Z5988 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3318,(R Z6754 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R Z4668 u106 106),(R Z7681 u44 44),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z5289 u20 20) u84 84) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2700,(R Z6130 u98 98),Z2700,Z2700⟩,⟨Z3561,(R Z6898 u70 70),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z768 15),(R Z4920 u76 76),(R Z7850 u110 110),(R u15 Z768 15)⟩,⟨Z1808,(R Z5412 u120 120),Z1808,Z1808⟩,⟨Z3004,(R Z6318 u101 101),Z3004,Z3004⟩,⟨Z3763,(R Z7048 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4150 u100 100),(R Z7234 u110 110),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z5105 u100 100),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5763 u100 100),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3202 u54 54),(R Z6654 u44 44),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z455,Z4408,Z7478,Z455⟩,⟨Z1355,(R (R Z5222 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u113 Z2531 113),(R Z6030 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6790,Z3375,Z3375⟩⟩,⟨⟨Z690,(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7718 u44 44) u94 94),Z690⟩,⟨Z1514,(R (R (R Z5307 u20 20) u84 84) u120 120),Z1514,Z1514⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6168,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3617,(R Z6934 u70 70),Z3617,Z3617⟩⟩,⟨⟨(R Z885 u20 20),(R Z4938 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5522 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3051 127),(R Z6432 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3831,Z7104,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R (R Z7132 u44 44) u98 98),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R (R Z5009 u76 76) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2095,(R Z5567 u106 106),Z2095,Z2095⟩,⟨Z3105,(R Z6500 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z300,(R (R Z4212 u20 20) u84 84),(R Z7279 u110 110),Z300⟩,⟨Z1286,(R Z5149 u100 100),Z1286,Z1286⟩,⟨Z2354,(R Z5845 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z6707,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4496,(R Z7626 u44 44),(R Z510 u106 106)⟩,⟨Z1401,(R (R Z5247 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6064 u70 70) u98 98),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3455,(R (R Z6835 u94 94) u110 110),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4780 u20 20) u84 84),(R Z7758 u98 98),(R u15 Z735 15)⟩,⟨Z1606,(R Z5353 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2920 49),Z6234,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3670,(R (R (R Z6982 u70 70) u94 94) u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R Z7167 u110 110),(R u1 Z43 1)⟩,⟨Z1075,(R (R Z5058 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨Z3121,(R Z6548 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z354,(R (R (R Z4241 u20 20) u84 84) u120 120),(R (R Z7343 u94 94) u98 98),Z354⟩,⟨Z1302,Z5188,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5954 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6737 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R Z4624 u106 106),(R Z7651 u98 98),Z579⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5266 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2636 113),(R Z6092 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z6871,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),(R (R Z7809 u44 44) u101 101),(R u79 Z754 79)⟩,⟨(R Z1734 u38 38),(R Z5378 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2981,(R Z6278 u110 110),Z2981,Z2981⟩,⟨Z3735,(R (R Z7023 u70 70) u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),Z7215,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5076,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,Z5731,Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z6590,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4298,(R (R Z7440 u94 94) u110 110),(R u1 Z423 1)⟩,⟨Z1330,(R (R Z5207 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u49 Z2511 49),Z5994,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R Z6759 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),(R Z4684 u120 120),(R (R (R Z7689 u94 94) u98 98) u101 101),(R u79 Z657 79)⟩,⟨Z1502,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1502,Z1502⟩,⟨(R u49 Z2718 49),Z6135,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,(R Z6905 u70 70),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5418,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3013,Z6338,Z3013,Z3013⟩,⟨Z3773,Z7056,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4164 u106 106),(R (R Z7243 u44 44) u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),Z5114,(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2295,(R (R (R Z5771 u100 100) u106 106) u120 120),Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6660 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z472,(R Z4432 u100 100),(R Z7485 u110 110),Z472⟩,⟨Z1369,(R (R Z5227 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u113 Z2535 113),(R Z6035 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R Z6814 u110 110),Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z4749 u76 76),(R (R (R Z7723 u44 44) u94 94) u110 110),Z695⟩,⟨Z1518,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1518,Z1518⟩,⟨(R u63 Z2814 63),Z6182,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R (R Z6941 u44 44) u70 70),Z3632,Z3632⟩⟩,⟨⟨Z889,(R Z4966 u76 76),Z889,Z889⟩,⟨Z1977,Z5528,Z1977,Z1977⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3847,Z7109,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,Z7115,(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R (R Z4972 u76 76) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2009 104),Z5538,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3082,(R Z6462 u101 101),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4194 u20 20) u84 84),(R (R Z7249 u98 98) u101 101),(R u1 Z201 1)⟩,⟨Z1259,Z5134,Z1259,Z1259⟩,⟨Z2304,(R Z5784 u100 100),Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R (R Z6675 u44 44) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z481,(R Z4460 u120 120),(R (R Z7583 u44 44) u94 94),Z481⟩,⟨Z1382,(R (R Z5234 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2541,(R Z6042 u70 70),Z2541,Z2541⟩,⟨Z3417,Z6820,Z3417,Z3417⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4768 u20 20) u84 84),(R Z7731 u94 94),(R (R Z720 u94 94) u110 110)⟩,⟨Z1525,Z5329,Z1525,Z1525⟩,⟨(R u127 Z2847 127),(R Z6195 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R (R Z6960 u70 70) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u76 76),(R Z7141 u110 110),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5029 u76 76) u106 106),Z1025,Z1025⟩,⟨Z2108,Z5583,Z2108,Z2108⟩,⟨Z3110,(R (R Z6518 u94 94) u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4222 u20 20) u84 84),(R Z7286 u44 44),(R u15 Z315 15)⟩,⟨Z1291,(R Z5156 u100 100),Z1291,Z1291⟩,⟨Z2364,Z5859,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z6719 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4514 u100 100),(R (R Z7635 u94 94) u101 101),(R u15 Z519 15)⟩,⟨Z1413,(R (R Z5254 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u49 Z2597 49),(R Z6078 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z6844 u98 98) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4792 u106 106),(R (R Z7765 u98 98) u110 110),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),Z5361,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2946 113),(R Z6250 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,(R (R Z6989 u70 70) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u76 76),(R Z7183 u44 44),(R u65 Z69 65)⟩,⟨Z1093,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1093,Z1093⟩,⟨Z2155,Z5686,Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z6558 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4248 u20 20) u84 84),Z7422,(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5194 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2454,Z5960,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z6744 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4644,Z7659,(R Z591 u44 44)⟩,⟨Z1471,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1471,Z1471⟩,⟨(R Z2671 u20 20),Z6108,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3534,(R Z6878 u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z761 15),Z4900,(R Z7836 u44 44),(R u15 Z761 15)⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨Z2989,Z6301,Z2989,Z2989⟩,⟨Z3746,(R (R Z7031 u70 70) u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z141,(R Z4116 u76 76),(R Z7223 u110 110),Z141⟩,⟨(R u88 Z1162 88),Z5084,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2237,(R Z5737 u106 106),Z2237,Z2237⟩,⟨Z3189,(R Z6608 u101 101),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z440 65),Z4348,(R (R Z7449 u98 98) u110 110),(R u65 Z440 65)⟩,⟨Z1338,(R (R Z5214 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6780,Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4712 u120 120),(R (R Z7696 u94 94) u98 98),Z671⟩,⟨Z1507,(R (R (R Z5300 u20 20) u84 84) u120 120),Z1507,Z1507⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6148,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3595,(R (R Z6913 u70 70) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,Z5509,Z1822,Z1822⟩,⟨Z3018,(R Z6412 u98 98),Z3018,Z3018⟩,⟨Z3808,(R Z7071 u94 94),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R (R Z7120 u94 94) u101 101),(R u1 Z15 1)⟩,⟨Z935,(R Z4978 u76 76),Z935,Z935⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5543 u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z3094 u44 44),(R Z6476 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4202 u20 20) u84 84),(R Z7254 u98 98),(R u65 Z237 65)⟩,⟨Z1265,(R Z5138 u100 100),Z1265,Z1265⟩,⟨(R (R Z2342 u101 101) u110 110),Z5824,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u63 Z3247 63),(R Z6686 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z485,(R Z4476 u100 100),(R Z7596 u98 98),Z485⟩,⟨Z1392,(R (R Z5239 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u49 Z2549 49),(R Z6054 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,Z6826,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4772 u20 20) u84 84),(R (R Z7737 u98 98) u110 110),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5334,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2855 u120 120),Z6212,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3649,(R Z6973 u70 70),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3992,(R Z7151 u101 101),Z35⟩,⟨Z1048,(R (R Z5038 u76 76) u106 106),Z1048,Z1048⟩,⟨(R Z2131 u106 106),(R Z5611 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3114,(R Z6535 u98 98),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7296 u94 94),(R u79 Z335 79)⟩,⟨Z1295,(R Z5173 u106 106),Z1295,Z1295⟩,⟨(R Z2372 u38 38),(R Z5872 u120 120),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3264,(R (R Z6726 u44 44) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4568 u100 100),(R Z7640 u94 94),(R u79 Z550 79)⟩,⟨Z1424,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2622 113),(R (R Z6083 u44 44) u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z6850,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4818,Z7784,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2955 113),Z6258,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3710,(R (R (R Z6997 u70 70) u98 98) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4072 u76 76),(R Z7192 u98 98),(R u1 Z91 1)⟩,⟨(R u118 (R u88 Z1106 88) 118),(R (R Z5068 u20 20) u84 84),(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6568 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4274 u100 100),(R Z7429 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1317,Z1317⟩,⟨(R Z2478 u40 40),Z5978,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),Z6751,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4657 u106 106),Z7677,(R u15 Z633 15)⟩,⟨Z1493,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1493,Z1493⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6125 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3557,(R (R Z6890 u70 70) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z765 15),(R Z4909 u76 76),(R (R Z7843 u44 44) u110 110),(R u15 Z765 15)⟩,⟨Z1788,(R (R Z5400 u106 106) u120 120),Z1788,Z1788⟩,⟨Z2995,(R Z6311 u98 98),Z2995,Z2995⟩,⟨Z3760,(R Z7042 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4123 u20 20) u84 84),(R Z7228 u98 98),Z159⟩,⟨(R u88 Z1211 88),Z5094,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2274,(R Z5751 u120 120),Z2274,Z2274⟩,⟨(R Z3199 u54 54),(R Z6619 u101 101),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R (R Z7464 u101 101) u110 110),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z6026,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6784,Z3357,Z3357⟩⟩,⟨⟨Z686,(R Z4728 u120 120),(R Z7704 u94 94),Z686⟩,⟨Z1511,(R (R (R Z5304 u20 20) u84 84) u120 120),Z1511,Z1511⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6156 u110 110),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3614,(R Z6919 u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5519,Z1885,Z1885⟩,⟨(R u127 Z3045 127),(R Z6420 u101 101),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3828,(R Z7096 u94 94),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7127 u94 94),(R u65 Z21 65)⟩,⟨Z961,(R Z4991 u76 76),Z961,Z961⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z5559 u106 106),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3099,(R (R Z6494 u94 94) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4209 u20 20) u84 84),Z7264,(R Z269 u38 38)⟩,⟨Z1282,(R Z5145 u120 120),Z1282,Z1282⟩,⟨Z2349,(R Z5842 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R Z6697 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4490,(R Z7619 u110 110),(R (R Z507 u76 76) u106 106)⟩,⟨Z1397,(R (R (R Z5244 u20 20) u84 84) u120 120),Z1397,Z1397⟩,⟨(R u113 Z2569 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R (R Z6831 u94 94) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z7754 u44 44) u98 98),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5345 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6222,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,(R (R Z6978 u70 70) u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R (R Z7163 u44 44) u110 110),(R u1 Z40 1)⟩,⟨Z1071,(R Z5047 u76 76),Z1071,Z1071⟩,⟨Z2141,(R Z5656 u106 106),Z2141,Z2141⟩,⟨Z3118,(R (R Z6540 u98 98) u101 101),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4236 u20 20) u84 84),(R Z7328 u110 110),(R u79 Z346 79)⟩,⟨Z1299,(R Z5177 u106 106),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5915 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6731,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4580 u100 100) u120 120),(R (R Z7647 u44 44) u98 98),(R u79 Z557 79)⟩,⟨(R Z1442 u84 84),(R (R Z5263 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2633 113),(R (R Z6088 u70 70) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R (R Z6859 u101 101) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4857,(R Z7793 u110 110),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5372,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2965,Z6272,Z2965,Z2965⟩,⟨Z3722,(R Z7008 u70 70),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4084 u76 76) u100 100),(R Z7198 u110 110),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5072 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2217,(R Z5713 u100 100),Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4290,(R (R Z7434 u94 94) u98 98),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z5204 u20 20) u84 84),Z1324,Z1324⟩,⟨(R Z2503 u110 110),(R Z5990 u98 98),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),(R Z4672 u106 106),(R Z7682 u110 110),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),(R (R Z5290 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2712 49),(R Z6131 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3566,(R Z6900 u70 70),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5413,Z1809,Z1809⟩,⟨Z3006,(R Z6320 u101 101),Z3006,Z3006⟩,⟨Z3764,(R Z7049 u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4152 u100 100),Z7235,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5108 u106 106),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5764 u100 100),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R Z3203 u54 54),(R Z6656 u44 44),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z459,Z4422,(R (R Z7479 u44 44) u110 110),Z459⟩,⟨Z1356,(R (R Z5223 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u113 Z2532 113),(R Z6031 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6792,Z3378,Z3378⟩⟩,⟨⟨Z691,(R Z4737 u76 76),(R (R Z7719 u94 94) u110 110),Z691⟩,⟨Z1515,(R (R Z5308 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6170,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3618,(R (R Z6936 u70 70) u98 98),Z3618,Z3618⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4942 u76 76) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1894 u38 38),Z5524,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6434 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3832,Z7106,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R (R Z7133 u98 98) u110 110),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5010 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2096,(R Z5568 u106 106),Z2096,Z2096⟩,⟨Z3106,(R (R Z6503 u94 94) u101 101),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4213 u20 20) u84 84) u100 100),Z7280,(R u15 Z302 15)⟩,⟨Z1287,(R (R Z5150 u100 100) u106 106),Z1287,Z1287⟩,⟨Z2355,(R Z5846 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z6713 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4498,(R Z7627 u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1404,Z1404⟩,⟨(R u113 Z2576 113),(R Z6067 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R Z6836 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4781 u20 20) u84 84) u120 120),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u15 Z737 15)⟩,⟨Z1619,Z5355,Z1619,Z1619⟩,⟨(R u49 Z2921 49),Z6242,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3680,(R (R (R Z6984 u70 70) u94 94) u101 101),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R Z7169 u110 110),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5059 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2145,Z5662,Z2145,Z2145⟩,⟨Z3122,(R (R Z6551 u44 44) u98 98),Z3122,Z3122⟩⟩,⟨⟨Z364,(R (R (R Z4242 u20 20) u84 84) u120 120),(R Z7344 u94 94),Z364⟩,⟨Z1303,Z5189,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5955 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6738 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4628,Z7654,(R Z587 u44 44)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5267 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2645,(R Z6098 u70 70),Z2645,Z2645⟩,⟨Z3517,Z6873,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z4885 u106 106),(R (R Z7814 u101 101) u110 110),(R u79 Z757 79)⟩,⟨(R Z1735 u38 38),(R (R Z5379 u100 100) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2984,Z6282,Z2984,Z2984⟩,⟨Z3739,(R Z7024 u70 70),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R Z7216 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),Z5077,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2224,(R Z5732 u106 106),Z2224,Z2224⟩,⟨Z3175,Z6598,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),Z4300,(R Z7441 u94 94),(R u1 Z424 1)⟩,⟨Z1334,(R (R Z5208 u20 20) u84 84),Z1334,Z1334⟩,⟨(R u49 Z2514 49),Z5996,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6760 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4688,(R (R Z7691 u94 94) u98 98),(R u79 Z658 79)⟩,⟨Z1503,(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2719 49),Z6136,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R (R Z6906 u70 70) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R Z5471 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z3014 u106 106),Z6348,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3793,(R Z7057 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4176,(R (R Z7244 u94 94) u110 110),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨Z2300,(R (R Z5772 u100 100) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z6670,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z474,Z4440,(R Z7567 u94 94),Z474⟩,⟨Z1370,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1370,Z1370⟩,⟨(R u113 Z2536 113),(R Z6036 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6815,Z3395,Z3395⟩⟩,⟨⟨Z696,(R (R Z4751 u20 20) u84 84),(R (R Z7724 u44 44) u94 94),Z696⟩,⟨Z1519,(R (R Z5312 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u63 Z2815 63),Z6186,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R (R Z6942 u70 70) u110 110),Z3633,Z3633⟩⟩,⟨⟨Z907,(R Z4967 u76 76),Z907,Z907⟩,⟨Z1989,Z5531,Z1989,Z1989⟩,⟨(R u127 Z3063 127),(R Z6450 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3848,(R Z7110 u101 101),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,Z7117,(R u1 Z8 1)⟩,⟨Z915,(R Z4973 u76 76),Z915,Z915⟩,⟨(R u104 Z2010 104),(R Z5539 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3086,Z6470,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4196 u20 20) u84 84),(R Z7251 u98 98),(R u1 Z207 1)⟩,⟨Z1260,(R Z5135 u120 120),Z1260,Z1260⟩,⟨Z2318,(R (R Z5786 u100 100) u120 120),Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R Z6676 u44 44) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z482,Z4464,(R (R Z7584 u94 94) u110 110),Z482⟩,⟨Z1388,(R (R Z5235 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R Z6043 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z6823,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z4769 u20 20) u84 84),(R (R Z7733 u98 98) u101 101),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1526,(R Z5330 u100 100),Z1526,Z1526⟩,⟨(R u127 Z2849 127),(R Z6196 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z6970 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3980,Z7142,(R u65 Z31 65)⟩,⟨Z1038,(R Z5031 u76 76),Z1038,Z1038⟩,⟨Z2121,(R Z5585 u120 120),Z2121,Z2121⟩,⟨Z3111,(R (R Z6519 u94 94) u110 110),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4223 u20 20) u84 84),(R Z7289 u110 110),(R u15 Z318 15)⟩,⟨Z1292,(R Z5165 u106 106),Z1292,Z1292⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z6720 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4548,(R Z7637 u94 94),(R u15 Z524 15)⟩,⟨(R Z1416 u20 20),(R (R (R Z5255 u20 20) u84 84) u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2598 49),(R Z6079 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z6845 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),Z4795,(R Z7767 u98 98),(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),Z5362,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2947 113),(R Z6254 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,(R (R Z6991 u70 70) u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R (R Z4054 u20 20) u76 76) u84 84),Z7189,(R (R Z87 u70 70) u98 98)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5065 u20 20) u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2156,(R Z5692 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3138 63),(R Z6559 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4250 u20 20) u84 84),(R Z7423 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,(R (R Z5195 u20 20) u84 84),Z1308,Z1308⟩,⟨(R (R Z2475 u40 40) u44 44),Z5966,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3294 127),Z6745,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,Z4648,(R (R Z7662 u44 44) u101 101),Z618⟩,⟨Z1490,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1490,Z1490⟩,⟨(R (R Z2694 u100 100) u120 120),Z6120,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3536,(R Z6880 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7837 u110 110),(R u15 Z762 15)⟩,⟨Z1783,(R Z5397 u106 106),Z1783,Z1783⟩,⟨Z2990,Z6302,Z2990,Z2990⟩,⟨Z3756,(R (R Z7033 u70 70) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z146,(R Z4120 u76 76),Z7224,Z146⟩,⟨(R u88 Z1165 88),(R Z5085 u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2238,Z5746,Z2238,Z2238⟩,⟨Z3190,(R (R Z6611 u44 44) u101 101),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R Z7450 u98 98),(R u65 Z441 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6012 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6781,Z3351,Z3351⟩⟩,⟨⟨Z679,Z4716,(R (R Z7700 u44 44) u94 94),Z679⟩,⟨Z1508,(R (R Z5301 u20 20) u84 84),Z1508,Z1508⟩,⟨(R u113 Z2744 113),(R Z6150 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3601,(R Z6914 u70 70),Z3601,Z3601⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1828,Z5510,Z1828,Z1828⟩,⟨(R u63 Z3024 63),Z6414,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3823,(R Z7077 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7123 u44 44) u94 94),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4980 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5544 u100 100) u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3095 u44 44),(R Z6478 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R (R Z4204 u20 20) u84 84),(R Z7256 u98 98),(R (R Z244 u70 70) u101 101)⟩,⟨Z1267,Z5140,Z1267,Z1267⟩,⟨(R (R Z2343 u101 101) u110 110),Z5828,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u127 Z3248 127),(R Z6687 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z491,Z4482,(R Z7601 u110 110),Z491⟩,⟨Z1393,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2550 49),(R Z6055 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z6828,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4773 u20 20) u84 84),(R Z7738 u98 98),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5337 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6214 u44 44),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3652,(R (R Z6974 u70 70) u101 101),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R Z7158 u44 44),(R u1 Z36 1)⟩,⟨Z1051,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1051,Z1051⟩,⟨(R Z2133 u106 106),(R Z5634 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3115,(R Z6536 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4230 u20 20) u84 84),(R Z7303 u110 110),(R u79 Z340 79)⟩,⟨Z1296,(R Z5174 u106 106),Z1296,Z1296⟩,⟨(R Z2373 u38 38),(R Z5879 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R (R Z6727 u70 70) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4572 u100 100),(R Z7642 u94 94),(R u79 Z551 79)⟩,⟨Z1427,(R (R Z5260 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u113 Z2623 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R Z6851 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4819 u106 106),Z7786,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2956 113),Z6260,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3716,(R (R Z6998 u70 70) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4076 u76 76),(R Z7194 u101 101),(R u1 Z92 1)⟩,⟨(R u118 Z1109 118),(R (R Z5069 u20 20) u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z2210 u44 44),(R Z5706 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6571 u101 101),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4276 u100 100),(R Z7430 u110 110),Z406⟩,⟨Z1318,(R (R Z5200 u20 20) u84 84),Z1318,Z1318⟩,⟨(R (R Z2479 u40 40) u44 44),Z5982,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3316 u120 120),Z6752,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4660 u106 106),(R (R Z7678 u44 44) u110 110),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z6127 u94 94),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3559,(R (R Z6891 u70 70) u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z766 15),(R Z4910 u76 76),(R (R Z7845 u44 44) u110 110),(R u15 Z766 15)⟩,⟨Z1789,(R Z5401 u106 106),Z1789,Z1789⟩,⟨Z2998,(R Z6312 u98 98),Z2998,Z2998⟩,⟨Z3761,Z7044,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4124 u20 20) u84 84),Z7229,(R Z164 u20 20)⟩,⟨(R u88 Z1216 88),Z5103,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5752,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3200,(R Z6627 u101 101),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),Z4372,(R Z7467 u101 101),(R u65 Z450 65)⟩,⟨Z1349,(R (R Z5220 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u113 Z2529 113),Z6027,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z6788 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z688,Z4732,(R (R (R Z7707 u44 44) u94 94) u101 101),Z688⟩,⟨Z1512,(R (R Z5305 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6159,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3615,(R (R Z6921 u70 70) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1887,Z5520,Z1887,Z1887⟩,⟨(R u127 Z3049 127),Z6426,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3829,Z7098,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7128 u98 98),(R u65 Z22 65)⟩,⟨Z962,(R Z5001 u76 76),Z962,Z962⟩,⟨Z2083,(R Z5563 u120 120),Z2083,Z2083⟩,⟨Z3100,(R (R Z6495 u94 94) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4210 u20 20) u84 84),(R Z7269 u101 101),(R Z270 u38 38)⟩,⟨Z1283,Z5146,Z1283,Z1283⟩,⟨Z2351,(R Z5843 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z6698 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4492,Z7622,(R (R Z508 u76 76) u106 106)⟩,⟨Z1398,(R (R Z5245 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u113 Z2571 113),(R (R Z6062 u70 70) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3452,(R Z6833 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4778 u20 20) u84 84),(R (R Z7755 u98 98) u110 110),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5350,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6231,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3666,(R Z6979 u70 70),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u106 106),(R Z7164 u44 44),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z5054 u76 76) u120 120),Z1072,Z1072⟩,⟨Z2142,Z5659,Z2142,Z2142⟩,⟨Z3119,(R Z6546 u98 98),Z3119,Z3119⟩⟩,⟨⟨Z349,(R (R Z4238 u20 20) u84 84),(R Z7332 u94 94),Z349⟩,⟨Z1300,Z5179,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5922 u101 101),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z6735,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4584 u100 100),(R (R Z7648 u98 98) u110 110),(R Z562 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5264 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2634 113),(R Z6090 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z6860 u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4861 u100 100) u106 106),Z7795,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5374 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2977,(R Z6274 u44 44),Z2977,Z2977⟩,⟨Z3724,(R (R Z7015 u70 70) u101 101),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4092 u76 76),Z7199,(R u65 Z118 65)⟩,⟨Z1142,Z5074,Z1142,Z1142⟩,⟨Z2218,(R Z5715 u100 100),Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z6584 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4294,(R (R Z7436 u94 94) u101 101),(R u1 Z415 1)⟩,⟨Z1328,(R (R (R Z5205 u20 20) u84 84) u120 120),Z1328,Z1328⟩,⟨(R u49 Z2509 49),(R Z5991 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z6756 u101 101),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R Z7684 u110 110),(R u79 Z648 79)⟩,⟨Z1499,(R (R Z5291 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2713 49),(R Z6132 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3572,(R Z6901 u70 70),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1811,Z5414,Z1811,Z1811⟩,⟨Z3009,(R Z6330 u44 44),Z3009,Z3009⟩,⟨Z3765,Z7050,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4160,Z7237,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u88 Z1232 88) u120 120),Z5111,(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5769 u100 100) u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u118 Z3208 118),(R Z6658 u110 110),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z463,Z4424,(R Z7480 u44 44),Z463⟩,⟨Z1364,(R (R Z5224 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u113 Z2533 113),(R Z6032 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z6807 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z693,(R Z4740 u76 76),(R Z7720 u94 94),Z693⟩,⟨Z1516,(R (R Z5309 u20 20) u84 84),Z1516,Z1516⟩,⟨(R (R u118 Z2801 118) u120 120),Z6174,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,⟨Z3619,(R Z6937 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4945 u76 76) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5525 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3057 127),Z6438,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3842,(R Z7107 u94 94),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R Z7134 u98 98),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5011 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2104,(R (R Z5569 u106 106) u120 120),Z2104,Z2104⟩,⟨Z3107,(R (R Z6504 u94 94) u101 101),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4214 u20 20) u84 84) u100 100),Z7282,(R u15 Z305 15)⟩,⟨Z1288,(R Z5153 u100 100),Z1288,Z1288⟩,⟨Z2358,(R Z5848 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z6714 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4500,(R Z7629 u110 110),Z512⟩,⟨Z1406,(R (R Z5250 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2594,(R Z6068 u70 70),Z2594,Z2594⟩,⟨Z3458,(R Z6838 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4782 u20 20) u84 84),(R (R Z7760 u44 44) u98 98),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),(R Z5356 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2932 49),Z6244,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3683,(R (R Z6986 u70 70) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u120 120),Z7171,(R u1 Z45 1)⟩,⟨Z1081,(R (R Z5060 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2146,(R (R Z5665 u100 100) u106 106),Z2146,Z2146⟩,⟨Z3123,(R (R Z6552 u44 44) u98 98),Z3123,Z3123⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4243 u20 20) u84 84) u120 120),(R (R Z7348 u44 44) u94 94),(R Z375 u40 40)⟩,⟨Z1304,(R Z5191 u120 120),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z6739,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4632,(R Z7655 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1447,Z1447⟩,⟨Z2647,(R Z6099 u70 70),Z2647,Z2647⟩,⟨Z3519,(R (R Z6874 u44 44) u110 110),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z4888 u106 106),(R Z7816 u101 101),Z758⟩,⟨Z1736,(R Z5380 u100 100),Z1736,Z1736⟩,⟨Z2986,Z6290,Z2986,Z2986⟩,⟨Z3741,(R Z7026 u70 70),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u76 76),(R Z7217 u98 98),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z5078 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2225,(R Z5733 u106 106),Z2225,Z2225⟩,⟨Z3177,Z6599,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4320,(R Z7443 u94 94),(R u1 Z426 1)⟩,⟨(R Z1335 u94 94),(R (R Z5209 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2515 49),(R Z5999 u101 101),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R (R (R Z7692 u44 44) u94 94) u98 98),(R u79 Z659 79)⟩,⟨Z1504,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1504,Z1504⟩,⟨(R Z2724 u54 54),(R Z6139 u101 101),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3585,(R (R Z6907 u70 70) u98 98),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5486,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z3015 u106 106),Z6402,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3794,(R Z7063 u44 44),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z194,Z4184,(R Z7245 u94 94),Z194⟩,⟨Z1236,(R Z5128 u100 100),Z1236,Z1236⟩,⟨Z2301,(R (R Z5773 u100 100) u106 106),Z2301,Z2301⟩,⟨(R u63 Z3233 63),Z6671,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z475,(R Z4444 u106 106),(R Z7573 u44 44),Z475⟩,⟨Z1371,(R (R Z5231 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u113 Z2537 113),(R Z6038 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6817,Z3397,Z3397⟩⟩,⟨⟨Z697,Z4754,(R (R Z7726 u44 44) u94 94),Z697⟩,⟨Z1520,(R Z5317 u100 100),Z1520,Z1520⟩,⟨(R u63 Z2820 63),(R Z6190 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3635,(R Z6943 u70 70),Z3635,Z3635⟩⟩,⟨⟨(R Z911 u84 84),(R Z4968 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1990,(R Z5532 u100 100),Z1990,Z1990⟩,⟨Z3068,(R Z6454 u98 98),Z3068,Z3068⟩,⟨Z3849,Z7112,Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R Z7118 u94 94) u98 98),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4976 u76 76) u120 120),Z917,Z917⟩,⟨(R u104 Z2013 104),Z5540,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3092 u44 44),Z6472,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4198 u20 20) u84 84),(R (R Z7252 u44 44) u98 98),(R u1 Z213 1)⟩,⟨Z1262,Z5136,Z1262,Z1262⟩,⟨Z2319,(R Z5788 u100 100),Z2319,Z2319⟩,⟨(R u63 Z3239 63),(R Z6678 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z483,Z4468,(R Z7587 u94 94),Z483⟩,⟨Z1389,(R (R Z5236 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z6050 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z6824 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z4770 u20 20) u84 84),(R Z7735 u98 98),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1553,Z5332,Z1553,Z1553⟩,⟨(R u127 Z2850 127),Z6200,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R (R Z6971 u70 70) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3982 u20 20) u84 84),Z7144,(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5036 u76 76) u106 106),Z1044,Z1044⟩,⟨Z2125,(R Z5601 u106 106),Z2125,Z2125⟩,⟨Z3112,(R Z6530 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4224 u20 20) u84 84),Z7291,(R u15 Z320 15)⟩,⟨Z1293,Z5166,Z1293,Z1293⟩,⟨(R Z2369 u38 38),(R Z5867 u120 120),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3261 127),(R (R Z6721 u70 70) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4560 u100 100),(R (R Z7638 u44 44) u94 94),(R u15 Z525 15)⟩,⟨(R Z1420 u20 20),(R (R Z5256 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2610 49),(R Z6080 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z6847 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),Z4815,(R Z7773 u101 101),(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),(R Z5363 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2952 113),(R Z6255 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3701,(R (R Z6992 u70 70) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7190,Z88⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2158 u44 44),Z5694,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6566 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4252 u20 20) u84 84),(R Z7424 u98 98),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1311,(R (R Z5196 u20 20) u84 84),Z1311,Z1311⟩,⟨(R (R Z2476 u40 40) u44 44),Z5968,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),Z6747,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),(R Z7673 u44 44),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R (R Z5274 u20 20) u84 84) u100 100) u120 120),Z1491,Z1491⟩,⟨(R (R Z2695 u84 84) u120 120),Z6121,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3543,Z6882,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z763 15),(R Z4905 u76 76),(R Z7839 u110 110),(R u15 Z763 15)⟩,⟨Z1786,(R Z5398 u106 106),Z1786,Z1786⟩,⟨Z2991,(R Z6306 u94 94),Z2991,Z2991⟩,⟨Z3758,Z7040,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4121 u20 20) u84 84),Z7226,Z148⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨Z2240,Z5749,Z2240,Z2240⟩,⟨Z3196,(R (R Z6615 u101 101) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4356,Z7458,(R u65 Z446 65)⟩,⟨(R Z1340 u94 94),(R (R Z5216 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6015 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6782 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z680,Z4720,(R (R Z7701 u94 94) u110 110),Z680⟩,⟨Z1509,(R (R Z5302 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6151 u44 44),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3602,(R Z6916 u70 70),Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1834,(R Z5514 u106 106),Z1834,Z1834⟩,⟨(R u63 Z3025 63),Z6416,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3826,Z7079,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R (R Z7124 u94 94) u110 110),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z4985 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2065 104),(R (R Z5548 u100 100) u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3096 u44 44),Z6482,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z261,(R (R Z4206 u20 20) u84 84),(R Z7261 u110 110),Z261⟩,⟨Z1268,(R Z5141 u106 106),Z1268,Z1268⟩,⟨(R Z2344 u110 110),(R Z5838 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6688 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,Z4484,Z7604,Z502⟩,⟨Z1394,(R (R Z5241 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u49 Z2551 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,(R (R Z6829 u94 94) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4774 u20 20) u84 84) u100 100),(R Z7740 u98 98),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5339,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6216 u44 44),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3661,(R Z6976 u70 70),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R Z7159 u110 110),(R u1 Z38 1)⟩,⟨Z1057,(R (R Z5040 u76 76) u106 106),Z1057,Z1057⟩,⟨(R Z2134 u106 106),(R Z5653 u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3116,(R (R Z6538 u98 98) u101 101),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4232 u20 20) u84 84),Z7306,(R u79 Z341 79)⟩,⟨Z1297,(R (R Z5175 u106 106) u120 120),Z1297,Z1297⟩,⟨(R Z2374 u38 38),Z5882,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3266 63),(R Z6728 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4576 u100 100),(R Z7643 u98 98),(R u79 Z555 79)⟩,⟨Z1433,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1433,Z1433⟩,⟨(R u113 Z2624 113),(R (R Z6086 u70 70) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z6852 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4823 u120 120),(R Z7788 u44 44),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5370 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2958 113),(R Z6264 u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3718,(R (R Z7000 u70 70) u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4080 u76 76),Z7196,(R u1 Z103 1)⟩,⟨(R u118 (R u88 Z1115 88) 118),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u118 (R u88 Z1115 88) 118),(R u118 (R u88 Z1115 88) 118)⟩,⟨(R Z2212 u44 44),Z5707,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6572 u101 101),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4282,Z7431,(R u1 Z408 1)⟩,⟨Z1322,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1322,Z1322⟩,⟨(R u104 Z2497 104),(R Z5986 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3317,(R Z6753 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4664 u106 106) u120 120),(R Z7679 u44 44),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R (R Z5288 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z6128 u94 94),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3560,(R (R Z6896 u44 44) u70 70),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z767 15),(R Z4917 u76 76),(R Z7847 u44 44),(R u15 Z767 15)⟩,⟨Z1791,(R Z5402 u106 106),Z1791,Z1791⟩,⟨Z3002,Z6316,Z3002,Z3002⟩,⟨Z3762,Z7047,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4144,(R Z7233 u44 44),(R Z165 u20 20)⟩,⟨(R u88 Z1222 88),Z5104,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z5761 u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3201 u54 54),(R Z6628 u101 101),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4382 u100 100),Z7476,(R u65 Z452 65)⟩,⟨Z1350,(R (R Z5221 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u113 Z2530 113),Z6028,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z6789 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4733 u76 76),(R (R Z7709 u94 94) u101 101),Z689⟩,⟨Z1513,(R (R Z5306 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u118 Z2797 118),Z6166,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3616,(R (R Z6927 u44 44) u70 70),Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R (R Z4936 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨(R Z1892 u38 38),Z5521,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3050 127),(R Z6430 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3830,(R Z7102 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7131 u98 98),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5008 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2084,(R Z5566 u106 106),Z2084,Z2084⟩,⟨Z3101,(R (R Z6496 u94 94) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4211 u20 20) u84 84),(R Z7278 u44 44),(R Z272 u38 38)⟩,⟨Z1285,Z5147,Z1285,Z1285⟩,⟨Z2352,(R (R Z5844 u106 106) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z6699 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4494,(R (R Z7623 u44 44) u110 110),(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5246 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6063 u70 70) u98 98),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3454,(R (R Z6834 u44 44) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4779 u20 20) u84 84),(R Z7756 u98 98),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5352,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2912,Z6232,Z2912,Z2912⟩,⟨Z3668,(R Z6981 u70 70),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R Z7166 u44 44),(R u1 Z42 1)⟩,⟨Z1074,(R (R Z5057 u20 20) u84 84),Z1074,Z1074⟩,⟨Z2143,(R Z5660 u120 120),Z2143,Z2143⟩,⟨Z3120,(R Z6547 u98 98),Z3120,Z3120⟩⟩,⟨⟨Z353,(R (R Z4240 u20 20) u84 84),(R Z7338 u44 44),Z353⟩,⟨Z1301,Z5183,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5930,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6736,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z567,(R Z4588 u100 100),(R Z7649 u98 98),Z567⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5265 u20 20) u84 84) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2635 113),(R Z6091 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z6870 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),Z4878,(R (R Z7804 u101 101) u110 110),(R u79 Z753 79)⟩,⟨(R Z1733 u38 38),(R (R Z5375 u100 100) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2978,(R Z6276 u44 44),Z2978,Z2978⟩,⟨Z3733,(R (R Z7022 u44 44) u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4096 u76 76) u106 106),Z7201,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),Z5075,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,(R Z5716 u100 100),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z6587 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4296,(R (R Z7439 u44 44) u94 94),(R u1 Z421 1)⟩,⟨Z1329,(R (R Z5206 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u49 Z2510 49),(R Z5992 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,Z6758,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R (R Z7688 u94 94) u98 98),(R u79 Z656 79)⟩,⟨Z1501,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1501,Z1501⟩,⟨(R u49 Z2717 49),Z6134,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,(R Z6904 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),Z5417,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z3012 u106 106),(R Z6335 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3771,Z7052,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4161 u106 106),(R (R Z7238 u94 94) u98 98),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5112 u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z5770 u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u118 Z3214 118),(R Z6659 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z471,Z4428,(R Z7483 u110 110),Z471⟩,⟨Z1366,(R (R (R Z5225 u20 20) u84 84) u100 100),Z1366,Z1366⟩,⟨(R u113 Z2534 113),(R Z6034 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z6813 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z694,(R Z4747 u76 76),(R Z7722 u94 94),Z694⟩,⟨Z1517,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1517,Z1517⟩,⟨Z2806,Z6175,Z2806,Z2806⟩,⟨Z3620,(R Z6940 u70 70),Z3620,Z3620⟩⟩,⟨⟨(R Z888 u20 20),(R Z4950 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1897,Z5526,Z1897,Z1897⟩,⟨(R u127 Z3061 127),Z6446,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3843,(R Z7108 u98 98),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7136 u98 98),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5014 u76 76) u100 100) u106 106),Z969,Z969⟩,⟨Z2105,(R Z5571 u106 106),Z2105,Z2105⟩,⟨Z3108,(R Z6512 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4216 u20 20) u84 84) u100 100),(R (R Z7283 u44 44) u110 110),(R u15 Z308 15)⟩,⟨Z1289,(R (R Z5154 u100 100) u120 120),Z1289,Z1289⟩,⟨Z2360,(R Z5849 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R Z6716 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4504 u120 120),Z7631,(R u15 Z513 15)⟩,⟨Z1407,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2595 49),(R (R Z6070 u70 70) u101 101),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R Z6842 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4783 u20 20) u84 84),(R (R Z7762 u44 44) u98 98),(R u15 Z741 15)⟩,⟨Z1629,Z5359,Z1629,Z1629⟩,⟨(R u113 Z2940 113),Z6246,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,Z7173,(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5061 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2153,(R Z5670 u100 100),Z2153,Z2153⟩,⟨Z3124,(R (R Z6555 u98 98) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4244 u20 20) u84 84) u120 120),Z7411,(R (R Z376 u24 24) u40 40)⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5958,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6742,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4636,(R Z7656 u110 110),(R Z589 u44 44)⟩,⟨Z1452,(R (R (R (R Z5270 u20 20) u84 84) u100 100) u106 106),Z1452,Z1452⟩,⟨Z2664,(R Z6100 u70 70),Z2664,Z2664⟩,⟨Z3521,(R Z6875 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),Z4894,(R (R Z7833 u44 44) u110 110),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),(R Z5381 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2987,Z6292,Z2987,Z2987⟩,⟨Z3742,(R (R (R Z7027 u44 44) u70 70) u110 110),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u76 76),Z7218,(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),Z5080,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,(R Z5734 u106 106),Z2230,Z2230⟩,⟨Z3183,Z6600,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),Z4340,(R Z7444 u98 98),(R u65 Z434 65)⟩,⟨(R Z1336 u94 94),(R (R Z5211 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6000 u101 101),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6763,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),(R Z4700 u120 120),(R (R (R Z7693 u94 94) u98 98) u110 110),(R u79 Z660 79)⟩,⟨Z1505,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1505,Z1505⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6140 u101 101),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3589,(R Z6911 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5487,Z1817,Z1817⟩,⟨(R Z3016 u106 106),(R Z6406 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3799,Z7067,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4190 u20 20) u84 84),(R Z7247 u94 94),(R u1 Z199 1)⟩,⟨Z1256,Z5130,Z1256,Z1256⟩,⟨Z2302,(R Z5775 u100 100),Z2302,Z2302⟩,⟨(R u63 Z3234 63),Z6672,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z478,Z4452,Z7577,Z478⟩,⟨Z1375,(R (R (R Z5232 u20 20) u84 84) u120 120),Z1375,Z1375⟩,⟨(R u113 Z2538 113),(R Z6039 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z6818 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4758 u100 100),(R (R Z7727 u94 94) u110 110),(R (R Z718 u70 70) u94 94)⟩,⟨Z1521,Z5327,Z1521,Z1521⟩,⟨(R u63 Z2826 63),(R Z6191 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R Z6945 u70 70),Z3637,Z3637⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4969 u76 76) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z2001 u40 40),Z5534,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,Z6458,Z3071,Z3071⟩,⟨Z3854,(R Z7113 u44 44),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31002 ok31002)
